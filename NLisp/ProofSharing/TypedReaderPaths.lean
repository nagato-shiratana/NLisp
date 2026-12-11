import NLisp.ProofSharing.Instantiation
import NLisp.ProofSharing.RuleTransport

/-! # Typed reader inversions used for source-path correspondence -/

namespace NLisp.ProofSharing

open NLisp.TypedExpansion NLisp.MacroContractPreservation

/-- Collector output is equivariant under a common path prefix. Each
occurrence keeps its scope, type, and variable; only its structural address is
prefixed. This supports composing local reader interfaces inside larger
typed templates. -/
theorem collectTypedVariableOccurrences_prefix
    (pathPrefix basePath : List Nat)
    (expression : Expr context resultType) :
    collectTypedVariableOccurrences (pathPrefix ++ basePath) expression =
      (collectTypedVariableOccurrences basePath expression).map
        (fun occurrence => { occurrence with path := pathPrefix ++ occurrence.path }) := by
  induction expression generalizing pathPrefix basePath <;>
    simp [collectTypedVariableOccurrences, List.append_assoc, *]

theorem readTypedOutput_if_dispatch
    (environment : TypedHoleEnvironment context)
    (origin : Option Nat) (token : Nat)
    (condition yesBranch noBranch : NLisp.CMacroCopy.Tree) :
    readTypedOutput environment
      (.list [.atom ⟨"if", origin, token⟩, condition, yesBranch, noBranch]) =
      (match readTypedOutput environment condition,
          readTypedOutput environment yesBranch,
          readTypedOutput environment noBranch with
        | some ⟨.boolean, conditionExpr⟩,
            some ⟨branchType, yesExpr⟩, some ⟨noType, noExpr⟩ =>
            if equal : noType = branchType then
              by
                subst noType
                exact some ⟨branchType, .ite conditionExpr yesExpr noExpr⟩
            else none
        | _, _, _ => none) := by
  rfl

/-- One typed conditional layer whose then branch contains the next layer.
The condition and else reads are retained so a whole nested-if chain can be
checked compositionally by the production output reader. -/
structure IfThenReadFrame (context : List Ty)
    (environment : TypedHoleEnvironment context) (resultType : Ty) where
  origin : Option Nat
  token : Nat
  conditionTree : NLisp.CMacroCopy.Tree
  elseTree : NLisp.CMacroCopy.Tree
  conditionExpr : Expr context .boolean
  elseExpr : Expr context resultType
  conditionRead : readTypedOutput environment conditionTree =
    some ⟨.boolean, conditionExpr⟩
  elseRead : readTypedOutput environment elseTree = some ⟨resultType, elseExpr⟩

namespace IfThenReadFrame

variable {context : List Ty}
variable {environment : TypedHoleEnvironment context}
variable {resultType : Ty}

def wrapTree (frame : IfThenReadFrame context environment resultType)
    (thenTree : NLisp.CMacroCopy.Tree) : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"if", frame.origin, frame.token⟩, frame.conditionTree,
    thenTree, frame.elseTree]

def wrapExpr (frame : IfThenReadFrame context environment resultType)
    (thenExpr : Expr context resultType) : Expr context resultType :=
  .ite frame.conditionExpr thenExpr frame.elseExpr

theorem read_wrapTree
    (frame : IfThenReadFrame context environment resultType)
    (thenTree : NLisp.CMacroCopy.Tree)
    (thenExpr : Expr context resultType)
    (thenRead : readTypedOutput environment thenTree =
      some ⟨resultType, thenExpr⟩) :
    readTypedOutput environment (frame.wrapTree thenTree) =
      some ⟨resultType, frame.wrapExpr thenExpr⟩ := by
  cases frame with
  | mk origin token conditionTree elseTree conditionExpr elseExpr conditionRead elseRead =>
      change readTypedOutput environment
          (.list [.atom ⟨"if", origin, token⟩, conditionTree, thenTree, elseTree]) =
        some ⟨resultType, .ite conditionExpr thenExpr elseExpr⟩
      rw [readTypedOutput_if_dispatch]
      simp [conditionRead, thenRead, elseRead]

end IfThenReadFrame

def wrapIfThenTrees (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfThenReadFrame context environment resultType) →
      NLisp.CMacroCopy.Tree → NLisp.CMacroCopy.Tree
  | [], tree => tree
  | frame :: frames, tree =>
      frame.wrapTree (wrapIfThenTrees environment resultType frames tree)

def wrapIfThenExprs (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfThenReadFrame context environment resultType) →
      Expr context resultType → Expr context resultType
  | [], expression => expression
  | frame :: frames, expression =>
      frame.wrapExpr (wrapIfThenExprs environment resultType frames expression)

def ifThenTypedPrefix (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfThenReadFrame context environment resultType) → List Nat
  | [] => []
  | _ :: frames => 1 :: ifThenTypedPrefix environment resultType frames

def ifThenConcretePrefix (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfThenReadFrame context environment resultType) → List Nat
  | [] => []
  | _ :: frames => 2 :: ifThenConcretePrefix environment resultType frames

theorem readTypedOutput_wrapIfThenFrames
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfThenReadFrame context environment resultType))
    (tree : NLisp.CMacroCopy.Tree) (expression : Expr context resultType)
    (accepted : readTypedOutput environment tree = some ⟨resultType, expression⟩) :
    readTypedOutput environment (wrapIfThenTrees environment resultType frames tree) =
      some ⟨resultType, wrapIfThenExprs environment resultType frames expression⟩ := by
  induction frames generalizing tree expression with
  | nil => simpa [wrapIfThenTrees, wrapIfThenExprs] using accepted
  | cons frame frames ih =>
      exact frame.read_wrapTree _ _ (ih tree expression accepted)

/-- A variable occurrence in the body remains present after wrapping it in a
chain of then-branch frames. Its typed path is prefixed by one `[1]` edge per
frame. -/
theorem collectTypedVariableOccurrences_wrapIfThenFrames
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfThenReadFrame context environment resultType))
    (expression : Expr context resultType) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [] expression) :
    { occurrence with
        path := ifThenTypedPrefix environment resultType frames ++ occurrence.path } ∈
      collectTypedVariableOccurrences []
        (wrapIfThenExprs environment resultType frames expression) := by
  induction frames generalizing expression occurrence with
  | nil => simpa [wrapIfThenExprs] using member
  | cons frame frames ih =>
      let innerOccurrence : TypedVariableOccurrence :=
        { occurrence with
          path := ifThenTypedPrefix environment resultType frames ++ occurrence.path }
      have innerMember := ih expression occurrence member
      have inThen :
          { occurrence with
              path := ifThenTypedPrefix environment resultType (frame :: frames) ++
                occurrence.path } ∈
            collectTypedVariableOccurrences [1]
              (wrapIfThenExprs environment resultType frames expression) := by
        have prefixEquation := collectTypedVariableOccurrences_prefix [1] []
          (wrapIfThenExprs environment resultType frames expression)
        have prefixEquation' :
            collectTypedVariableOccurrences [1]
                (wrapIfThenExprs environment resultType frames expression) =
              (collectTypedVariableOccurrences []
                (wrapIfThenExprs environment resultType frames expression)).map
                  (fun item => { item with path := [1] ++ item.path }) := by
          simpa using prefixEquation
        rw [prefixEquation']
        apply List.mem_map.mpr
        refine ⟨innerOccurrence, innerMember, ?_⟩
        simp [innerOccurrence, ifThenTypedPrefix, List.append_assoc]
      change { occurrence with
          path := ifThenTypedPrefix environment resultType (frame :: frames) ++
            occurrence.path } ∈
        collectTypedVariableOccurrences []
          (.ite frame.conditionExpr
            (wrapIfThenExprs environment resultType frames expression)
            frame.elseExpr)
      change { occurrence with
          path := ifThenTypedPrefix environment resultType (frame :: frames) ++
            occurrence.path } ∈
        (collectTypedVariableOccurrences [0] frame.conditionExpr ++
          collectTypedVariableOccurrences [1]
            (wrapIfThenExprs environment resultType frames expression)) ++
          collectTypedVariableOccurrences [2] frame.elseExpr
      exact (NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
        (Or.inl ((NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
          (Or.inr inThen)))

/-- The concrete body path survives arbitrary then-chain wrapping: every
conditional contributes its selected C child edge `2`. -/
theorem treeAtPath_wrapIfThenFrames
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfThenReadFrame context environment resultType))
    (tree : NLisp.CMacroCopy.Tree) (suffix : List Nat) :
    NLisp.CExpansion.treeAtPath
        (wrapIfThenTrees environment resultType frames tree)
        (ifThenConcretePrefix environment resultType frames ++ suffix) =
      NLisp.CExpansion.treeAtPath tree suffix := by
  induction frames with
  | nil => simp [wrapIfThenTrees, ifThenConcretePrefix]
  | cons frame frames ih =>
      change NLisp.CExpansion.treeAtPath
          (frame.wrapTree (wrapIfThenTrees environment resultType frames tree))
          (ifThenConcretePrefix environment resultType (frame :: frames) ++ suffix) =
        NLisp.CExpansion.treeAtPath tree suffix
      have rootEdge : NLisp.CExpansion.treeAtPath
          (frame.wrapTree (wrapIfThenTrees environment resultType frames tree)) [2] =
            some (wrapIfThenTrees environment resultType frames tree) := by
        simp [IfThenReadFrame.wrapTree, NLisp.CExpansion.treeAtPath]
      change NLisp.CExpansion.treeAtPath
        (frame.wrapTree (wrapIfThenTrees environment resultType frames tree))
        ([2] ++ (ifThenConcretePrefix environment resultType frames ++ suffix)) =
          NLisp.CExpansion.treeAtPath tree suffix
      calc
        NLisp.CExpansion.treeAtPath
            (frame.wrapTree (wrapIfThenTrees environment resultType frames tree))
            ([2] ++ (ifThenConcretePrefix environment resultType frames ++ suffix)) =
          NLisp.CExpansion.treeAtPath
            (wrapIfThenTrees environment resultType frames tree)
            (ifThenConcretePrefix environment resultType frames ++ suffix) :=
              NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [2]
                (ifThenConcretePrefix environment resultType frames ++ suffix) rootEdge
        _ = NLisp.CExpansion.treeAtPath tree suffix := ih

/-- End-to-end arbitrary-depth transport through an if-then frame chain. An
accepted body read, a typed occurrence, and its concrete base-tree atom are
preserved at the framed root; the AST and C paths gain their respective
`[1]` and `[2]` prefixes at every level. -/
theorem readTypedOutput_wrapIfThenFrames_transports_occurrence
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfThenReadFrame context environment resultType))
    (bodyTree : NLisp.CMacroCopy.Tree) (bodyExpr : Expr context resultType)
    (acceptedBody : readTypedOutput environment bodyTree =
      some ⟨resultType, bodyExpr⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [] bodyExpr)
    (atom : NLisp.CMacroCopy.Atom)
    (baseSelected : NLisp.CExpansion.treeAtPath bodyTree occurrence.path =
      some (.atom atom)) :
    readTypedOutput environment
        (wrapIfThenTrees environment resultType frames bodyTree) =
      some ⟨resultType, wrapIfThenExprs environment resultType frames bodyExpr⟩ ∧
    { occurrence with
        path := ifThenTypedPrefix environment resultType frames ++ occurrence.path } ∈
      collectTypedVariableOccurrences []
        (wrapIfThenExprs environment resultType frames bodyExpr) ∧
    NLisp.CExpansion.treeAtPath
        (wrapIfThenTrees environment resultType frames bodyTree)
        (ifThenConcretePrefix environment resultType frames ++ occurrence.path) =
      some (.atom atom) := by
  refine ⟨readTypedOutput_wrapIfThenFrames environment resultType frames
      bodyTree bodyExpr acceptedBody,
    collectTypedVariableOccurrences_wrapIfThenFrames environment resultType frames
      bodyExpr occurrence member, ?_⟩
  calc
    NLisp.CExpansion.treeAtPath
        (wrapIfThenTrees environment resultType frames bodyTree)
        (ifThenConcretePrefix environment resultType frames ++ occurrence.path) =
      NLisp.CExpansion.treeAtPath bodyTree occurrence.path :=
        treeAtPath_wrapIfThenFrames environment resultType frames bodyTree occurrence.path
    _ = some (.atom atom) := baseSelected

/-- A selected then-or-else branch of a typed conditional frame. The frame
stores a successful read for the condition and its unselected sibling. -/
structure IfBranchReadFrame (context : List Ty)
    (environment : TypedHoleEnvironment context) (resultType : Ty) where
  origin : Option Nat
  token : Nat
  selectThen : Bool
  conditionTree : NLisp.CMacroCopy.Tree
  otherTree : NLisp.CMacroCopy.Tree
  conditionExpr : Expr context .boolean
  otherExpr : Expr context resultType
  conditionRead : readTypedOutput environment conditionTree =
    some ⟨.boolean, conditionExpr⟩
  otherRead : readTypedOutput environment otherTree = some ⟨resultType, otherExpr⟩

namespace IfBranchReadFrame

variable {context : List Ty}
variable {environment : TypedHoleEnvironment context}
variable {resultType : Ty}

def wrapTree (frame : IfBranchReadFrame context environment resultType)
    (selectedTree : NLisp.CMacroCopy.Tree) : NLisp.CMacroCopy.Tree :=
  if frame.selectThen then
    .list [.atom ⟨"if", frame.origin, frame.token⟩, frame.conditionTree,
      selectedTree, frame.otherTree]
  else
    .list [.atom ⟨"if", frame.origin, frame.token⟩, frame.conditionTree,
      frame.otherTree, selectedTree]

def wrapExpr (frame : IfBranchReadFrame context environment resultType)
    (selectedExpr : Expr context resultType) : Expr context resultType :=
  if frame.selectThen then
    .ite frame.conditionExpr selectedExpr frame.otherExpr
  else
    .ite frame.conditionExpr frame.otherExpr selectedExpr

def typedEdge (frame : IfBranchReadFrame context environment resultType) : Nat :=
  if frame.selectThen then 1 else 2

def concreteEdge (frame : IfBranchReadFrame context environment resultType) : Nat :=
  if frame.selectThen then 2 else 3

theorem read_wrapTree
    (frame : IfBranchReadFrame context environment resultType)
    (selectedTree : NLisp.CMacroCopy.Tree)
    (selectedExpr : Expr context resultType)
    (selectedRead : readTypedOutput environment selectedTree =
      some ⟨resultType, selectedExpr⟩) :
    readTypedOutput environment (frame.wrapTree selectedTree) =
      some ⟨resultType, frame.wrapExpr selectedExpr⟩ := by
  cases frame with
  | mk origin token selectThen conditionTree otherTree conditionExpr otherExpr
      conditionRead otherRead =>
      cases selectThen <;>
        simp only [wrapTree, wrapExpr, Bool.true_eq_false, Bool.false_eq_true,
          ↓reduceIte]
      all_goals
        rw [readTypedOutput_if_dispatch]
        simp [conditionRead, otherRead, selectedRead]

end IfBranchReadFrame

def wrapIfBranchTrees (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfBranchReadFrame context environment resultType) →
      NLisp.CMacroCopy.Tree → NLisp.CMacroCopy.Tree
  | [], tree => tree
  | frame :: frames, tree =>
      frame.wrapTree (wrapIfBranchTrees environment resultType frames tree)

def wrapIfBranchExprs (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfBranchReadFrame context environment resultType) →
      Expr context resultType → Expr context resultType
  | [], expression => expression
  | frame :: frames, expression =>
      frame.wrapExpr (wrapIfBranchExprs environment resultType frames expression)

def ifBranchTypedPrefix (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfBranchReadFrame context environment resultType) → List Nat
  | [] => []
  | frame :: frames => frame.typedEdge :: ifBranchTypedPrefix environment resultType frames

def ifBranchConcretePrefix (environment : TypedHoleEnvironment context)
    (resultType : Ty) : List (IfBranchReadFrame context environment resultType) → List Nat
  | [] => []
  | frame :: frames => frame.concreteEdge :: ifBranchConcretePrefix environment resultType frames

theorem readTypedOutput_wrapIfBranchFrames
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfBranchReadFrame context environment resultType))
    (tree : NLisp.CMacroCopy.Tree) (expression : Expr context resultType)
    (accepted : readTypedOutput environment tree = some ⟨resultType, expression⟩) :
    readTypedOutput environment (wrapIfBranchTrees environment resultType frames tree) =
      some ⟨resultType, wrapIfBranchExprs environment resultType frames expression⟩ := by
  induction frames generalizing tree expression with
  | nil => simpa [wrapIfBranchTrees, wrapIfBranchExprs] using accepted
  | cons frame frames ih =>
      exact frame.read_wrapTree _ _ (ih tree expression accepted)

/-- Arbitrary then/else chains preserve a typed variable occurrence, with
each AST edge selected from the frame and each concrete C child edge
corresponding to that branch. -/
theorem collectTypedVariableOccurrences_wrapIfBranchFrames
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfBranchReadFrame context environment resultType))
    (expression : Expr context resultType) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [] expression) :
    { occurrence with
        path := ifBranchTypedPrefix environment resultType frames ++ occurrence.path } ∈
      collectTypedVariableOccurrences []
        (wrapIfBranchExprs environment resultType frames expression) := by
  induction frames generalizing expression occurrence with
  | nil => simpa [wrapIfBranchExprs] using member
  | cons frame frames ih =>
      cases branch : frame.selectThen
      · let innerOccurrence : TypedVariableOccurrence :=
          { occurrence with
            path := ifBranchTypedPrefix environment resultType frames ++ occurrence.path }
        have innerMember := ih expression occurrence member
        have inElse :
            { occurrence with path := frame.typedEdge ::
                (ifBranchTypedPrefix environment resultType frames ++ occurrence.path) } ∈
              collectTypedVariableOccurrences [2]
                (wrapIfBranchExprs environment resultType frames expression) := by
          have prefixEquation := collectTypedVariableOccurrences_prefix [2] []
            (wrapIfBranchExprs environment resultType frames expression)
          rw [show frame.typedEdge = 2 by simp [IfBranchReadFrame.typedEdge, branch]]
          have prefixEquation' :
              collectTypedVariableOccurrences [2]
                  (wrapIfBranchExprs environment resultType frames expression) =
                (collectTypedVariableOccurrences []
                  (wrapIfBranchExprs environment resultType frames expression)).map
                    (fun item => { item with path := [2] ++ item.path }) := by
            simpa using prefixEquation
          rw [prefixEquation']
          apply List.mem_map.mpr
          refine ⟨innerOccurrence, innerMember, ?_⟩
          simp [innerOccurrence, ifBranchTypedPrefix, List.append_assoc]
        simp [wrapIfBranchExprs, IfBranchReadFrame.wrapExpr, branch]
        change { occurrence with
            path := ifBranchTypedPrefix environment resultType (frame :: frames) ++
              occurrence.path } ∈
          (collectTypedVariableOccurrences [0] frame.conditionExpr ++
            collectTypedVariableOccurrences [1] frame.otherExpr) ++
            collectTypedVariableOccurrences [2]
              (wrapIfBranchExprs environment resultType frames expression)
        exact (NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
          (Or.inr (by simpa [ifBranchTypedPrefix, IfBranchReadFrame.typedEdge,
            branch] using inElse))
      · let innerOccurrence : TypedVariableOccurrence :=
          { occurrence with
            path := ifBranchTypedPrefix environment resultType frames ++ occurrence.path }
        have innerMember := ih expression occurrence member
        have inThen :
            { occurrence with path := frame.typedEdge ::
                (ifBranchTypedPrefix environment resultType frames ++ occurrence.path) } ∈
              collectTypedVariableOccurrences [1]
                (wrapIfBranchExprs environment resultType frames expression) := by
          have prefixEquation := collectTypedVariableOccurrences_prefix [1] []
            (wrapIfBranchExprs environment resultType frames expression)
          have prefixEquation' :
              collectTypedVariableOccurrences [1]
                  (wrapIfBranchExprs environment resultType frames expression) =
                (collectTypedVariableOccurrences []
                  (wrapIfBranchExprs environment resultType frames expression)).map
                    (fun item => { item with path := [1] ++ item.path }) := by
            simpa using prefixEquation
          rw [show frame.typedEdge = 1 by simp [IfBranchReadFrame.typedEdge, branch]]
          rw [prefixEquation']
          apply List.mem_map.mpr
          refine ⟨innerOccurrence, innerMember, ?_⟩
          simp [innerOccurrence, ifBranchTypedPrefix, List.append_assoc]
        simp [wrapIfBranchExprs, IfBranchReadFrame.wrapExpr, branch]
        change { occurrence with
            path := ifBranchTypedPrefix environment resultType (frame :: frames) ++
              occurrence.path } ∈
          (collectTypedVariableOccurrences [0] frame.conditionExpr ++
            collectTypedVariableOccurrences [1]
              (wrapIfBranchExprs environment resultType frames expression)) ++
            collectTypedVariableOccurrences [2] frame.otherExpr
        exact (NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
          (Or.inl ((NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
            (Or.inr (by simpa [ifBranchTypedPrefix, IfBranchReadFrame.typedEdge,
              branch] using inThen))))

/-- Concrete path counterpart to the then/else collector chain. -/
theorem treeAtPath_wrapIfBranchFrames
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfBranchReadFrame context environment resultType))
    (tree : NLisp.CMacroCopy.Tree) (suffix : List Nat) :
    NLisp.CExpansion.treeAtPath
        (wrapIfBranchTrees environment resultType frames tree)
        (ifBranchConcretePrefix environment resultType frames ++ suffix) =
      NLisp.CExpansion.treeAtPath tree suffix := by
  induction frames with
  | nil => simp [wrapIfBranchTrees, ifBranchConcretePrefix]
  | cons frame frames ih =>
      cases branch : frame.selectThen
      · simp only [wrapIfBranchTrees, ifBranchConcretePrefix]
        rw [show frame.concreteEdge = 3 by
          simp [IfBranchReadFrame.concreteEdge, branch]]
        simp only [List.cons_append]
        change NLisp.CExpansion.treeAtPath
          (frame.wrapTree (wrapIfBranchTrees environment resultType frames tree))
          ([3] ++ (ifBranchConcretePrefix environment resultType frames ++ suffix)) =
            NLisp.CExpansion.treeAtPath tree suffix
        have edge : NLisp.CExpansion.treeAtPath
            (frame.wrapTree (wrapIfBranchTrees environment resultType frames tree)) [3] =
              some (wrapIfBranchTrees environment resultType frames tree) := by
          simp [IfBranchReadFrame.wrapTree, branch, NLisp.CExpansion.treeAtPath]
        exact (NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [3]
          (ifBranchConcretePrefix environment resultType frames ++ suffix) edge).trans ih
      · simp only [wrapIfBranchTrees, ifBranchConcretePrefix]
        rw [show frame.concreteEdge = 2 by
          simp [IfBranchReadFrame.concreteEdge, branch]]
        simp only [List.cons_append]
        change NLisp.CExpansion.treeAtPath
          (frame.wrapTree (wrapIfBranchTrees environment resultType frames tree))
          ([2] ++ (ifBranchConcretePrefix environment resultType frames ++ suffix)) =
            NLisp.CExpansion.treeAtPath tree suffix
        have edge : NLisp.CExpansion.treeAtPath
            (frame.wrapTree (wrapIfBranchTrees environment resultType frames tree)) [2] =
              some (wrapIfBranchTrees environment resultType frames tree) := by
          simp [IfBranchReadFrame.wrapTree, branch, NLisp.CExpansion.treeAtPath]
        exact (NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [2]
          (ifBranchConcretePrefix environment resultType frames ++ suffix) edge).trans ih

theorem readTypedOutput_wrapIfBranchFrames_transports_occurrence
    (environment : TypedHoleEnvironment context) (resultType : Ty)
    (frames : List (IfBranchReadFrame context environment resultType))
    (bodyTree : NLisp.CMacroCopy.Tree) (bodyExpr : Expr context resultType)
    (acceptedBody : readTypedOutput environment bodyTree =
      some ⟨resultType, bodyExpr⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [] bodyExpr)
    (atom : NLisp.CMacroCopy.Atom)
    (baseSelected : NLisp.CExpansion.treeAtPath bodyTree occurrence.path =
      some (.atom atom)) :
    readTypedOutput environment (wrapIfBranchTrees environment resultType frames bodyTree) =
      some ⟨resultType, wrapIfBranchExprs environment resultType frames bodyExpr⟩ ∧
    { occurrence with
        path := ifBranchTypedPrefix environment resultType frames ++ occurrence.path } ∈
      collectTypedVariableOccurrences []
        (wrapIfBranchExprs environment resultType frames bodyExpr) ∧
    NLisp.CExpansion.treeAtPath
        (wrapIfBranchTrees environment resultType frames bodyTree)
        (ifBranchConcretePrefix environment resultType frames ++ occurrence.path) =
      some (.atom atom) := by
  refine ⟨readTypedOutput_wrapIfBranchFrames environment resultType frames
      bodyTree bodyExpr acceptedBody,
    collectTypedVariableOccurrences_wrapIfBranchFrames environment resultType frames
      bodyExpr occurrence member, ?_⟩
  calc
    NLisp.CExpansion.treeAtPath
        (wrapIfBranchTrees environment resultType frames bodyTree)
        (ifBranchConcretePrefix environment resultType frames ++ occurrence.path) =
      NLisp.CExpansion.treeAtPath bodyTree occurrence.path :=
        treeAtPath_wrapIfBranchFrames environment resultType frames bodyTree occurrence.path
    _ = some (.atom atom) := baseSelected

/-- Invert a successful four-child conditional read after fixing the operator
tag. The proof reduces only the outer recursive call, then inspects the three
child results without recursively unfolding the reader equations. -/
theorem readTypedOutput_if_success_inv
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom)
    (condition yesBranch noBranch : NLisp.CMacroCopy.Tree)
    (conditionExpr : Expr context .boolean)
    (yesExpr noExpr : Expr context resultType)
    (headIsIf : head.name = "if")
    (accepted : readTypedOutput environment
      (.list [.atom head, condition, yesBranch, noBranch]) =
      some ⟨resultType, .ite conditionExpr yesExpr noExpr⟩) :
    readTypedOutput environment condition = some ⟨.boolean, conditionExpr⟩ ∧
      readTypedOutput environment yesBranch = some ⟨resultType, yesExpr⟩ ∧
      readTypedOutput environment noBranch = some ⟨resultType, noExpr⟩ := by
  cases head with
  | mk headName origin token =>
      cases headIsIf
      rw [readTypedOutput_if_dispatch] at accepted
      cases conditionRead : readTypedOutput environment condition with
      | none => simp [conditionRead] at accepted
      | some conditionResult =>
          cases conditionResult with
          | mk conditionType actualCondition =>
              cases conditionType with
              | boolean =>
                  cases yesRead : readTypedOutput environment yesBranch with
                  | none => simp [conditionRead, yesRead] at accepted
                  | some yesResult =>
                      cases yesResult with
                      | mk actualYesType actualYes =>
                          cases noRead : readTypedOutput environment noBranch with
                          | none => simp [conditionRead, yesRead, noRead] at accepted
                          | some noResult =>
                              cases noResult with
                              | mk actualNoType actualNo =>
                                  simp only [conditionRead, yesRead, noRead] at accepted
                                  split at accepted
                                  · rename_i branchTypesAgree
                                    cases branchTypesAgree
                                    have sigmaEq := Option.some.inj accepted
                                    cases sigmaEq
                                    exact ⟨rfl, rfl, rfl⟩
                                  · simp at accepted
              | integer | unit | floating | string | character |
                  fn _ _ | list _ | option _ =>
                    simp [conditionRead] at accepted

/-- Once the unary reader's tag is known, successful decoding of `not`
determines the exact typed argument. The tag premise makes the intended
reader branch explicit; inferring it from the dependent result is a separate
parser inversion obligation. -/
theorem readTyped_not_success_inv_of_head
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom) (argument : NLisp.CMacroCopy.Tree)
    (term : Expr context .boolean) (headIsNot : head.name = "not")
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.boolean, .app (.builtin .not) term⟩) :
    readTyped environment argument = some ⟨.boolean, term⟩ := by
  simp only [readTyped.eq_2, if_pos headIsNot] at accepted
  cases output : readTyped environment argument with
  | none => simp [output] at accepted
  | some result =>
      cases result with
      | mk actualType actualExpr =>
          cases actualType with
          | boolean =>
              simp [output] at accepted
              have applicationEq :
                  (Expr.builtin .not).app actualExpr =
                    (Expr.builtin .not).app term := by
                injection accepted with _ equality
              have expressionEq : actualExpr = term := by
                injection applicationEq with equality
              cases expressionEq
              rfl
          | integer | unit | floating | string | character | fn _ _ | list _ | option _ =>
              simp [output] at accepted

/-- The dependent result type also identifies the `not` dispatch branch, so
the operator spelling need not be supplied by the caller. -/
theorem readTyped_not_success_inv
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom) (argument : NLisp.CMacroCopy.Tree)
    (term : Expr context .boolean)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.boolean, .app (.builtin .not) term⟩) :
    head.name = "not" ∧
      readTyped environment argument = some ⟨.boolean, term⟩ := by
  have originalAccepted := accepted
  simp only [readTyped.eq_2] at accepted
  split at accepted
  · rename_i headIsNot
    exact ⟨headIsNot,
      readTyped_not_success_inv_of_head environment head argument term
        headIsNot originalAccepted⟩
  · rename_i headIsNot
    split at accepted
    · rename_i headIsToFloat
      cases output : readTyped environment argument with
      | none => simp [output] at accepted
      | some result =>
          cases result with
          | mk actualType actualExpr =>
              cases actualType with
              | integer =>
                  simp [output] at accepted
                  cases accepted
              | boolean | unit | floating | string | character | fn _ _ | list _ | option _ =>
                  simp [output] at accepted
    · simp at accepted

/-- A successful unary `not` read locates every typed operand occurrence in
the corresponding C argument subtree. This composes reader inversion with
the typed-AST/source-path theorem for unary applications. -/
theorem readTyped_not_occurrence_paths_align_source
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom) (argument : NLisp.CMacroCopy.Tree)
    (term : Expr context .boolean)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.boolean, .app (.builtin .not) term⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .not) term)) :
    readTyped environment argument = some ⟨.boolean, term⟩ ∧
      ∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath (.list [.atom head, argument])
          ([1] ++ suffix) = NLisp.CExpansion.treeAtPath argument suffix := by
  have argumentRead := readTyped_not_success_inv environment head argument term accepted
  have paths := collectTypedUnaryApplication_occurrence_paths_align_source
    (.list [.atom head, argument]) argument (by
      simp [NLisp.CExpansion.treeAtPath]) (.builtin .not)
    (by simp [collectTypedVariableOccurrences]) term occurrence member
  exact ⟨argumentRead.2, paths⟩

/-- The corresponding typed-argument inversion for `to-float`. -/
theorem readTyped_toFloat_success_inv_of_head
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom) (argument : NLisp.CMacroCopy.Tree)
    (term : Expr context .integer) (headIsToFloat : head.name = "to-float")
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) term⟩) :
    readTyped environment argument = some ⟨.integer, term⟩ := by
  have headIsNot : head.name ≠ "not" := by
    intro same
    have : "not" = "to-float" := same.symm.trans headIsToFloat
    exact (by decide : "not" ≠ "to-float") this
  simp only [readTyped.eq_2, if_neg headIsNot, if_pos headIsToFloat] at accepted
  cases output : readTyped environment argument with
  | none => simp [output] at accepted
  | some result =>
      cases result with
      | mk actualType actualExpr =>
          cases actualType with
          | integer =>
              simp [output] at accepted
              have applicationEq :
                  (Expr.builtin .toFloat).app actualExpr =
                    (Expr.builtin .toFloat).app term := by
                injection accepted with _ equality
              have expressionEq : actualExpr = term := by
                injection applicationEq with equality
              cases expressionEq
              rfl
          | boolean | unit | floating | string | character | fn _ _ | list _ | option _ =>
              simp [output] at accepted

/-- A floating result distinguishes the `to-float` reader branch from `not`;
the successful output therefore determines its argument without an external
operator-tag premise. -/
theorem readTyped_toFloat_success_inv
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom) (argument : NLisp.CMacroCopy.Tree)
    (term : Expr context .integer)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) term⟩) :
    head.name = "to-float" ∧
      readTyped environment argument = some ⟨.integer, term⟩ := by
  have originalAccepted := accepted
  simp only [readTyped.eq_2] at accepted
  split at accepted
  · rename_i headIsNot
    cases output : readTyped environment argument with
    | none => simp [output] at accepted
    | some result =>
        cases result with
        | mk actualType actualExpr =>
            cases actualType with
            | boolean =>
                simp [output] at accepted
                cases accepted
            | integer | unit | floating | string | character | fn _ _ | list _ | option _ =>
                simp [output] at accepted
  · rename_i headIsNot
    split at accepted
    · rename_i headIsToFloat
      exact ⟨headIsToFloat,
        readTyped_toFloat_success_inv_of_head environment head argument term
          headIsToFloat originalAccepted⟩
    · simp at accepted

/-- A successful unary `to-float` read gives the same concrete path bridge
for its integer operand. -/
theorem readTyped_toFloat_occurrence_paths_align_source
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom) (argument : NLisp.CMacroCopy.Tree)
    (term : Expr context .integer)
    (accepted : readTyped environment (.list [.atom head, argument]) =
      some ⟨.floating, .app (.builtin .toFloat) term⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .toFloat) term)) :
    readTyped environment argument = some ⟨.integer, term⟩ ∧
      ∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath (.list [.atom head, argument])
          ([1] ++ suffix) = NLisp.CExpansion.treeAtPath argument suffix := by
  have argumentRead := readTyped_toFloat_success_inv environment head argument term accepted
  have paths := collectTypedUnaryApplication_occurrence_paths_align_source
    (.list [.atom head, argument]) argument (by
      simp [NLisp.CExpansion.treeAtPath]) (.builtin .toFloat)
    (by simp [collectTypedVariableOccurrences]) term occurrence member
  exact ⟨argumentRead.2, paths⟩

/-- Successful integer addition decoding determines the exact typed reads of
both operands. This is the first binary reader inversion used to connect
recursive typed input occurrences to concrete C argument paths. -/
theorem readTyped_add_success_inv
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom)
    (left right : NLisp.CMacroCopy.Tree)
    (leftTerm rightTerm : Expr context .integer)
    (headIsAdd : head.name = "+")
    (accepted : readTyped environment
      (.list [.atom head, left, right]) =
        some ⟨.integer,
          .app (.app (.builtin .add) leftTerm) rightTerm⟩) :
    readTyped environment left = some ⟨.integer, leftTerm⟩ ∧
      readTyped environment right = some ⟨.integer, rightTerm⟩ := by
  simp only [readTyped.eq_3, headIsAdd] at accepted
  cases leftRead : readTyped environment left with
    | none => simp [leftRead] at accepted
    | some leftResult =>
      cases leftResult with
      | mk leftType leftExpr =>
        cases leftType with
        | integer =>
          cases rightRead : readTyped environment right with
          | none => simp [leftRead, rightRead] at accepted
          | some rightResult =>
            cases rightResult with
            | mk rightType rightExpr =>
              cases rightType with
              | integer =>
                simp only [leftRead, rightRead] at accepted
                have payloadEquality : HEq
                    (((Expr.builtin .add).app leftExpr).app rightExpr)
                    (((Expr.builtin .add).app leftTerm).app rightTerm) := by
                  cases accepted
                  rfl
                have appEquality :
                    ((Expr.builtin .add).app leftExpr).app rightExpr =
                      ((Expr.builtin .add).app leftTerm).app rightTerm :=
                  eq_of_heq payloadEquality
                have rightEquality : rightExpr = rightTerm := by
                  injection appEquality
                have functionEquality :
                    (Expr.builtin .add).app leftExpr =
                      (Expr.builtin .add).app leftTerm := by
                  injection appEquality
                have leftEquality : leftExpr = leftTerm := by
                  injection functionEquality
                subst leftExpr
                subst rightExpr
                exact ⟨rfl, rfl⟩
              | boolean | unit | floating | string | character | fn _ _ | list _ | option _ =>
                  simp [leftRead, rightRead] at accepted
        | boolean | unit | floating | string | character | fn _ _ | list _ | option _ =>
          simp [leftRead] at accepted

/-- Typed variable occurrences in a successful addition read retain their
relative path below the corresponding concrete C operand. -/
theorem readTyped_add_occurrence_paths_align_source
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom)
    (left right : NLisp.CMacroCopy.Tree)
    (leftTerm rightTerm : Expr context .integer)
    (headIsAdd : head.name = "+")
    (accepted : readTyped environment
      (.list [.atom head, left, right]) =
        some ⟨.integer,
          .app (.app (.builtin .add) leftTerm) rightTerm⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app (.builtin .add) leftTerm) rightTerm)) :
    readTyped environment left = some ⟨.integer, leftTerm⟩ ∧
      readTyped environment right = some ⟨.integer, rightTerm⟩ ∧
      ((∃ suffix, occurrence.path = [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, right])
        ([1] ++ suffix) = NLisp.CExpansion.treeAtPath left suffix) ∨
      (∃ suffix, occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, right])
        ([2] ++ suffix) = NLisp.CExpansion.treeAtPath right suffix)) := by
  have readParts := readTyped_add_success_inv environment head left right
    leftTerm rightTerm headIsAdd accepted
  have paths := collectTypedAddition_occurrence_paths_align_source
    (.list [.atom head, left, right]) left right (by
      simp [NLisp.CExpansion.treeAtPath]) (by
      simp [NLisp.CExpansion.treeAtPath]) leftTerm rightTerm occurrence member
  exact ⟨readParts.1, readParts.2, paths⟩

private theorem typedReader_mem_append_split {α : Type} (value : α)
    (left right : List α) (member : value ∈ left ++ right) :
    value ∈ left ∨ value ∈ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | tailOrRight
      · exact Or.inl (Or.inl same)
      · rcases ih tailOrRight with tailMember | rightMember
        · exact Or.inl (Or.inr tailMember)
        · exact Or.inr rightMember

/-- Every variable occurrence under a typed conditional belongs to exactly
one of its condition/then/else branches. Its AST prefix selects the matching
C child, and any recursive suffix path is preserved below that child. -/
theorem collectTypedConditional_occurrence_paths_align_source
    (source conditionTree yesTree noTree : NLisp.CMacroCopy.Tree)
    (conditionSelected : NLisp.CExpansion.treeAtPath source [1] =
      some conditionTree)
    (yesSelected : NLisp.CExpansion.treeAtPath source [2] = some yesTree)
    (noSelected : NLisp.CExpansion.treeAtPath source [3] = some noTree)
    (conditionExpr : Expr context .boolean)
    (yesExpr noExpr : Expr context resultType)
    (basePath : List Nat)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences basePath
      (.ite conditionExpr yesExpr noExpr)) :
    (∃ suffix, occurrence ∈ collectTypedVariableOccurrences (basePath ++ [0]) conditionExpr ∧
      occurrence.path = basePath ++ [0] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath conditionTree suffix) ∨
    (∃ suffix, occurrence ∈ collectTypedVariableOccurrences (basePath ++ [1]) yesExpr ∧
      occurrence.path = basePath ++ [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath yesTree suffix) ∨
    (∃ suffix, occurrence ∈ collectTypedVariableOccurrences (basePath ++ [2]) noExpr ∧
      occurrence.path = basePath ++ [2] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([3] ++ suffix) =
        NLisp.CExpansion.treeAtPath noTree suffix) := by
  change occurrence ∈
      (collectTypedVariableOccurrences (basePath ++ [0]) conditionExpr ++
        collectTypedVariableOccurrences (basePath ++ [1]) yesExpr) ++
        collectTypedVariableOccurrences (basePath ++ [2]) noExpr at member
  have outerSplit := typedReader_mem_append_split occurrence
    (collectTypedVariableOccurrences (basePath ++ [0]) conditionExpr ++
      collectTypedVariableOccurrences (basePath ++ [1]) yesExpr)
    (collectTypedVariableOccurrences (basePath ++ [2]) noExpr) member
  rcases outerSplit with firstTwo | noMember
  · have innerSplit := typedReader_mem_append_split occurrence
      (collectTypedVariableOccurrences (basePath ++ [0]) conditionExpr)
      (collectTypedVariableOccurrences (basePath ++ [1]) yesExpr) firstTwo
    rcases innerSplit with conditionMember | yesMember
    · obtain ⟨suffix, pathEq⟩ :=
        collectTypedVariableOccurrences_paths_extend_base (basePath ++ [0]) conditionExpr
          occurrence conditionMember
      exact Or.inl ⟨suffix, conditionMember,
        by simpa [List.append_assoc] using pathEq,
        NLisp.CExpansion.treeAtPath_append_eq_of_selected source conditionTree
          [1] suffix conditionSelected⟩
    · obtain ⟨suffix, pathEq⟩ :=
        collectTypedVariableOccurrences_paths_extend_base (basePath ++ [1]) yesExpr
          occurrence yesMember
      exact Or.inr (Or.inl ⟨suffix, yesMember,
        by simpa [List.append_assoc] using pathEq,
        NLisp.CExpansion.treeAtPath_append_eq_of_selected source yesTree
          [2] suffix yesSelected⟩)
  · obtain ⟨suffix, pathEq⟩ :=
      collectTypedVariableOccurrences_paths_extend_base (basePath ++ [2]) noExpr
        occurrence noMember
    exact Or.inr (Or.inr ⟨suffix, noMember,
      by simpa [List.append_assoc] using pathEq,
      NLisp.CExpansion.treeAtPath_append_eq_of_selected source noTree
        [3] suffix noSelected⟩)

/-- Lift conditional occurrence alignment from a selected conditional
subtree to an arbitrary root C tree. This composes the parent's concrete
path with the condition/then/else child path while retaining the typed
collector's independent incoming prefix. -/
theorem collectTypedConditional_occurrence_paths_align_source_at
    (source conditionalTree conditionTree yesTree noTree : NLisp.CMacroCopy.Tree)
    (conditionalPath : List Nat)
    (conditionalSelected : NLisp.CExpansion.treeAtPath source conditionalPath =
      some conditionalTree)
    (conditionSelected : NLisp.CExpansion.treeAtPath conditionalTree [1] =
      some conditionTree)
    (yesSelected : NLisp.CExpansion.treeAtPath conditionalTree [2] = some yesTree)
    (noSelected : NLisp.CExpansion.treeAtPath conditionalTree [3] = some noTree)
    (conditionExpr : Expr context .boolean)
    (yesExpr noExpr : Expr context resultType)
    (basePath : List Nat)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences basePath
      (.ite conditionExpr yesExpr noExpr)) :
    (∃ suffix, occurrence ∈ collectTypedVariableOccurrences
        (basePath ++ [0]) conditionExpr ∧
      occurrence.path = basePath ++ [0] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source (conditionalPath ++ [1] ++ suffix) =
        NLisp.CExpansion.treeAtPath conditionTree suffix) ∨
    (∃ suffix, occurrence ∈ collectTypedVariableOccurrences
        (basePath ++ [1]) yesExpr ∧
      occurrence.path = basePath ++ [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source (conditionalPath ++ [2] ++ suffix) =
        NLisp.CExpansion.treeAtPath yesTree suffix) ∨
    (∃ suffix, occurrence ∈ collectTypedVariableOccurrences
        (basePath ++ [2]) noExpr ∧
      occurrence.path = basePath ++ [2] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source (conditionalPath ++ [3] ++ suffix) =
        NLisp.CExpansion.treeAtPath noTree suffix) := by
  have localResult := collectTypedConditional_occurrence_paths_align_source
    conditionalTree conditionTree yesTree noTree conditionSelected yesSelected
    noSelected conditionExpr yesExpr noExpr basePath occurrence member
  rcases localResult with condition | rest
  · exact Or.inl ⟨condition.choose, condition.choose_spec.1,
      condition.choose_spec.2.1, by
        simpa [List.append_assoc] using (calc
          NLisp.CExpansion.treeAtPath source
              (conditionalPath ++ ([1] ++ condition.choose)) =
            NLisp.CExpansion.treeAtPath conditionalTree ([1] ++ condition.choose) :=
              NLisp.CExpansion.treeAtPath_append_eq_of_selected source conditionalTree
                conditionalPath ([1] ++ condition.choose) conditionalSelected
          _ = NLisp.CExpansion.treeAtPath conditionTree condition.choose :=
            condition.choose_spec.2.2)
      ⟩
  · rcases rest with yes | no
    · exact Or.inr (Or.inl ⟨yes.choose, yes.choose_spec.1,
        yes.choose_spec.2.1, by
          simpa [List.append_assoc] using (calc
            NLisp.CExpansion.treeAtPath source
                (conditionalPath ++ ([2] ++ yes.choose)) =
              NLisp.CExpansion.treeAtPath conditionalTree ([2] ++ yes.choose) :=
                NLisp.CExpansion.treeAtPath_append_eq_of_selected source conditionalTree
                  conditionalPath ([2] ++ yes.choose) conditionalSelected
            _ = NLisp.CExpansion.treeAtPath yesTree yes.choose :=
              yes.choose_spec.2.2)
        ⟩)
    · exact Or.inr (Or.inr ⟨no.choose, no.choose_spec.1,
        no.choose_spec.2.1, by
          simpa [List.append_assoc] using (calc
            NLisp.CExpansion.treeAtPath source
                (conditionalPath ++ ([3] ++ no.choose)) =
              NLisp.CExpansion.treeAtPath conditionalTree ([3] ++ no.choose) :=
                NLisp.CExpansion.treeAtPath_append_eq_of_selected source conditionalTree
                  conditionalPath ([3] ++ no.choose) conditionalSelected
            _ = NLisp.CExpansion.treeAtPath noTree no.choose :=
              no.choose_spec.2.2)
        ⟩)

/-- A successful conditional read and a variable-occurrence membership proof
compose into exact typed reads for all three branches and a concrete source
path for whichever branch contains the occurrence. This joins reader success
inversion with the conditional collector/path partition. -/
theorem readTypedOutput_if_occurrence_paths_align_source
    (environment : TypedHoleEnvironment context)
    (head : NLisp.CMacroCopy.Atom)
    (conditionTree yesTree noTree : NLisp.CMacroCopy.Tree)
    (conditionExpr : Expr context .boolean)
    (yesExpr noExpr : Expr context resultType)
    (headIsIf : head.name = "if")
    (accepted : readTypedOutput environment
      (.list [.atom head, conditionTree, yesTree, noTree]) =
      some ⟨resultType, .ite conditionExpr yesExpr noExpr⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.ite conditionExpr yesExpr noExpr)) :
    readTypedOutput environment conditionTree = some ⟨.boolean, conditionExpr⟩ ∧
      readTypedOutput environment yesTree = some ⟨resultType, yesExpr⟩ ∧
      readTypedOutput environment noTree = some ⟨resultType, noExpr⟩ ∧
      ((occurrence ∈ collectTypedVariableOccurrences [0] conditionExpr ∧
        ∃ suffix, occurrence.path = [0] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom head, conditionTree, yesTree, noTree])
            ([1] ++ suffix) = NLisp.CExpansion.treeAtPath conditionTree suffix) ∨
       (occurrence ∈ collectTypedVariableOccurrences [1] yesExpr ∧
        ∃ suffix, occurrence.path = [1] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom head, conditionTree, yesTree, noTree])
            ([2] ++ suffix) = NLisp.CExpansion.treeAtPath yesTree suffix) ∨
       (occurrence ∈ collectTypedVariableOccurrences [2] noExpr ∧
        ∃ suffix, occurrence.path = [2] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom head, conditionTree, yesTree, noTree])
            ([3] ++ suffix) = NLisp.CExpansion.treeAtPath noTree suffix)) := by
  have branchReads := readTypedOutput_if_success_inv environment head
    conditionTree yesTree noTree conditionExpr yesExpr noExpr headIsIf accepted
  have paths := collectTypedConditional_occurrence_paths_align_source
    (.list [.atom head, conditionTree, yesTree, noTree]) conditionTree yesTree noTree
    (by simp [NLisp.CExpansion.treeAtPath])
    (by simp [NLisp.CExpansion.treeAtPath])
    (by simp [NLisp.CExpansion.treeAtPath])
    conditionExpr yesExpr noExpr [] occurrence member
  have paths' :
      (occurrence ∈ collectTypedVariableOccurrences [0] conditionExpr ∧
        ∃ suffix, occurrence.path = [0] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom head, conditionTree, yesTree, noTree])
            ([1] ++ suffix) = NLisp.CExpansion.treeAtPath conditionTree suffix) ∨
      (occurrence ∈ collectTypedVariableOccurrences [1] yesExpr ∧
        ∃ suffix, occurrence.path = [1] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom head, conditionTree, yesTree, noTree])
            ([2] ++ suffix) = NLisp.CExpansion.treeAtPath yesTree suffix) ∨
      (occurrence ∈ collectTypedVariableOccurrences [2] noExpr ∧
        ∃ suffix, occurrence.path = [2] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom head, conditionTree, yesTree, noTree])
            ([3] ++ suffix) = NLisp.CExpansion.treeAtPath noTree suffix) := by
    rcases paths with condition | rest
    · rcases condition with ⟨suffix, occurrenceMember, pathEq, treeEq⟩
      exact Or.inl ⟨by simpa using occurrenceMember, ⟨suffix, by simpa using pathEq,
        treeEq⟩⟩
    · rcases rest with yes | no
      · rcases yes with ⟨suffix, occurrenceMember, pathEq, treeEq⟩
        exact Or.inr (Or.inl ⟨by simpa using occurrenceMember,
          ⟨suffix, by simpa using pathEq, treeEq⟩⟩)
      · rcases no with ⟨suffix, occurrenceMember, pathEq, treeEq⟩
        exact Or.inr (Or.inr ⟨by simpa using occurrenceMember,
          ⟨suffix, by simpa using pathEq, treeEq⟩⟩)
  exact ⟨branchReads.1, branchReads.2.1, branchReads.2.2, paths'⟩

/-- Lift the conditional reader/path result through an arbitrary selected
conditional subtree in the root C tree. Branch reads remain unchanged while
each occurrence path gains the actual enclosing C prefix. -/
theorem readTypedOutput_if_occurrence_paths_align_source_at
    (environment : TypedHoleEnvironment context)
    (source conditionalTree : NLisp.CMacroCopy.Tree)
    (conditionalPath : List Nat)
    (conditionalSelected : NLisp.CExpansion.treeAtPath source conditionalPath =
      some conditionalTree)
    (head : NLisp.CMacroCopy.Atom)
    (conditionTree yesTree noTree : NLisp.CMacroCopy.Tree)
    (conditionSelected : NLisp.CExpansion.treeAtPath conditionalTree [1] =
      some conditionTree)
    (yesSelected : NLisp.CExpansion.treeAtPath conditionalTree [2] = some yesTree)
    (noSelected : NLisp.CExpansion.treeAtPath conditionalTree [3] = some noTree)
    (conditionExpr : Expr context .boolean)
    (yesExpr noExpr : Expr context resultType)
    (headIsIf : head.name = "if")
    (accepted : readTypedOutput environment
      (.list [.atom head, conditionTree, yesTree, noTree]) =
      some ⟨resultType, .ite conditionExpr yesExpr noExpr⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.ite conditionExpr yesExpr noExpr)) :
    readTypedOutput environment conditionTree = some ⟨.boolean, conditionExpr⟩ ∧
      readTypedOutput environment yesTree = some ⟨resultType, yesExpr⟩ ∧
      readTypedOutput environment noTree = some ⟨resultType, noExpr⟩ ∧
      ((occurrence ∈ collectTypedVariableOccurrences [0] conditionExpr ∧
        ∃ suffix, occurrence.path = [0] ++ suffix ∧
          NLisp.CExpansion.treeAtPath source
            (conditionalPath ++ [1] ++ suffix) =
              NLisp.CExpansion.treeAtPath conditionTree suffix) ∨
       (occurrence ∈ collectTypedVariableOccurrences [1] yesExpr ∧
        ∃ suffix, occurrence.path = [1] ++ suffix ∧
          NLisp.CExpansion.treeAtPath source
            (conditionalPath ++ [2] ++ suffix) =
              NLisp.CExpansion.treeAtPath yesTree suffix) ∨
       (occurrence ∈ collectTypedVariableOccurrences [2] noExpr ∧
        ∃ suffix, occurrence.path = [2] ++ suffix ∧
          NLisp.CExpansion.treeAtPath source
            (conditionalPath ++ [3] ++ suffix) =
              NLisp.CExpansion.treeAtPath noTree suffix)) := by
  have branchResult := readTypedOutput_if_occurrence_paths_align_source environment head
    conditionTree yesTree noTree conditionExpr yesExpr noExpr headIsIf accepted
    occurrence member
  have lifted := collectTypedConditional_occurrence_paths_align_source_at
    source conditionalTree conditionTree yesTree noTree conditionalPath
    conditionalSelected conditionSelected yesSelected noSelected
    conditionExpr yesExpr noExpr [] occurrence member
  exact ⟨branchResult.1, branchResult.2.1, branchResult.2.2.1, by
    rcases lifted with condition | rest
    · rcases condition with ⟨suffix, occurrenceMember, pathEq, treeEq⟩
      exact Or.inl ⟨by simpa using occurrenceMember, ⟨suffix, by simpa using pathEq,
        treeEq⟩⟩
    · rcases rest with yes | no
      · rcases yes with ⟨suffix, occurrenceMember, pathEq, treeEq⟩
        exact Or.inr (Or.inl ⟨by simpa using occurrenceMember,
          ⟨suffix, by simpa using pathEq, treeEq⟩⟩)
      · rcases no with ⟨suffix, occurrenceMember, pathEq, treeEq⟩
        exact Or.inr (Or.inr ⟨by simpa using occurrenceMember,
          ⟨suffix, by simpa using pathEq, treeEq⟩⟩)⟩

/-- Compose two successful conditionals when the inner conditional is the
outer then branch. An occurrence in any inner branch is mapped all the way to
the corresponding path in the complete outer C tree. -/
theorem readTypedOutput_nestedIf_occurrence_paths_align_source
    (environment : TypedHoleEnvironment context)
    (outerHead innerHead : NLisp.CMacroCopy.Atom)
    (outerConditionTree innerConditionTree innerYesTree innerNoTree
      outerElseTree : NLisp.CMacroCopy.Tree)
    (outerConditionExpr innerConditionExpr : Expr context .boolean)
    (innerYesExpr innerNoExpr outerElseExpr : Expr context resultType)
    (outerHeadIsIf : outerHead.name = "if")
    (innerHeadIsIf : innerHead.name = "if")
    (accepted : readTypedOutput environment
      (.list [.atom outerHead, outerConditionTree,
        .list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree],
        outerElseTree]) =
      some ⟨resultType,
        .ite outerConditionExpr (.ite innerConditionExpr innerYesExpr innerNoExpr)
          outerElseExpr⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.ite innerConditionExpr innerYesExpr innerNoExpr)) :
    readTypedOutput environment innerConditionTree =
        some ⟨.boolean, innerConditionExpr⟩ ∧
      readTypedOutput environment innerYesTree = some ⟨resultType, innerYesExpr⟩ ∧
      readTypedOutput environment innerNoTree = some ⟨resultType, innerNoExpr⟩ ∧
      ((occurrence ∈ collectTypedVariableOccurrences [0] innerConditionExpr ∧
        ∃ suffix, occurrence.path = [0] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom outerHead, outerConditionTree,
              .list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree],
              outerElseTree]) ([2, 1] ++ suffix) =
                NLisp.CExpansion.treeAtPath innerConditionTree suffix) ∨
       (occurrence ∈ collectTypedVariableOccurrences [1] innerYesExpr ∧
        ∃ suffix, occurrence.path = [1] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom outerHead, outerConditionTree,
              .list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree],
              outerElseTree]) ([2, 2] ++ suffix) =
                NLisp.CExpansion.treeAtPath innerYesTree suffix) ∨
       (occurrence ∈ collectTypedVariableOccurrences [2] innerNoExpr ∧
        ∃ suffix, occurrence.path = [2] ++ suffix ∧
          NLisp.CExpansion.treeAtPath
            (.list [.atom outerHead, outerConditionTree,
              .list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree],
              outerElseTree]) ([2, 3] ++ suffix) =
                NLisp.CExpansion.treeAtPath innerNoTree suffix)) := by
  have outerReads := readTypedOutput_if_success_inv environment outerHead
    outerConditionTree
    (.list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree])
    outerElseTree outerConditionExpr
    (.ite innerConditionExpr innerYesExpr innerNoExpr) outerElseExpr
    outerHeadIsIf accepted
  have innerAtRoot := readTypedOutput_if_occurrence_paths_align_source_at
    environment
    (.list [.atom outerHead, outerConditionTree,
      .list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree],
      outerElseTree])
    (.list [.atom innerHead, innerConditionTree, innerYesTree, innerNoTree])
    [2] (by simp [NLisp.CExpansion.treeAtPath]) innerHead
    innerConditionTree innerYesTree innerNoTree
    (by simp [NLisp.CExpansion.treeAtPath])
    (by simp [NLisp.CExpansion.treeAtPath])
    (by simp [NLisp.CExpansion.treeAtPath])
    innerConditionExpr innerYesExpr innerNoExpr innerHeadIsIf
    outerReads.2.1 occurrence member
  exact innerAtRoot

/-- Addition operand paths can be translated when the typed expression already
has a constructor prefix, as happens when an addition is nested under another
reader form. -/
theorem collectTypedAddition_occurrence_paths_align_source_at
    (basePath : List Nat)
    (source leftTree rightTree : NLisp.CMacroCopy.Tree)
    (leftSelected : NLisp.CExpansion.treeAtPath source [1] = some leftTree)
    (rightSelected : NLisp.CExpansion.treeAtPath source [2] = some rightTree)
    (leftExpr rightExpr : Expr context .integer)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences basePath
      (.app (.app (.builtin .add) leftExpr) rightExpr)) :
    (∃ suffix,
      occurrence.path = basePath ++ [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath leftTree suffix) ∨
    (∃ suffix,
      occurrence.path = basePath ++ [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath source ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath rightTree suffix) := by
  simp only [collectTypedVariableOccurrences, List.append_assoc] at member
  simp only [List.nil_append] at member
  have splitOperands : occurrence ∈
        collectTypedVariableOccurrences (basePath ++ [0, 1]) leftExpr ∨
          occurrence ∈ collectTypedVariableOccurrences (basePath ++ [1]) rightExpr := by
    exact typedReader_mem_append_split occurrence _ _ member
  rcases splitOperands with leftMember | rightMember
  · obtain ⟨suffix, pathEq⟩ :=
      collectTypedVariableOccurrences_paths_extend_base
        (basePath ++ [0, 1]) leftExpr occurrence leftMember
    exact Or.inl ⟨suffix, by simpa [List.append_assoc] using pathEq,
      NLisp.CExpansion.treeAtPath_append_eq_of_selected source leftTree [1]
        suffix leftSelected⟩
  · obtain ⟨suffix, pathEq⟩ :=
      collectTypedVariableOccurrences_paths_extend_base
        (basePath ++ [1]) rightExpr occurrence rightMember
    exact Or.inr ⟨suffix, by simpa [List.append_assoc] using pathEq,
      NLisp.CExpansion.treeAtPath_append_eq_of_selected source rightTree [2]
        suffix rightSelected⟩

/-- A successful nested `(to-float (+ left right))` read composes two reader
inversions and two path maps. It preserves both operand reads, the typed
occurrence's constructor path, and the corresponding concrete C argument
subtree path. -/
theorem readTyped_toFloat_add_occurrence_paths_align_source
    (environment : TypedHoleEnvironment context)
    (floatHead addHead : NLisp.CMacroCopy.Atom)
    (left right : NLisp.CMacroCopy.Tree)
    (leftTerm rightTerm : Expr context .integer)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped environment
      (.list [.atom floatHead,
        .list [.atom addHead, left, right]]) =
        some ⟨.floating,
          .app (.builtin .toFloat)
            (.app (.app (.builtin .add) leftTerm) rightTerm)⟩)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .toFloat)
        (.app (.app (.builtin .add) leftTerm) rightTerm))) :
    readTyped environment left = some ⟨.integer, leftTerm⟩ ∧
      readTyped environment right = some ⟨.integer, rightTerm⟩ ∧
      ((∃ suffix,
        occurrence.path = [1, 0, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath
          (.list [.atom floatHead, .list [.atom addHead, left, right]])
          ([1, 1] ++ suffix) = NLisp.CExpansion.treeAtPath left suffix) ∨
       (∃ suffix,
        occurrence.path = [1, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath
          (.list [.atom floatHead, .list [.atom addHead, left, right]])
          ([1, 2] ++ suffix) = NLisp.CExpansion.treeAtPath right suffix)) := by
  have floatArgumentRead :=
    readTyped_toFloat_success_inv_of_head environment floatHead
      (.list [.atom addHead, left, right])
      (.app (.app (.builtin .add) leftTerm) rightTerm)
      floatHeadIsToFloat accepted
  have addArgumentRead := readTyped_add_success_inv environment addHead left right
    leftTerm rightTerm addHeadIsAdd floatArgumentRead
  have occurrenceBelowFloatArgument :
      occurrence ∈ collectTypedVariableOccurrences [1]
        (.app (.app (.builtin .add) leftTerm) rightTerm) := by
    change occurrence ∈
      collectTypedVariableOccurrences [0] (.builtin .toFloat) ++
        collectTypedVariableOccurrences [1]
          (.app (.app (.builtin .add) leftTerm) rightTerm) at member
    simpa [collectTypedVariableOccurrences] using member
  have innerPaths := collectTypedAddition_occurrence_paths_align_source_at
    [1] (.list [.atom addHead, left, right]) left right (by
      simp [NLisp.CExpansion.treeAtPath]) (by
      simp [NLisp.CExpansion.treeAtPath]) leftTerm rightTerm occurrence
      occurrenceBelowFloatArgument
  have argumentSelected : NLisp.CExpansion.treeAtPath
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1] =
        some (.list [.atom addHead, left, right]) := by
    simp [NLisp.CExpansion.treeAtPath]
  rcases innerPaths with ⟨suffix, occurrencePath, innerSelected⟩ |
    ⟨suffix, occurrencePath, innerSelected⟩
  · refine ⟨addArgumentRead.1, addArgumentRead.2, Or.inl ⟨suffix, ?_, ?_⟩⟩
    · simpa using occurrencePath
    · calc
        NLisp.CExpansion.treeAtPath
            (.list [.atom floatHead, .list [.atom addHead, left, right]])
            ([1] ++ ([1] ++ suffix)) =
          NLisp.CExpansion.treeAtPath (.list [.atom addHead, left, right])
            ([1] ++ suffix) :=
              NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [1]
                ([1] ++ suffix) argumentSelected
        _ = NLisp.CExpansion.treeAtPath left suffix := innerSelected
  · refine ⟨addArgumentRead.1, addArgumentRead.2, Or.inr ⟨suffix, ?_, ?_⟩⟩
    · simpa using occurrencePath
    · calc
        NLisp.CExpansion.treeAtPath
            (.list [.atom floatHead, .list [.atom addHead, left, right]])
            ([1] ++ ([2] ++ suffix)) =
          NLisp.CExpansion.treeAtPath (.list [.atom addHead, left, right])
            ([2] ++ suffix) :=
              NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [1]
                ([2] ++ suffix) argumentSelected
        _ = NLisp.CExpansion.treeAtPath right suffix := innerSelected

/-- At the left operand of a successfully decoded addition, a typed variable
read identifies the exact ordered C name-table row and concrete binding
identity. The concrete source path is retained explicitly. -/
theorem readTyped_add_left_variable_selects_nameEntry
    (entries : List NLisp.CNameResolution.Entry)
    (head atom : NLisp.CMacroCopy.Atom)
    (right : NLisp.CMacroCopy.Tree)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries))
      .integer)
    (rightTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries))
      .integer)
    (entry : NLisp.CNameResolution.Entry)
    (left : NLisp.CMacroCopy.Tree)
    (leftShape : left = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (headIsAdd : head.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom head, left, right]) =
        some ⟨.integer, .app (.app (.builtin .add) (.var value)) rightTerm⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, right]) [1] =
        some (.atom atom) := by
  have leftRead := readTyped_add_success_inv
    (typedEnvironmentOfNameEntries (fun _ => .integer) entries) head left right
    (.var value) rightTerm headIsAdd accepted
  have atomRead : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.atom atom) = some ⟨.integer, .var value⟩ := by
    rw [leftShape] at leftRead
    exact leftRead.1
  have selectedResult := readTyped_atom_variable_result_selects_entry_and_identity
    (fun _ => .integer) entries atom entry value selected notTrue notFalse notUnit
      notString notCharacter notFloat notInteger atomRead
  have sourcePath : NLisp.CExpansion.treeAtPath
      (.list [.atom head, left, right]) [1] = some (.atom atom) := by
    simp [leftShape, NLisp.CExpansion.treeAtPath]
  exact ⟨selectedResult.1, selectedResult.2, sourcePath⟩

/-- The symmetric result for a direct variable at addition's right operand;
the typed binder identity and ordered name-table index survive at C path
`[2]`. -/
theorem readTyped_add_right_variable_selects_nameEntry
    (entries : List NLisp.CNameResolution.Entry)
    (head atom : NLisp.CMacroCopy.Atom)
    (left : NLisp.CMacroCopy.Tree)
    (leftTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries))
      .integer)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries))
      .integer)
    (entry : NLisp.CNameResolution.Entry)
    (right : NLisp.CMacroCopy.Tree)
    (rightShape : right = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (headIsAdd : head.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom head, left, right]) =
        some ⟨.integer, .app (.app (.builtin .add) leftTerm) (.var value)⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, right]) [2] =
        some (.atom atom) := by
  have rightRead := readTyped_add_success_inv
    (typedEnvironmentOfNameEntries (fun _ => .integer) entries) head left right
    leftTerm (.var value) headIsAdd accepted
  have atomRead : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.atom atom) = some ⟨.integer, .var value⟩ := by
    rw [rightShape] at rightRead
    exact rightRead.2
  have selectedResult := readTyped_atom_variable_result_selects_entry_and_identity
    (fun _ => .integer) entries atom entry value selected notTrue notFalse notUnit
      notString notCharacter notFloat notInteger atomRead
  have sourcePath : NLisp.CExpansion.treeAtPath
      (.list [.atom head, left, right]) [2] = some (.atom atom) := by
    simp [rightShape, NLisp.CExpansion.treeAtPath]
  exact ⟨selectedResult.1, selectedResult.2, sourcePath⟩

/-- Compose the left-variable name-resolution result through a successful
nested `to-float` read. This carries the inner addition's C argument path
`[1]` to the corresponding path `[1,1]` in the complete input tree. -/
theorem readTyped_toFloat_add_left_variable_selects_nameEntry
    (entries : List NLisp.CNameResolution.Entry)
    (floatHead addHead atom : NLisp.CMacroCopy.Atom)
    (left right : NLisp.CMacroCopy.Tree)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (rightTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry)
    (leftShape : left = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) =
        some ⟨.floating,
          .app (.builtin .toFloat)
            (.app (.app (.builtin .add) (.var value)) rightTerm)⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath
        (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1, 1] =
          some (.atom atom) := by
  have innerRead := readTyped_toFloat_success_inv_of_head
    (typedEnvironmentOfNameEntries (fun _ => .integer) entries) floatHead
    (.list [.atom addHead, left, right])
    (.app (.app (.builtin .add) (.var value)) rightTerm)
    floatHeadIsToFloat accepted
  have innerSelected := readTyped_add_left_variable_selects_nameEntry entries
    addHead atom right value rightTerm entry left leftShape selected notTrue notFalse
    notUnit notString notCharacter notFloat notInteger addHeadIsAdd innerRead
  have argumentSelected : NLisp.CExpansion.treeAtPath
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1] =
        some (.list [.atom addHead, left, right]) := by
    simp [NLisp.CExpansion.treeAtPath]
  have nestedPath : NLisp.CExpansion.treeAtPath
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1, 1] =
        some (.atom atom) := by
    calc
      NLisp.CExpansion.treeAtPath
          (.list [.atom floatHead, .list [.atom addHead, left, right]])
          ([1] ++ [1]) =
        NLisp.CExpansion.treeAtPath (.list [.atom addHead, left, right]) [1] :=
          NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [1] [1]
            argumentSelected
      _ = some (.atom atom) := innerSelected.2.2
  exact ⟨innerSelected.1, innerSelected.2.1, nestedPath⟩

/-- The corresponding nested right-variable result at complete C input path
`[1,2]`. -/
theorem readTyped_toFloat_add_right_variable_selects_nameEntry
    (entries : List NLisp.CNameResolution.Entry)
    (floatHead addHead atom : NLisp.CMacroCopy.Atom)
    (left right : NLisp.CMacroCopy.Tree)
    (leftTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry)
    (rightShape : right = .atom atom)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped
      (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) =
        some ⟨.floating,
          .app (.builtin .toFloat)
            (.app (.app (.builtin .add) leftTerm) (.var value))⟩) :
    NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = entry.identity ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath
        (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1, 2] =
          some (.atom atom) := by
  have innerRead := readTyped_toFloat_success_inv_of_head
    (typedEnvironmentOfNameEntries (fun _ => .integer) entries) floatHead
    (.list [.atom addHead, left, right])
    (.app (.app (.builtin .add) leftTerm) (.var value))
    floatHeadIsToFloat accepted
  have innerSelected := readTyped_add_right_variable_selects_nameEntry entries
    addHead atom left leftTerm value entry right rightShape selected notTrue notFalse
    notUnit notString notCharacter notFloat notInteger addHeadIsAdd innerRead
  have argumentSelected : NLisp.CExpansion.treeAtPath
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1] =
        some (.list [.atom addHead, left, right]) := by
    simp [NLisp.CExpansion.treeAtPath]
  have nestedPath : NLisp.CExpansion.treeAtPath
      (.list [.atom floatHead, .list [.atom addHead, left, right]]) [1, 2] =
        some (.atom atom) := by
    calc
      NLisp.CExpansion.treeAtPath
          (.list [.atom floatHead, .list [.atom addHead, left, right]])
          ([1] ++ [2]) =
        NLisp.CExpansion.treeAtPath (.list [.atom addHead, left, right]) [2] :=
          NLisp.CExpansion.treeAtPath_append_eq_of_selected _ _ [1] [2]
            argumentSelected
      _ = some (.atom atom) := innerSelected.2.2
  exact ⟨innerSelected.1, innerSelected.2.1, nestedPath⟩

/-- A direct variable argument in a typed invocation identifies the same
concrete name-table row as the corresponding C input atom. The argument index
becomes the C input path `index+1`; when interface realization and the C
identity agree, abstraction recovers the declared binding role. -/
theorem TypedArgumentReads.directVariableArgument_has_abstract_role
    (code : BindingCode) (instantiation : BindingInstantiation)
    (interpret : Nat → NLisp.TypedExpansion.Ty)
    (entries : List NLisp.CNameResolution.Entry)
    (head atom : NLisp.CMacroCopy.Atom)
    (arguments : List NLisp.CMacroCopy.Tree)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term))
    (reads : TypedArgumentReads (typedEnvironmentOfNameEntries interpret entries)
      arguments slots)
    (index : Nat) (entry : NLisp.CNameResolution.Entry)
    (binding : AbstractBinding)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (argumentAt : arguments.get? index = some (.atom atom))
    (slotAt : slots.get? index =
      some ⟨interpret entry.typeTag, .var variableIndex⟩)
    (entryIdentityMatchesToken : entry.identity = atom.token)
    (bindingRealizes : instantiation.realize binding = entry.identity)
    (realizationsAgree : code.realize binding = instantiation.realize binding) :
    ∃ value : NLisp.TypedExpansion.Var
        (NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope interpret entries))
        (interpret entry.typeTag),
      NLisp.MacroContractPreservation.readTyped
          (typedEnvironmentOfNameEntries interpret entries) (.atom atom) =
        some ⟨interpret entry.typeTag, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope interpret entries) value = entry.identity ∧
      NLisp.CExpansion.treeAtPath (.list (.atom head :: arguments))
        [index + 1] = some (.atom atom) ∧
      (abstractAtom code atom).binding = binding := by
  obtain ⟨value, readerResult, _indexEq⟩ := TypedArgumentReads.get?_variable_read
    (typedEnvironmentOfNameEntries interpret entries) arguments slots reads
    index (.atom atom) (interpret entry.typeTag) variableIndex argumentAt slotAt
  have selectedIdentity := readTyped_atom_variable_result_selects_entry_and_identity
    interpret entries atom entry value selected notTrue notFalse notUnit notString
    notCharacter notFloat notInteger readerResult
  have argumentPath : NLisp.CExpansion.treeAtPath
      (.list (.atom head :: arguments)) [index + 1] = some (.atom atom) := by
    have indexSuccessor : index + 1 = Nat.succ index := by omega
    rw [indexSuccessor]
    simp [NLisp.CExpansion.treeAtPath, argumentAt]
  have codeRealizes : code.realize binding = atom.token := by
    calc
      code.realize binding = instantiation.realize binding := realizationsAgree
      _ = entry.identity := bindingRealizes
      _ = atom.token := entryIdentityMatchesToken
  exact ⟨value, readerResult, selectedIdentity.1, argumentPath,
    abstractAtom_binding_eq_of_realizes code atom binding codeRealizes⟩

/-- Compose the unary reader with the direct variable-leaf resolver. A typed
occurrence under `not` is connected to the concrete argument atom at C path
`[1]`, including its selected scope identity and abstract binding role. -/
theorem readTyped_not_variable_has_abstract_role
    (code : BindingCode) (instantiation : BindingInstantiation)
    (entries : List NLisp.CNameResolution.Entry)
    (head atom : NLisp.CMacroCopy.Atom)
    (entry : NLisp.CNameResolution.Entry) (binding : AbstractBinding)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .boolean) entries))
      .boolean)
    (headIsNot : head.name = "not")
    (accepted : NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries (fun _ => .boolean) entries)
      (.list [.atom head, .atom atom]) =
      some ⟨.boolean, .app (.builtin .not) (.var value)⟩)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (entryIdentity : entry.identity = atom.token)
    (notTrue : atom.name ≠ "true")
    (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit")
    (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (bindingRealizes : instantiation.realize binding = atom.token)
    (realizationsAgree : code.realize binding = instantiation.realize binding) :
    ({ context := NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope (fun _ => .boolean) entries),
        type := .boolean, path := [1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences [] (.app (.builtin .not) (.var value)) ∧
      NLisp.MacroContractPreservation.readTyped
        (typedEnvironmentOfNameEntries (fun _ => .boolean) entries) (.atom atom) =
        some ⟨.boolean, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .boolean) entries) value = atom.token ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, .atom atom]) [1] =
        some (.atom atom) ∧
      (abstractAtom code atom).binding = binding := by
  have operandRead := readTyped_not_success_inv_of_head
    (typedEnvironmentOfNameEntries (fun _ => .boolean) entries) head (.atom atom)
    (.var value) headIsNot accepted
  have identity := readTyped_atom_variable_result_selects_entry_and_identity
    (fun _ => .boolean) entries atom entry value selected
    notTrue notFalse notUnit notString notCharacter notFloat notInteger operandRead
  have path : NLisp.CExpansion.treeAtPath
      (.list [.atom head, .atom atom]) [1] = some (.atom atom) := by
    simp [NLisp.CExpansion.treeAtPath]
  have codeRealizes : code.realize binding = atom.token := by
    exact realizationsAgree.trans bindingRealizes
  exact ⟨by simp [collectTypedVariableOccurrences], operandRead,
    identity.1.trans entryIdentity, path,
    abstractAtom_binding_eq_of_realizes code atom binding codeRealizes⟩

/-- Compose integer-addition reader inversion, left-operand source-path
alignment, and name-role abstraction for a direct variable leaf. -/
theorem readTyped_add_left_variable_has_abstract_role
    (code : BindingCode) (instantiation : BindingInstantiation)
    (entries : List NLisp.CNameResolution.Entry)
    (head atom : NLisp.CMacroCopy.Atom) (right : NLisp.CMacroCopy.Tree)
    (rightTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry) (binding : AbstractBinding)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (headIsAdd : head.name = "+")
    (accepted : readTyped (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom head, .atom atom, right]) =
      some ⟨.integer, .app (.app (.builtin .add) (.var value)) rightTerm⟩)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (entryIdentity : entry.identity = atom.token)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (bindingRealizes : instantiation.realize binding = atom.token)
    (realizationsAgree : code.realize binding = instantiation.realize binding) :
    ({ context := NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope (fun _ => .integer) entries),
        type := .integer, path := [0, 1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences []
          (.app (.app (.builtin .add) (.var value)) rightTerm) ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = atom.token ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, .atom atom, right]) [1] =
        some (.atom atom) ∧
      (abstractAtom code atom).binding = binding := by
  have nameEntry := readTyped_add_left_variable_selects_nameEntry entries head atom
    right value rightTerm entry (.atom atom) rfl selected notTrue notFalse notUnit
    notString notCharacter notFloat notInteger headIsAdd accepted
  have codeRealizes : code.realize binding = atom.token :=
    realizationsAgree.trans bindingRealizes
  exact ⟨by simp [collectTypedVariableOccurrences], nameEntry.1.trans entryIdentity,
    nameEntry.2.1, nameEntry.2.2,
    abstractAtom_binding_eq_of_realizes code atom binding codeRealizes⟩

/-- The right-operand counterpart: its typed occurrence path is `[1]` and
its concrete C argument path is `[2]`. -/
theorem readTyped_add_right_variable_has_abstract_role
    (code : BindingCode) (instantiation : BindingInstantiation)
    (entries : List NLisp.CNameResolution.Entry)
    (head atom : NLisp.CMacroCopy.Atom) (left : NLisp.CMacroCopy.Tree)
    (leftTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry) (binding : AbstractBinding)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (headIsAdd : head.name = "+")
    (accepted : readTyped (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom head, left, .atom atom]) =
      some ⟨.integer, .app (.app (.builtin .add) leftTerm) (.var value)⟩)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (entryIdentity : entry.identity = atom.token)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (bindingRealizes : instantiation.realize binding = atom.token)
    (realizationsAgree : code.realize binding = instantiation.realize binding) :
    ({ context := NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope (fun _ => .integer) entries),
        type := .integer, path := [1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences []
          (.app (.app (.builtin .add) leftTerm) (.var value)) ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = atom.token ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath (.list [.atom head, left, .atom atom]) [2] =
        some (.atom atom) ∧
      (abstractAtom code atom).binding = binding := by
  have nameEntry := readTyped_add_right_variable_selects_nameEntry entries head atom
    left leftTerm value entry (.atom atom) rfl selected notTrue notFalse notUnit
    notString notCharacter notFloat notInteger headIsAdd accepted
  have codeRealizes : code.realize binding = atom.token :=
    realizationsAgree.trans bindingRealizes
  have occurrenceMember :
      ({ context := NLisp.ScopedSyntax.types
            (NLisp.CNameResolution.scope (fun _ => .integer) entries),
          type := .integer, path := [1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences []
          (.app (.app (.builtin .add) leftTerm) (.var value)) := by
    change _ ∈ collectTypedVariableOccurrences [0, 1] leftTerm ++
      collectTypedVariableOccurrences [1] (.var value)
    exact (NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
      (Or.inr (by simp [collectTypedVariableOccurrences]))
  exact ⟨occurrenceMember, nameEntry.1.trans entryIdentity,
    nameEntry.2.1, nameEntry.2.2,
    abstractAtom_binding_eq_of_realizes code atom binding codeRealizes⟩

/-- Compose the typed `to-float` and addition readers for a left variable
leaf, carrying its typed AST occurrence all the way to the concrete C atom
and its abstract binding role. -/
theorem readTyped_toFloat_add_left_variable_has_abstract_role
    (code : BindingCode) (instantiation : BindingInstantiation)
    (entries : List NLisp.CNameResolution.Entry)
    (floatHead addHead atom : NLisp.CMacroCopy.Atom)
    (right : NLisp.CMacroCopy.Tree)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (rightTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry) (binding : AbstractBinding)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom floatHead, .list [.atom addHead, .atom atom, right]]) =
      some ⟨.floating,
        .app (.builtin .toFloat)
          (.app (.app (.builtin .add) (.var value)) rightTerm)⟩)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (entryIdentity : entry.identity = atom.token)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (bindingRealizes : instantiation.realize binding = atom.token)
    (realizationsAgree : code.realize binding = instantiation.realize binding) :
    ({ context := NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope (fun _ => .integer) entries),
        type := .integer, path := [1, 0, 1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences []
          (.app (.builtin .toFloat)
            (.app (.app (.builtin .add) (.var value)) rightTerm)) ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = atom.token ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath
        (.list [.atom floatHead, .list [.atom addHead, .atom atom, right]]) [1, 1] =
          some (.atom atom) ∧
      (abstractAtom code atom).binding = binding := by
  have resolved := readTyped_toFloat_add_left_variable_selects_nameEntry entries
    floatHead addHead atom (.atom atom) right value rightTerm entry rfl selected
    notTrue notFalse notUnit notString notCharacter notFloat notInteger
    floatHeadIsToFloat addHeadIsAdd accepted
  have codeRealizes : code.realize binding = atom.token :=
    realizationsAgree.trans bindingRealizes
  exact ⟨by simp [collectTypedVariableOccurrences], resolved.1.trans entryIdentity,
    resolved.2.1, resolved.2.2,
    abstractAtom_binding_eq_of_realizes code atom binding codeRealizes⟩

/-- The right-variable leaf in nested `to-float`/addition has typed path
`[1,1]` and source C path `[1,2]`. -/
theorem readTyped_toFloat_add_right_variable_has_abstract_role
    (code : BindingCode) (instantiation : BindingInstantiation)
    (entries : List NLisp.CNameResolution.Entry)
    (floatHead addHead atom : NLisp.CMacroCopy.Atom)
    (left : NLisp.CMacroCopy.Tree)
    (leftTerm : Expr
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (value : NLisp.TypedExpansion.Var
      (NLisp.ScopedSyntax.types
        (NLisp.CNameResolution.scope (fun _ => .integer) entries)) .integer)
    (entry : NLisp.CNameResolution.Entry) (binding : AbstractBinding)
    (floatHeadIsToFloat : floatHead.name = "to-float")
    (addHeadIsAdd : addHead.name = "+")
    (accepted : readTyped (typedEnvironmentOfNameEntries (fun _ => .integer) entries)
      (.list [.atom floatHead, .list [.atom addHead, left, .atom atom]]) =
      some ⟨.floating,
        .app (.builtin .toFloat)
          (.app (.app (.builtin .add) leftTerm) (.var value))⟩)
    (selected : NLisp.CNameResolution.findName entries atom.name = some entry)
    (entryIdentity : entry.identity = atom.token)
    (notTrue : atom.name ≠ "true") (notFalse : atom.name ≠ "false")
    (notUnit : atom.name ≠ "unit") (notString : ¬ atom.name.startsWith "\"")
    (notCharacter : ¬ atom.name.startsWith "#\\")
    (notFloat : NLisp.Lexical.floatLiteral atom.name.toList = false)
    (notInteger : NLisp.Lexical.integerLiteral atom.name.toList = false)
    (bindingRealizes : instantiation.realize binding = atom.token)
    (realizationsAgree : code.realize binding = instantiation.realize binding) :
    ({ context := NLisp.ScopedSyntax.types
          (NLisp.CNameResolution.scope (fun _ => .integer) entries),
        type := .integer, path := [1, 1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences []
          (.app (.builtin .toFloat)
            (.app (.app (.builtin .add) leftTerm) (.var value))) ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => .integer) entries) value = atom.token ∧
      entries.get? value.index = some entry ∧
      NLisp.CExpansion.treeAtPath
        (.list [.atom floatHead, .list [.atom addHead, left, .atom atom]]) [1, 2] =
          some (.atom atom) ∧
      (abstractAtom code atom).binding = binding := by
  have resolved := readTyped_toFloat_add_right_variable_selects_nameEntry entries
    floatHead addHead atom left (.atom atom) leftTerm value entry rfl selected
    notTrue notFalse notUnit notString notCharacter notFloat notInteger
    floatHeadIsToFloat addHeadIsAdd accepted
  have codeRealizes : code.realize binding = atom.token :=
    realizationsAgree.trans bindingRealizes
  have occurrenceMember :
      ({ context := NLisp.ScopedSyntax.types
            (NLisp.CNameResolution.scope (fun _ => .integer) entries),
          type := .integer, path := [1, 1], value := value } : TypedVariableOccurrence) ∈
        collectTypedVariableOccurrences []
          (.app (.builtin .toFloat)
            (.app (.app (.builtin .add) leftTerm) (.var value))) := by
    change _ ∈ collectTypedVariableOccurrences [1, 0, 1] leftTerm ++
      collectTypedVariableOccurrences [1, 1] (.var value)
    exact (NLisp.MacroContractPreservation.list_mem_append_iff _ _ _).2
      (Or.inr (by simp [collectTypedVariableOccurrences]))
  exact ⟨occurrenceMember, resolved.1.trans entryIdentity,
    resolved.2.1, resolved.2.2,
    abstractAtom_binding_eq_of_realizes code atom binding codeRealizes⟩

end NLisp.ProofSharing
