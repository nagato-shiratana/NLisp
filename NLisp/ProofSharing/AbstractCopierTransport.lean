import NLisp.ProofSharing.DerivationTemplate
import NLisp.ProofSharing.ReferenceTree
import NLisp.ProofSharing.SharedDAG
import NLisp.CExpansion

/-! # A symbolic literal-copy slice of copier transport

This module lifts the existing arbitrary-tree copier structure theorem to
abstract syntax when the hole and rename environments are empty. Every
ordinary list in the body must satisfy the actual C dispatch guard. No fresh
binders are generated in this slice, so the result is a copier-transport
lemma, not a whole expansion-derivation transport theorem.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion

noncomputable def setTreeOrigin (origin : Nat) : Tree → Tree :=
  Tree.rec
    (motive_1 := fun _ => Tree)
    (motive_2 := fun _ => List Tree)
    (fun atom => Tree.atom { atom with origin := some origin })
    (fun children recursive => Tree.list recursive)
    []
    (fun _ _ head tail => head :: tail)

@[simp] theorem setTreeOrigin_list (origin : Nat) (trees : List Tree) :
    setTreeOrigin origin (.list trees) = .list (trees.map (setTreeOrigin origin)) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      have tailEq :
          Tree.rec_1
              (motive_1 := fun _ => Tree)
              (motive_2 := fun _ => List Tree)
              (fun atom => Tree.atom { atom with origin := some origin })
              (fun _ children => Tree.list children) []
              (fun _ _ first rest => first :: rest) tail =
            List.map (setTreeOrigin origin) tail := by
        have h := ih
        simp only [setTreeOrigin] at h
        exact Tree.list.inj h
      cases head <;> simp only [Tree.rec_1, List.map_cons, setTreeOrigin, tailEq]

/-- Exact structural output for a counter-neutral copy with no rename entries:
captured holes are inserted unchanged, while literal atoms receive the active
macro origin. The safe-dispatch condition below ensures every list follows
this recursive case rather than macro or special-form dispatch. -/
noncomputable def copyOutputWithHoles (origin : Nat) (holes : Holes) : Tree → Tree :=
  Tree.rec
    (motive_1 := fun _ => Tree)
    (motive_2 := fun _ => List Tree)
    (fun atom =>
      match lookup atom.name holes with
      | some captured => captured
      | none => Tree.atom { atom with origin := some origin })
    (fun _ children => Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

/-- The abstract counterpart of `copyOutputWithHoles`. Captured values are
looked up by their source spelling, while non-hole atoms retain their
abstract binding and receive the active macro origin. -/
noncomputable def copyAbstractOutputWithHoles (origin : Nat)
    (holes : List (String × AbstractTree)) : AbstractTree → AbstractTree :=
  AbstractTree.rec
    (motive_1 := fun _ => AbstractTree)
    (motive_2 := fun _ => List AbstractTree)
    (fun atom =>
      match lookup atom.name holes with
      | some captured => captured
      | none => AbstractTree.atom { atom with origin := some origin })
    (fun _ children => AbstractTree.list children)
    []
    (fun _ _ head tail => head :: tail)

@[simp] theorem copyAbstractOutputWithHoles_list (origin : Nat)
    (holes : List (String × AbstractTree)) (trees : List AbstractTree) :
    copyAbstractOutputWithHoles origin holes (.list trees) =
      .list (trees.map (copyAbstractOutputWithHoles origin holes)) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      have tailEq :
          AbstractTree.rec_1
              (motive_1 := fun _ => AbstractTree)
              (motive_2 := fun _ => List AbstractTree)
              (fun atom =>
                match lookup atom.name holes with
                | some captured => captured
                | none => AbstractTree.atom { atom with origin := some origin })
              (fun _ children => AbstractTree.list children) []
              (fun _ _ first rest => first :: rest) tail =
            List.map (copyAbstractOutputWithHoles origin holes) tail := by
        have h := ih
        simp only [copyAbstractOutputWithHoles] at h
        exact AbstractTree.list.inj h
      cases head <;>
        simp only [AbstractTree.rec_1, List.map_cons, copyAbstractOutputWithHoles,
          tailEq]

theorem copyAbstractOutputWithHoles_recList (origin : Nat)
    (holes : List (String × AbstractTree)) (trees : List AbstractTree) :
    AbstractTree.rec_1
        (motive_1 := fun _ => AbstractTree)
        (motive_2 := fun _ => List AbstractTree)
        (fun atom =>
          match lookup atom.name holes with
          | some captured => captured
          | none => AbstractTree.atom { atom with origin := some origin })
        (fun _ children => AbstractTree.list children) []
        (fun _ _ head tail => head :: tail) trees =
      trees.map (copyAbstractOutputWithHoles origin holes) := by
  have result := copyAbstractOutputWithHoles_list origin holes trees
  exact AbstractTree.list.inj result

theorem lookup_instantiatedAbstractHoles (code : BindingCode)
    (holes : List (String × AbstractTree)) (name : String) :
    lookup name (holes.map (fun (entry : String × AbstractTree) =>
      (entry.1, instantiateTree code entry.2))) =
      Option.map (instantiateTree code) (lookup name holes) := by
  induction holes with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨key, value⟩
      by_cases equal : name = key
      · simp [lookup, equal]
      · simp [lookup, equal, ih]

@[simp] theorem copyOutputWithHoles_list (origin : Nat) (holes : Holes)
    (trees : List Tree) :
    copyOutputWithHoles origin holes (.list trees) =
      .list (trees.map (copyOutputWithHoles origin holes)) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      have tailEq :
          Tree.rec_1
              (motive_1 := fun _ => Tree)
              (motive_2 := fun _ => List Tree)
              (fun atom =>
                match lookup atom.name holes with
                | some captured => captured
                | none => Tree.atom { atom with origin := some origin })
              (fun _ children => Tree.list children) []
              (fun _ _ first rest => first :: rest) tail =
            List.map (copyOutputWithHoles origin holes) tail := by
        have h := ih
        simp only [copyOutputWithHoles] at h
        exact Tree.list.inj h
      cases head <;> simp only [Tree.rec_1, List.map_cons, copyOutputWithHoles, tailEq]

theorem copyOutputWithHoles_commutes_instantiation (code : BindingCode)
    (origin : Nat) (holes : List (String × AbstractTree))
    (body : AbstractTree) :
    copyOutputWithHoles origin
        (holes.map (fun (entry : String × AbstractTree) =>
          (entry.1, instantiateTree code entry.2)))
        (instantiateTree code body) =
      instantiateTree code (copyAbstractOutputWithHoles origin holes body) := by
  refine AbstractTree.rec
    (motive_1 := fun body =>
      copyOutputWithHoles origin
          (holes.map (fun (entry : String × AbstractTree) =>
            (entry.1, instantiateTree code entry.2))) (instantiateTree code body) =
        instantiateTree code (copyAbstractOutputWithHoles origin holes body))
    (motive_2 := fun bodies =>
      (bodies.map (fun body => copyOutputWithHoles origin
          (holes.map (fun (entry : String × AbstractTree) =>
            (entry.1, instantiateTree code entry.2))) (instantiateTree code body))) =
        (bodies.map (fun body => instantiateTree code
          (copyAbstractOutputWithHoles origin holes body))))
    ?atom ?list (by rfl) ?cons body
  · intro atom
    change (match lookup atom.name (holes.map (fun (entry : String × AbstractTree) =>
          (entry.1, instantiateTree code entry.2))) with
        | some captured => captured
        | none => Tree.atom ⟨atom.name, some origin, code.realize atom.binding⟩) =
      instantiateTree code (match lookup atom.name holes with
        | some captured => captured
        | none => AbstractTree.atom ⟨atom.name, some origin, atom.binding⟩)
    rw [lookup_instantiatedAbstractHoles]
    cases lookup atom.name holes <;> rfl
  · intro children childProof
    rw [instantiateTree_list, copyOutputWithHoles_list]
    rw [copyAbstractOutputWithHoles_list, instantiateTree_list]
    rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
    simpa only [List.map_map, Function.comp_def] using congrArg Tree.list childProof
  · intro head tail headProof tailProof
    simp only [List.map_cons]
    rw [headProof, tailProof]

/-- Instantiate a source-level rename environment by realizing each target
binding while retaining its name and origin. This represents externally
visible or rigid references already available at the copy boundary; it does
not model binders introduced during this copy. -/
def instantiateAbstractRenames (code : BindingCode)
    (renames : List (String × AbstractAtom)) : Renames :=
  renames.map fun (name, atom) => (name, instantiateAtom code atom)

theorem lookup_instantiatedAbstractRenames (code : BindingCode)
    (renames : List (String × AbstractAtom)) (name : String) :
    lookup name (renames.map (fun (entry : String × AbstractAtom) =>
      (entry.1, instantiateAtom code entry.2))) =
      Option.map (instantiateAtom code) (lookup name renames) := by
  induction renames with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨key, atom⟩
      simp only [List.map_cons, lookup]
      by_cases equal : name = key
      · simp [equal]
      · simp [equal]
        exact ih

/-- Exact concrete output for ordinary recursive copying with both rename
and hole environments. Rename lookup has the same priority as the production
copier; a renamed reference keeps the occurrence origin and receives the
environment target's token. -/
noncomputable def copyOutputWithEnvironments (origin : Nat)
    (holes : Holes) (renames : Renames) : Tree → Tree :=
  Tree.rec
    (motive_1 := fun _ => Tree)
    (motive_2 := fun _ => List Tree)
    (fun source =>
      match lookup source.name renames with
      | some renamed => Tree.atom ⟨renamed.name, source.origin, renamed.token⟩
      | none => match lookup source.name holes with
        | some captured => captured
        | none => Tree.atom { source with origin := some origin })
    (fun _ children => Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

@[simp] theorem copyOutputWithEnvironments_list (origin : Nat)
    (holes : Holes) (renames : Renames) (trees : List Tree) :
    copyOutputWithEnvironments origin holes renames (.list trees) =
      .list (trees.map (copyOutputWithEnvironments origin holes renames)) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      have tailEq :
          Tree.rec_1
              (motive_1 := fun _ => Tree)
              (motive_2 := fun _ => List Tree)
              (fun source =>
                match lookup source.name renames with
                | some renamed => Tree.atom ⟨renamed.name, source.origin, renamed.token⟩
                | none => match lookup source.name holes with
                  | some captured => captured
                  | none => Tree.atom { source with origin := some origin })
              (fun _ children => Tree.list children) []
              (fun _ _ first rest => first :: rest) tail =
            List.map (copyOutputWithEnvironments origin holes renames) tail := by
        have h := ih
        simp only [copyOutputWithEnvironments] at h
        exact Tree.list.inj h
      cases head <;>
        simp only [Tree.rec_1, List.map_cons, copyOutputWithEnvironments, tailEq]

/-- Abstract output corresponding to `copyOutputWithEnvironments`. The
abstract rename target supplies the binding role; the source occurrence
supplies its origin. -/
noncomputable def copyAbstractOutputWithEnvironments (origin : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) : AbstractTree → AbstractTree :=
  AbstractTree.rec
    (motive_1 := fun _ => AbstractTree)
    (motive_2 := fun _ => List AbstractTree)
    (fun source =>
      match lookup source.name renames with
      | some renamed => AbstractTree.atom { renamed with origin := source.origin }
      | none => match lookup source.name holes with
        | some captured => captured
        | none => AbstractTree.atom { source with origin := some origin })
    (fun _ children => AbstractTree.list children)
    []
    (fun _ _ head tail => head :: tail)

@[simp] theorem copyAbstractOutputWithEnvironments_list (origin : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (trees : List AbstractTree) :
    copyAbstractOutputWithEnvironments origin holes renames (.list trees) =
      .list (trees.map (copyAbstractOutputWithEnvironments origin holes renames)) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      have tailEq :
          AbstractTree.rec_1
              (motive_1 := fun _ => AbstractTree)
              (motive_2 := fun _ => List AbstractTree)
              (fun source =>
                match lookup source.name renames with
                | some renamed => AbstractTree.atom { renamed with origin := source.origin }
                | none => match lookup source.name holes with
                  | some captured => captured
                  | none => AbstractTree.atom { source with origin := some origin })
              (fun _ children => AbstractTree.list children) []
              (fun _ _ first rest => first :: rest) tail =
            List.map (copyAbstractOutputWithEnvironments origin holes renames) tail := by
        have h := ih
        simp only [copyAbstractOutputWithEnvironments] at h
        exact AbstractTree.list.inj h
      cases head <;>
        simp only [AbstractTree.rec_1, List.map_cons,
          copyAbstractOutputWithEnvironments, tailEq]

theorem copyAbstractOutputWithEnvironments_empty_renames (origin : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree) :
    copyAbstractOutputWithEnvironments origin holes [] body =
      copyAbstractOutputWithHoles origin holes body := by
  refine AbstractTree.rec
    (motive_1 := fun body =>
      copyAbstractOutputWithEnvironments origin holes [] body =
        copyAbstractOutputWithHoles origin holes body)
    (motive_2 := fun bodies =>
      bodies.map (copyAbstractOutputWithEnvironments origin holes []) =
        bodies.map (copyAbstractOutputWithHoles origin holes))
    ?atom ?list (by rfl) ?cons body
  · intro source
    simp [copyAbstractOutputWithEnvironments, copyAbstractOutputWithHoles, lookup]
  · intro children childProof
    rw [copyAbstractOutputWithEnvironments_list, copyAbstractOutputWithHoles_list]
    exact congrArg AbstractTree.list childProof
  · intro head tail headProof tailProof
    simp only [List.map_cons]
    rw [headProof, tailProof]

theorem copyOutputWithEnvironments_commutes_instantiation (code : BindingCode)
    (origin : Nat) (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (body : AbstractTree) :
    copyOutputWithEnvironments origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) (instantiateTree code body) =
      instantiateTree code
        (copyAbstractOutputWithEnvironments origin holes renames body) := by
  refine AbstractTree.rec
    (motive_1 := fun body =>
      copyOutputWithEnvironments origin (instantiateAbstractHoles code holes)
          (instantiateAbstractRenames code renames) (instantiateTree code body) =
        instantiateTree code (copyAbstractOutputWithEnvironments origin holes renames body))
    (motive_2 := fun bodies =>
      bodies.map (fun body => copyOutputWithEnvironments origin
          (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
          (instantiateTree code body)) =
        bodies.map (fun body => instantiateTree code
          (copyAbstractOutputWithEnvironments origin holes renames body)))
    ?atom ?list (by rfl) ?cons body
  · intro source
    change (match lookup source.name (instantiateAbstractRenames code renames) with
      | some renamed => Tree.atom ⟨renamed.name, source.origin, renamed.token⟩
      | none => match lookup source.name (instantiateAbstractHoles code holes) with
        | some captured => captured
        | none => Tree.atom ⟨source.name, some origin, code.realize source.binding⟩) =
      instantiateTree code (match lookup source.name renames with
        | some renamed => AbstractTree.atom { renamed with origin := source.origin }
        | none => match lookup source.name holes with
          | some captured => captured
          | none => AbstractTree.atom { source with origin := some origin })
    simp only [instantiateAbstractRenames, instantiateAbstractHoles]
    rw [lookup_instantiatedAbstractRenames, lookup_instantiatedAbstractHoles]
    cases lookup source.name renames <;> cases lookup source.name holes <;> rfl
  · intro children childProof
    rw [instantiateTree_list, copyOutputWithEnvironments_list,
      copyAbstractOutputWithEnvironments_list, instantiateTree_list,
      instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
    simpa only [List.map_map, Function.comp_def] using congrArg Tree.list childProof
  · intro head tail headProof tailProof
    simp only [List.map_cons]
    rw [headProof, tailProof]

theorem copyOutputWithEnvironmentsList_commutes_instantiation
    (code : BindingCode) (origin : Nat) (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (bodies : List AbstractTree) :
    (instantiateAbstractTreeList code bodies).map
        (copyOutputWithEnvironments origin (instantiateAbstractHoles code holes)
          (instantiateAbstractRenames code renames)) =
      bodies.map (fun body => instantiateTree code
        (copyAbstractOutputWithEnvironments origin holes renames body)) := by
  rw [instantiateAbstractTreeList_eq_map]
  induction bodies with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [copyOutputWithEnvironments_commutes_instantiation, ih]

mutual
  theorem copierCopyTree_renames_holes_neutral_output
      (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
      {source target : Tree}
      (relation : CopierCopyTree macros holes renames origin source target)
      (safe : NeutralCopyTreeSafe macros source) :
      target = copyOutputWithEnvironments origin holes renames source := by
    cases relation with
    | renamedAtom source renamed found => simp [copyOutputWithEnvironments, found]
    | holeAtom source captured renameMiss holeFound =>
        simp [copyOutputWithEnvironments, renameMiss, holeFound]
    | literalAtom source renameMiss holeMiss =>
        simp [copyOutputWithEnvironments, renameMiss, holeMiss]
    | ordinaryList sources copies dispatch children =>
        rcases safe with ⟨_dispatch, childrenSafe⟩
        have childrenEq := copierCopyTrees_renames_holes_neutral_output
          macros holes renames origin children childrenSafe
        rw [childrenEq, copyOutputWithEnvironments_list]
    | macroCall head arguments copies known notSubstituted children =>
        rcases safe with ⟨dispatch, _⟩
        simp [counterNeutralListHead, known] at dispatch

  theorem copierCopyTrees_renames_holes_neutral_output
      (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
      {sources copies : List Tree}
      (relation : CopierCopyTrees macros holes renames origin sources copies)
      (safe : NeutralCopyTreesSafe macros sources) :
      copies = sources.map (copyOutputWithEnvironments origin holes renames) := by
    cases relation with
    | nil => rfl
    | cons source target sources targets head tail =>
        rcases safe with ⟨headSafe, tailSafe⟩
        have headEq := copierCopyTree_renames_holes_neutral_output
          macros holes renames origin head headSafe
        have tailEq := copierCopyTrees_renames_holes_neutral_output
          macros holes renames origin tail tailSafe
        simp [headEq, tailEq]
end

/-- Production copier transport for an arbitrary explicit rename environment
and captured-hole table, provided every syntax list takes the ordinary
recursive dispatch branch. This extends the previous empty-rename theorem to
external/rigid references while keeping fresh-binder construction outside
the theorem. -/
theorem copyWithMacros_abstract_external_environments_instantiates
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) fresh (instantiateTree code body) =
      some (instantiateTree code
        (copyAbstractOutputWithEnvironments origin holes renames body), fresh) := by
  obtain ⟨copied, copiedEq, relation⟩ := copyWithMacros_tree_structure macros
    (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin (instantiateTree code body) safe fresh fuel fuelEnough
  have outputEq := copierCopyTree_renames_holes_neutral_output macros
    (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin relation safe
  rw [outputEq] at copiedEq
  rw [copyOutputWithEnvironments_commutes_instantiation] at copiedEq
  exact copiedEq

/-- Sibling-list transport with both captured holes and external rename
targets. Each tree uses the same boundary environments and binding
instantiation, and the production list copier's fuel schedule is preserved. -/
theorem copyManyWithMacros_abstract_external_environments_instantiates
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree))
    (renames : List (String × AbstractAtom)) (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    copyManyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) fresh
        (instantiateAbstractTreeList code bodies) =
      some (bodies.map (fun body =>
        instantiateTree code (copyAbstractOutputWithEnvironments origin holes renames body)),
        fresh) := by
  obtain ⟨copies, copiedEq, relation⟩ := copyManyWithMacros_tree_structure macros
    (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin (instantiateAbstractTreeList code bodies) safe fresh fuel fuelEnough
  have outputEq := copierCopyTrees_renames_holes_neutral_output macros
    (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin relation safe
  rw [outputEq] at copiedEq
  rw [copyOutputWithEnvironmentsList_commutes_instantiation] at copiedEq
  simp only [instantiateAbstractTreeList_eq_map] at copiedEq ⊢
  exact copiedEq

mutual
  theorem copierCopyTree_empty_environments_origin
      (macros : List String) (origin : Nat) {source target : Tree}
      (relation : CopierCopyTree macros [] [] origin source target)
      (safe : NeutralCopyTreeSafe macros source) :
      target = setTreeOrigin origin source := by
    cases relation with
    | renamedAtom source renamed found => simp [lookup] at found
    | holeAtom source captured renameMiss holeFound => simp [lookup] at holeFound
    | literalAtom source renameMiss holeMiss => simp [lookup, setTreeOrigin]
    | ordinaryList sources copies dispatch children =>
        rcases safe with ⟨_dispatch, childrenSafe⟩
        have childrenEq := copierCopyTrees_empty_environments_origin
          macros origin children childrenSafe
        rw [childrenEq, setTreeOrigin_list]
    | macroCall head arguments copies known notSubstituted children =>
        rcases safe with ⟨dispatch, _⟩
        simp [counterNeutralListHead, known] at dispatch

  theorem copierCopyTrees_empty_environments_origin
      (macros : List String) (origin : Nat) {sources copies : List Tree}
      (relation : CopierCopyTrees macros [] [] origin sources copies)
      (safe : NeutralCopyTreesSafe macros sources) :
      copies = sources.map (setTreeOrigin origin) := by
    cases relation with
    | nil => rfl
    | cons source target sources targets head tail =>
        rcases safe with ⟨headSafe, tailSafe⟩
        have headEq := copierCopyTree_empty_environments_origin
          macros origin head headSafe
        have tailEq := copierCopyTrees_empty_environments_origin
          macros origin tail tailSafe
        simp [headEq, tailEq]
end

mutual
  theorem copierCopyTree_empty_renames_holes_output
      (macros : List String) (holes : Holes) (origin : Nat)
      {source target : Tree}
      (relation : CopierCopyTree macros holes [] origin source target)
      (safe : NeutralCopyTreeSafe macros source) :
      target = copyOutputWithHoles origin holes source := by
    cases relation with
    | renamedAtom source renamed found => simp [lookup] at found
    | holeAtom source captured renameMiss holeFound =>
        simp [copyOutputWithHoles, renameMiss, holeFound]
    | literalAtom source renameMiss holeMiss =>
        simp [copyOutputWithHoles, renameMiss, holeMiss]
    | ordinaryList sources copies dispatch children =>
        rcases safe with ⟨_dispatch, childrenSafe⟩
        have childrenEq := copierCopyTrees_empty_renames_holes_output
          macros holes origin children childrenSafe
        rw [childrenEq, copyOutputWithHoles_list]
    | macroCall head arguments copies known notSubstituted children =>
        rcases safe with ⟨dispatch, _⟩
        simp [counterNeutralListHead, known] at dispatch

  theorem copierCopyTrees_empty_renames_holes_output
      (macros : List String) (holes : Holes) (origin : Nat)
      {sources copies : List Tree}
      (relation : CopierCopyTrees macros holes [] origin sources copies)
      (safe : NeutralCopyTreesSafe macros sources) :
      copies = sources.map (copyOutputWithHoles origin holes) := by
    cases relation with
    | nil => rfl
    | cons source target sources targets head tail =>
        rcases safe with ⟨headSafe, tailSafe⟩
        have headEq := copierCopyTree_empty_renames_holes_output
          macros holes origin head headSafe
        have tailEq := copierCopyTrees_empty_renames_holes_output
          macros holes origin tail tailSafe
        simp [headEq, tailEq]
end

mutual
  /-- Relate a successful copier run to the recursive hole-substitution
  function when every recursive dispatch is either an ordinary list or a
  registered macro call. Macro-call heads are protected from hole capture by
  `MacroAwareCopyTreeSafe`; their arguments remain recursively checked. -/
  theorem copierCopyTree_empty_renames_holes_macroAware_output
      (macros : List String) (holes : Holes) (origin : Nat)
      {source target : Tree}
      (relation : CopierCopyTree macros holes [] origin source target)
      (safe : MacroAwareCopyTreeSafe macros holes source) :
      target = copyOutputWithHoles origin holes source := by
    cases relation with
    | renamedAtom source renamed found => simp [lookup] at found
    | holeAtom source captured renameMiss holeFound =>
        simp [copyOutputWithHoles, renameMiss, holeFound]
    | literalAtom source renameMiss holeMiss =>
        simp [copyOutputWithHoles, renameMiss, holeMiss]
    | ordinaryList sources copies dispatch children =>
        cases safe with
        | ordinaryList _ _ childrenSafe =>
            have childrenEq := copierCopyTrees_empty_renames_holes_macroAware_output
              macros holes origin children childrenSafe
            rw [childrenEq, copyOutputWithHoles_list]
        | macroCall head arguments known _ _ =>
            have impossible : counterNeutralListHead macros (.atom head :: arguments) = true :=
              dispatch
            simp [counterNeutralListHead, known] at impossible
    | macroCall head arguments copies known notSubstituted children =>
        cases safe with
        | macroCall _ _ _ _ childrenSafe =>
            have childrenEq :=
              copierCopyTrees_empty_renames_holes_macroAware_output
                macros holes origin children childrenSafe
            have headHole : lookup head.name holes = none := by
              cases found : lookup head.name holes <;>
                simp_all
            rw [copyOutputWithHoles_list]
            simp [copyOutputWithHoles, headHole, childrenEq]
        | ordinaryList _ dispatch _ =>
            have impossible : counterNeutralListHead macros (.atom head :: arguments) = true :=
              dispatch
            simp [counterNeutralListHead, known] at impossible

  theorem copierCopyTrees_empty_renames_holes_macroAware_output
      (macros : List String) (holes : Holes) (origin : Nat)
      {sources copies : List Tree}
      (relation : CopierCopyTrees macros holes [] origin sources copies)
      (safe : MacroAwareCopyTreesSafe macros holes sources) :
      copies = sources.map (copyOutputWithHoles origin holes) := by
    cases relation with
    | nil => rfl
    | cons source target sources targets head tail =>
        cases safe with
        | cons _ _ headSafe tailSafe =>
            have headEq := copierCopyTree_empty_renames_holes_macroAware_output
              macros holes origin head headSafe
            have tailEq := copierCopyTrees_empty_renames_holes_macroAware_output
              macros holes origin tail tailSafe
            simp [headEq, tailEq]
end

/-- Registered macro names are protected by macro-call dispatch itself. To
use the ordinary atom output function for all other occurrences, require that
the external rename environment does not rename any registered macro name. -/
def MacroNamesNotRenamed (macros : List String) (renames : Renames) : Prop :=
  ∀ name, macros.contains name = true → lookup name renames = none

mutual
  theorem copierCopyTree_macroAware_environments_output
      (macros : List String) (holes : Holes) (renames : Renames)
      (origin : Nat) {source target : Tree}
      (relation : CopierCopyTree macros holes renames origin source target)
      (safe : MacroAwareCopyTreeSafe macros holes source)
      (macroNamesNotRenamed : MacroNamesNotRenamed macros renames) :
      target = copyOutputWithEnvironments origin holes renames source := by
    cases relation with
    | renamedAtom source renamed found => simp [copyOutputWithEnvironments, found]
    | holeAtom source captured renameMiss holeFound =>
        simp [copyOutputWithEnvironments, renameMiss, holeFound]
    | literalAtom source renameMiss holeMiss =>
        simp [copyOutputWithEnvironments, renameMiss, holeMiss]
    | ordinaryList sources copies dispatch children =>
        cases safe with
        | ordinaryList _ _ childrenSafe =>
            have childrenEq := copierCopyTrees_macroAware_environments_output
              macros holes renames origin children childrenSafe macroNamesNotRenamed
            rw [childrenEq, copyOutputWithEnvironments_list]
        | macroCall head arguments known _ _ =>
            have impossible : counterNeutralListHead macros (.atom head :: arguments) = true :=
              dispatch
            simp [counterNeutralListHead, known] at impossible
    | macroCall head arguments copies known notSubstituted children =>
        cases safe with
        | macroCall _ _ _ _ childrenSafe =>
            have childrenEq := copierCopyTrees_macroAware_environments_output
              macros holes renames origin children childrenSafe macroNamesNotRenamed
            have headRenameMiss := macroNamesNotRenamed head.name known
            have headHole : lookup head.name holes = none := by
              cases found : lookup head.name holes <;> simp_all
            rw [copyOutputWithEnvironments_list]
            simp [copyOutputWithEnvironments, headRenameMiss, headHole, childrenEq]
        | ordinaryList _ dispatch _ =>
            have impossible : counterNeutralListHead macros (.atom head :: arguments) = true :=
              dispatch
            simp [counterNeutralListHead, known] at impossible

  theorem copierCopyTrees_macroAware_environments_output
      (macros : List String) (holes : Holes) (renames : Renames)
      (origin : Nat) {sources copies : List Tree}
      (relation : CopierCopyTrees macros holes renames origin sources copies)
      (safe : MacroAwareCopyTreesSafe macros holes sources)
      (macroNamesNotRenamed : MacroNamesNotRenamed macros renames) :
      copies = sources.map (copyOutputWithEnvironments origin holes renames) := by
    cases relation with
    | nil => rfl
    | cons source target sources targets head tail =>
        cases safe with
        | cons _ _ headSafe tailSafe =>
            have headEq := copierCopyTree_macroAware_environments_output
              macros holes renames origin head headSafe macroNamesNotRenamed
            have tailEq := copierCopyTrees_macroAware_environments_output
              macros holes renames origin tail tailSafe macroNamesNotRenamed
            simp [headEq, tailEq]
end

theorem copyWithMacros_empty_environments_abstract_tree
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin [] [] fresh (instantiateTree code body) =
      some (setTreeOrigin origin (instantiateTree code body), fresh) := by
  obtain ⟨copied, copiedEq, relation⟩ :=
    copyWithMacros_tree_structure macros [] [] origin (instantiateTree code body)
      safe fresh fuel fuelEnough
  have outputEq := copierCopyTree_empty_environments_origin macros origin relation safe
  rw [outputEq] at copiedEq
  exact copiedEq

theorem copyManyWithMacros_empty_environments_abstract_trees
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    copyManyWithMacros macros fuel origin [] [] fresh
        (instantiateAbstractTreeList code bodies) =
      some (List.map (setTreeOrigin origin) (instantiateAbstractTreeList code bodies), fresh) := by
  obtain ⟨copies, copiedEq, relation⟩ :=
    copyManyWithMacros_tree_structure macros [] [] origin
      (instantiateAbstractTreeList code bodies) safe fresh fuel fuelEnough
  have outputEq := copierCopyTrees_empty_environments_origin macros origin relation safe
  rw [outputEq] at copiedEq
  exact copiedEq

/-- Abstract bodies with captured external holes still execute through the
production copier on arbitrary branching ordinary-dispatch trees. The
resulting `CopierCopyTree` proof retains the exact rename miss, hole lookup,
or literal fallback evidence for every atom. Hole payloads are instantiated
with the same `BindingCode` as the body; renames remain empty and this theorem
does not create binders. -/
theorem copyWithMacros_abstract_external_holes_tree_structure
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ∃ copied,
      copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) = some (copied, fresh) ∧
      CopierCopyTree macros (instantiateAbstractHoles code holes) [] origin
        (instantiateTree code body) copied := by
  exact copyWithMacros_tree_structure macros (instantiateAbstractHoles code holes) []
    origin (instantiateTree code body) safe fresh fuel fuelEnough

/-- The structural transport theorem determines the exact concrete output,
not only its relation to the copier. This makes the interaction between
captured slots and literal definition-site origins explicit for arbitrary
branching ordinary-dispatch bodies. -/
theorem copyWithMacros_abstract_external_holes_tree_output
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) =
      some (copyOutputWithHoles origin (instantiateAbstractHoles code holes)
        (instantiateTree code body), fresh) := by
  obtain ⟨copied, copiedEq, relation⟩ :=
    copyWithMacros_abstract_external_holes_tree_structure code macros origin fresh fuel
      holes body safe fuelEnough
  have outputEq := copierCopyTree_empty_renames_holes_output macros
    (instantiateAbstractHoles code holes) origin relation safe
  rw [outputEq] at copiedEq
  exact copiedEq

/-- End-to-end ordinary-dispatch copier commutation: the production copier
returns the instantiation of the abstract copy result for every supported
tree and captured-hole table. This is the executable boundary needed to
compose the symbolic copier lemma with an expansion-step transport proof. -/
theorem copyWithMacros_abstract_external_holes_instantiates
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : NeutralCopyTreeSafe macros (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles origin holes body), fresh) := by
  rw [copyWithMacros_abstract_external_holes_tree_output
    code macros origin fresh fuel holes body safe fuelEnough]
  simp only [instantiateAbstractHoles]
  exact congrArg (fun output => some (output, fresh))
    (copyOutputWithHoles_commutes_instantiation code origin holes body)

/-- A successful production copy with captured holes commutes with abstract
instantiation even when the template contains recursively nested registered
macro calls. The safety witness records each macro-head registration and
non-substitution condition; this theorem does not assume that macro calls are
expanded during this copy step. -/
theorem copyWithMacros_abstract_external_holes_macroaware_instantiates_of_success
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (safe : MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code body))
    (copied : Tree)
    (accepted : copyWithMacros macros fuel origin (instantiateAbstractHoles code holes) []
      fresh (instantiateTree code body) = some (copied, fresh)) :
    copied = instantiateTree code (copyAbstractOutputWithHoles origin holes body) := by
  obtain ⟨relation, finalEq⟩ := copyWithMacros_dispatch_success_structure
    macros (instantiateAbstractHoles code holes) [] origin (instantiateTree code body)
    safe fresh fuel copied fresh accepted
  have outputEq := copierCopyTree_empty_renames_holes_macroAware_output
    macros (instantiateAbstractHoles code holes) origin relation safe
  rw [outputEq]
  simpa only [instantiateAbstractHoles] using
    (copyOutputWithHoles_commutes_instantiation code origin holes body)

/-- Forward macro-aware instantiation theorem: the dispatch grammar itself and
the structural fuel bound suffice to prove production copying succeeds, so
transport no longer assumes a successful copy as an external premise. -/
theorem copyWithMacros_abstract_external_environments_macroaware_instantiates
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (renames : List (String × AbstractAtom))
    (body : AbstractTree)
    (safe : MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code body))
    (macroNamesNotRenamed :
      MacroNamesNotRenamed macros (instantiateAbstractRenames code renames))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    copyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
        (instantiateAbstractRenames code renames) fresh (instantiateTree code body) =
      some (instantiateTree code
        (copyAbstractOutputWithEnvironments origin holes renames body), fresh) := by
  obtain ⟨copied, copiedEq, relation⟩ := copyWithMacros_macroAware_tree_structure
    macros (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin (instantiateTree code body) safe fresh fuel fuelEnough
  have outputEq := copierCopyTree_macroAware_environments_output macros
    (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin relation safe macroNamesNotRenamed
  rw [outputEq] at copiedEq
  rw [copyOutputWithEnvironments_commutes_instantiation] at copiedEq
  exact copiedEq

/-- Successful copier runs also commute with arbitrary external rename
targets through nested macro-aware syntax, provided registered macro names
are absent from the rename domain. Macro-call heads are then protected by
dispatch while ordinary references follow the explicit rename table. -/
theorem copyWithMacros_abstract_macroaware_environments_instantiates_of_success
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (renames : List (String × AbstractAtom))
    (body : AbstractTree)
    (safe : MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code body))
    (macroNamesNotRenamed :
      MacroNamesNotRenamed macros (instantiateAbstractRenames code renames))
    (copied : Tree)
    (accepted : copyWithMacros macros fuel origin (instantiateAbstractHoles code holes)
      (instantiateAbstractRenames code renames) fresh (instantiateTree code body) =
        some (copied, fresh)) :
    copied = instantiateTree code
      (copyAbstractOutputWithEnvironments origin holes renames body) := by
  obtain ⟨relation, _finalEq⟩ := copyWithMacros_dispatch_success_structure
    macros (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin (instantiateTree code body) safe fresh fuel copied fresh accepted
  have outputEq := copierCopyTree_macroAware_environments_output macros
    (instantiateAbstractHoles code holes) (instantiateAbstractRenames code renames)
    origin relation safe macroNamesNotRenamed
  rw [outputEq]
  simpa only [instantiateAbstractHoles, instantiateAbstractRenames] using
    (copyOutputWithEnvironments_commutes_instantiation code origin holes renames body)

/-- An accepted production `checkStep` whose matched template is
macro-aware-safe has the exact output prescribed by the abstract
captured-hole copier. This composes checker soundness, recursive copier
structure, and cross-instantiation of the copied template in one T1 step. -/
theorem checkStep_success_macroaware_abstract_output
    (code : BindingCode) (rules : List (Nat × Tree))
    (origin fuel fresh final : Nat) (rule input output : Tree)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (matched : matchRule rule input =
      some (instantiateAbstractHoles code holes, instantiateTree code body))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (safe : MacroAwareCopyTreeSafe (macroNames rules)
      (instantiateAbstractHoles code holes) (instantiateTree code body)) :
    (origin, rule) ∈ rules ∧
      output = instantiateTree code (copyAbstractOutputWithHoles origin holes body) ∧
      final = fresh := by
  obtain ⟨member, relation, counter⟩ := checkStep_success_dispatch_structure
    rules origin fuel fresh final rule input output
    (instantiateAbstractHoles code holes) (instantiateTree code body)
    matched accepted safe
  have outputEq := copierCopyTree_empty_renames_holes_macroAware_output
    (macroNames rules) (instantiateAbstractHoles code holes) origin relation safe
  refine ⟨member, ?_, counter⟩
  rw [outputEq]
  simpa only [instantiateAbstractHoles] using
    (copyOutputWithHoles_commutes_instantiation code origin holes body)

/-- The macro-aware checker bridge is also a concrete semantic expansion in
the existing `CExpansion.Expands` relation. Thus the abstract output equation
is attached to the authoritative finite-step semantics, not just to Boolean
checker acceptance. -/
theorem expands_checkStep_success_macroaware_abstract_output
    (code : BindingCode) (rules : List (Nat × Tree))
    (origin fuel fresh final : Nat) (rule input output : Tree)
    (holes : List (String × AbstractTree)) (body : AbstractTree)
    (matched : matchRule rule input =
      some (instantiateAbstractHoles code holes, instantiateTree code body))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (safe : MacroAwareCopyTreeSafe (macroNames rules)
      (instantiateAbstractHoles code holes) (instantiateTree code body)) :
    Expands rules input (instantiateTree code (copyAbstractOutputWithHoles origin holes body)) := by
  obtain ⟨actualHoles, template, member, actualMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  obtain ⟨selected, outputEq, _counterEq⟩ :=
    checkStep_success_macroaware_abstract_output code rules origin fuel fresh final
      rule input output holes body matched accepted safe
  have copiedExpected : copyWithMacros (macroNames rules) fuel origin actualHoles [] fresh
      template =
        some (instantiateTree code (copyAbstractOutputWithHoles origin holes body), final) := by
    simpa only [outputEq] using copied
  exact Expands.macroStep origin fuel fresh final rule input template
    (instantiateTree code (copyAbstractOutputWithHoles origin holes body)) actualHoles
    member actualMatch copiedExpected

theorem copyOutputWithHolesList_commutes_instantiation (code : BindingCode)
    (origin : Nat) (holes : List (String × AbstractTree))
    (bodies : List AbstractTree) :
    List.map (copyOutputWithHoles origin
        (holes.map (fun (entry : String × AbstractTree) =>
          (entry.1, instantiateTree code entry.2))))
        (instantiateAbstractTreeList code bodies) =
      bodies.map (fun body =>
        instantiateTree code (copyAbstractOutputWithHoles origin holes body)) := by
  rw [instantiateAbstractTreeList_eq_map]
  induction bodies with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons]
      rw [copyOutputWithHoles_commutes_instantiation, ih]

/-- The sibling-list form for abstract bodies with external holes. Each
captured reference remains visible as a `CopierCopyTree.holeAtom` lookup in
the structural result, while the list traversal uses the production
successor-fuel schedule. -/
theorem copyManyWithMacros_abstract_external_holes_tree_structure
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    ∃ copies,
      copyManyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateAbstractTreeList code bodies) = some (copies, fresh) ∧
      CopierCopyTrees macros (instantiateAbstractHoles code holes) [] origin
        (instantiateAbstractTreeList code bodies) copies := by
  exact copyManyWithMacros_tree_structure macros
    (instantiateAbstractHoles code holes) [] origin
    (instantiateAbstractTreeList code bodies) safe fresh fuel fuelEnough

/-- Sibling-list form of the instantiated abstract-copy result. This composes
the per-tree commutation theorem with the production `copyManyWithMacros`
schedule while retaining the same fresh counter. -/
theorem copyManyWithMacros_abstract_external_holes_instantiates
    (code : BindingCode) (macros : List String) (origin fresh fuel : Nat)
    (holes : List (String × AbstractTree)) (bodies : List AbstractTree)
    (safe : NeutralCopyTreesSafe macros (instantiateAbstractTreeList code bodies))
    (fuelEnough : referenceListFuel (instantiateAbstractTreeList code bodies) ≤ fuel) :
    copyManyWithMacros macros fuel origin (instantiateAbstractHoles code holes) [] fresh
        (instantiateAbstractTreeList code bodies) =
      some (bodies.map (fun body =>
        instantiateTree code (copyAbstractOutputWithHoles origin holes body)), fresh) := by
  obtain ⟨copies, copiedEq, relation⟩ := copyManyWithMacros_tree_structure macros
    (instantiateAbstractHoles code holes) [] origin
    (instantiateAbstractTreeList code bodies) safe fresh fuel fuelEnough
  have outputEq := copierCopyTrees_empty_renames_holes_output macros
    (instantiateAbstractHoles code holes) origin relation safe
  rw [outputEq] at copiedEq
  simp only [instantiateAbstractHoles] at copiedEq
  rw [copyOutputWithHolesList_commutes_instantiation] at copiedEq
  simp only [instantiateAbstractTreeList_eq_map] at copiedEq ⊢
  exact copiedEq

def abstractLiteralMacroHead : AbstractAtom := ⟨"m", none, .rigid 700⟩

def abstractLiteralMacroRule (body : AbstractTree) : AbstractTree :=
  .list [.list [.atom abstractLiteralMacroHead], .atom abstractLiteralMacroHead,
    .atom abstractLiteralMacroHead, body]

def abstractLiteralMacroInput : AbstractTree :=
  .list [.atom { abstractLiteralMacroHead with origin := some 0 }]

def abstractHoleMacroParameter : AbstractAtom := ⟨"x", none, .rigid 701⟩

def abstractHoleMacroRule (body : AbstractTree) : AbstractTree :=
  .list [.list [.atom abstractLiteralMacroHead, .atom abstractHoleMacroParameter],
    .atom abstractLiteralMacroHead, .atom abstractLiteralMacroHead, body]

def abstractHoleMacroInput (argument : AbstractTree) : AbstractTree :=
  .list [.atom { abstractLiteralMacroHead with origin := some 0 }, argument]

def abstractParameterizedMacroRule (parameters : List AbstractTree)
    (body : AbstractTree) : AbstractTree :=
  .list [.list (.atom abstractLiteralMacroHead :: parameters),
    .atom abstractLiteralMacroHead, .atom abstractLiteralMacroHead, body]

def abstractParameterizedMacroInput (arguments : List AbstractTree) : AbstractTree :=
  .list (.atom { abstractLiteralMacroHead with origin := some 0 } :: arguments)

/-- A complete production `checkStep` transport case for an arbitrary
branching literal macro body. The rule matcher selects the abstract body under
every identity realization, and the actual copier returns the instantiation
of the symbolic origin-updated body. `NeutralCopyTreeSafe` makes the C
dispatcher take ordinary recursive copying at every list node; holes and
generated binder renames are absent in this slice. -/
theorem checkStep_literal_tree_instantiation (code : BindingCode)
    (body : AbstractTree) (fuel : Nat)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree code (abstractLiteralMacroRule body))] 0 fuel 9 9
      (instantiateTree code (abstractLiteralMacroRule body))
      (instantiateTree code abstractLiteralMacroInput)
      (instantiateTree code (copyAbstractOutputWithHoles 0 [] body)) = true := by
  let rules : List (Nat × Tree) :=
    [(0, instantiateTree code (abstractLiteralMacroRule body))]
  have matched : matchRule
      (instantiateTree code (abstractLiteralMacroRule body))
      (instantiateTree code abstractLiteralMacroInput) =
      some ([], instantiateTree code body) := by
    simp [matchRule, abstractLiteralMacroRule, abstractLiteralMacroInput,
      abstractLiteralMacroHead, instantiateTree, instantiateAtom, holeEntries]
  have copied : copyWithMacros (macroNames rules) fuel 0 [] [] 9
      (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles 0 [] body), 9) := by
    have macroNamesEq : macroNames rules = ["m"] := by
      change [(instantiateAtom code abstractLiteralMacroHead).name] = ["m"]
      simp [abstractLiteralMacroHead, instantiateAtom]
    rw [macroNamesEq]
    exact copyWithMacros_abstract_external_holes_instantiates code ["m"] 0 9 fuel
      [] body safe fuelEnough
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [rules, copied]

/-- A checker-level macro-step transport theorem with a real captured
argument. The production matcher constructs the concrete hole table from the
abstract parameter and call argument; the copy correspondence then proves the
actual `checkStep` result is the instantiation of one abstract hole-copy
function for arbitrary branching bodies. -/
theorem checkStep_hole_tree_instantiation (code : BindingCode)
    (body argument : AbstractTree) (fuel : Nat)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree code (abstractHoleMacroRule body))] 0 fuel 9 9
      (instantiateTree code (abstractHoleMacroRule body))
      (instantiateTree code (abstractHoleMacroInput argument))
      (instantiateTree code
        (copyAbstractOutputWithHoles 0 [("x", argument)] body)) = true := by
  let rules : List (Nat × Tree) :=
    [(0, instantiateTree code (abstractHoleMacroRule body))]
  let holes : List (String × AbstractTree) := [("x", argument)]
  have matched : matchRule
      (instantiateTree code (abstractHoleMacroRule body))
      (instantiateTree code (abstractHoleMacroInput argument)) =
      some (instantiateAbstractHoles code holes, instantiateTree code body) := by
    rw [matchRule_instantiation]
    simp [abstractMatchRule, abstractHoleEntries, holes, abstractHoleMacroRule,
      abstractHoleMacroInput, abstractHoleMacroParameter, abstractLiteralMacroHead,
      instantiateTree, instantiateAtom, instantiateAbstractHoles, holeEntries]
  have copied : copyWithMacros (macroNames rules) fuel 0
      (instantiateAbstractHoles code holes) [] 9 (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles 0 holes body), 9) := by
    have macroNamesEq : macroNames rules = ["m"] := by
      change [(instantiateAtom code abstractLiteralMacroHead).name] = ["m"]
      simp [abstractLiteralMacroHead, instantiateAtom]
    rw [macroNamesEq]
    exact copyWithMacros_abstract_external_holes_instantiates code ["m"] 0 9 fuel
      holes body safe fuelEnough
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [rules, copied]

/-- Arbitrary fixed-arity substitution case. A successful abstract
parameter/argument walk determines the actual production matcher's concrete
hole table. The body copier then commutes with any `BindingCode` realization,
so the real checker accepts the instantiated symbolic result. This theorem
does not restrict the number of parameters or the shape of the captured
argument trees. -/
theorem checkStep_parameters_tree_instantiation (code : BindingCode)
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ExpansionCertificate.checkStep
      [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
      0 fuel 9 9
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) = true := by
  let rules : List (Nat × Tree) :=
    [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
  have abstractMatched : abstractMatchRule
      (abstractParameterizedMacroRule parameters body)
      (abstractParameterizedMacroInput arguments) = some (holes, body) := by
    simp [abstractMatchRule, abstractParameterizedMacroRule,
      abstractParameterizedMacroInput, abstractLiteralMacroHead, matchedAbstract]
  have matched : matchRule
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments)) =
      some (instantiateAbstractHoles code holes, instantiateTree code body) := by
    rw [matchRule_instantiation]
    simp [abstractMatched]
  have copied : copyWithMacros (macroNames rules) fuel 0
      (instantiateAbstractHoles code holes) [] 9 (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles 0 holes body), 9) := by
    have macroNamesEq : macroNames rules = ["m"] := by
      change [(instantiateAtom code abstractLiteralMacroHead).name] = ["m"]
      simp [abstractLiteralMacroHead, instantiateAtom]
    rw [macroNamesEq]
    exact copyWithMacros_abstract_external_holes_instantiates code ["m"] 0 9 fuel
      holes body safe fuelEnough
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [rules, copied]

/-- The checker-level transport result is an actual semantic expansion step,
not only acceptance of a boolean predicate. The constructor premises are
recovered from the production `checkStep` soundness theorem, so rule
membership, concrete matcher holes, and the exact `copyWithMacros` result are
all explicit in the resulting `Expands` witness. -/
theorem expands_parameters_tree_instantiation (code : BindingCode)
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    Expands
      [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) := by
  have accepted := checkStep_parameters_tree_instantiation code parameters arguments
    holes body fuel matchedAbstract safe fuelEnough
  obtain ⟨actualHoles, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  exact Expands.macroStep 0 fuel 9 9
    (instantiateTree code (abstractParameterizedMacroRule parameters body))
    (instantiateTree code (abstractParameterizedMacroInput arguments)) template
    (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) actualHoles
    member matched copied

/-- Reuse a transported parameterized step inside an arbitrary concrete rule
environment. The selected rule only needs to occur at origin zero; every
other rule contributes its name to the production dispatch guard, which is
captured by `safe`. This separates rule-selection compatibility from the
single-rule toy environment used by the finite-chain example. -/
theorem checkStep_parameters_tree_instantiation_in_environment
    (code : BindingCode) (rules : List (Nat × Tree))
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (selected : (0, instantiateTree code
      (abstractParameterizedMacroRule parameters body)) ∈ rules)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe (macroNames rules) (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ExpansionCertificate.checkStep rules 0 fuel 9 9
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) = true := by
  have abstractMatched : abstractMatchRule
      (abstractParameterizedMacroRule parameters body)
      (abstractParameterizedMacroInput arguments) = some (holes, body) := by
    simp [abstractMatchRule, abstractParameterizedMacroRule,
      abstractParameterizedMacroInput, abstractLiteralMacroHead, matchedAbstract]
  have matched : matchRule
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments)) =
      some (instantiateAbstractHoles code holes, instantiateTree code body) := by
    rw [matchRule_instantiation]
    simp [abstractMatched]
  have copied : copyWithMacros (macroNames rules) fuel 0
      (instantiateAbstractHoles code holes) [] 9 (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles 0 holes body), 9) :=
    copyWithMacros_abstract_external_holes_instantiates code (macroNames rules)
      0 9 fuel holes body safe fuelEnough
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [selected, copied]

/-- The environment-general checker theorem yields a production semantic step
in the same rule list, including environments with unrelated competing rules. -/
theorem expands_parameters_tree_instantiation_in_environment
    (code : BindingCode) (rules : List (Nat × Tree))
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (selected : (0, instantiateTree code
      (abstractParameterizedMacroRule parameters body)) ∈ rules)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe (macroNames rules) (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    Expands rules
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) := by
  have accepted := checkStep_parameters_tree_instantiation_in_environment code
    rules parameters arguments holes body fuel selected matchedAbstract safe fuelEnough
  obtain ⟨actualHoles, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  exact Expands.macroStep 0 fuel 9 9
    (instantiateTree code (abstractParameterizedMacroRule parameters body))
    (instantiateTree code (abstractParameterizedMacroInput arguments)) template
    (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) actualHoles
    member matched copied

/-- Environment-general parameterized expansion steps whose templates may
contain recursively nested registered macro calls. `MacroAwareCopyTreeSafe`
selects exactly the ordinary-list and protected macro-call dispatch cases;
the forward copier theorem supplies successful copying from the fuel bound. -/
theorem checkStep_parameters_macroAware_instantiation_in_environment
    (code : BindingCode) (rules : List (Nat × Tree))
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (selected : (0, instantiateTree code
      (abstractParameterizedMacroRule parameters body)) ∈ rules)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : MacroAwareCopyTreeSafe (macroNames rules)
      (instantiateAbstractHoles code holes) (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ExpansionCertificate.checkStep rules 0 fuel 9 9
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) = true := by
  have abstractMatched : abstractMatchRule
      (abstractParameterizedMacroRule parameters body)
      (abstractParameterizedMacroInput arguments) = some (holes, body) := by
    simp [abstractMatchRule, abstractParameterizedMacroRule,
      abstractParameterizedMacroInput, abstractLiteralMacroHead, matchedAbstract]
  have matched : matchRule
      (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments)) =
      some (instantiateAbstractHoles code holes, instantiateTree code body) := by
    rw [matchRule_instantiation]
    simp [abstractMatched]
  have noMacroRename :
      MacroNamesNotRenamed (macroNames rules) (instantiateAbstractRenames code []) := by
    intro name _
    simp [instantiateAbstractRenames, lookup]
  have copied := copyWithMacros_abstract_external_environments_macroaware_instantiates
    code (macroNames rules) 0 9 fuel holes [] body safe noMacroRename fuelEnough
  have copiedHoles := copied
  simp only [instantiateAbstractRenames, List.map_nil] at copiedHoles
  rw [copyAbstractOutputWithEnvironments_empty_renames] at copiedHoles
  unfold ExpansionCertificate.checkStep
  rw [matched]
  simp [selected, copiedHoles]

/-- The nested-macro checker theorem constructs the corresponding concrete
semantic expansion step in `CExpansion.Expands`. -/
theorem expands_parameters_macroAware_instantiation_in_environment
    (code : BindingCode) (rules : List (Nat × Tree))
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (selected : (0, instantiateTree code
      (abstractParameterizedMacroRule parameters body)) ∈ rules)
    (matchedAbstract : abstractHoleEntries parameters arguments = some holes)
    (safe : MacroAwareCopyTreeSafe (macroNames rules)
      (instantiateAbstractHoles code holes) (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    Expands rules
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) := by
  have accepted := checkStep_parameters_macroAware_instantiation_in_environment code
    rules parameters arguments holes body fuel selected matchedAbstract safe fuelEnough
  obtain ⟨actualHoles, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  exact Expands.macroStep 0 fuel 9 9
    (instantiateTree code (abstractParameterizedMacroRule parameters body))
    (instantiateTree code (abstractParameterizedMacroInput arguments)) template
    (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) actualHoles
    member matched copied

/-- A finite chain of parameterized invocations in one arbitrary production
rule environment. Each edge records rule membership, the successful abstract
hole match, full-environment dispatch safety, and sufficient copier fuel;
adjacent edges join by equality of their abstract endpoint and next input. -/
inductive ParameterizedExpansionChainInEnvironment (code : BindingCode)
    (rules : List (Nat × Tree)) (parameters : List AbstractTree)
    (body : AbstractTree) : AbstractTree → AbstractTree → Prop where
  | one (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (fuel : Nat)
      (selected : (0, instantiateTree code
        (abstractParameterizedMacroRule parameters body)) ∈ rules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (safe : NeutralCopyTreeSafe (macroNames rules) (instantiateTree code body))
      (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
      ParameterizedExpansionChainInEnvironment code rules parameters body
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body)
  | append {source middle : AbstractTree}
      (prior : ParameterizedExpansionChainInEnvironment code rules parameters body
        source middle)
      (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (fuel : Nat)
      (selected : (0, instantiateTree code
        (abstractParameterizedMacroRule parameters body)) ∈ rules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (safe : NeutralCopyTreeSafe (macroNames rules) (instantiateTree code body))
      (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel)
      (joins : middle = abstractParameterizedMacroInput arguments) :
      ParameterizedExpansionChainInEnvironment code rules parameters body source
        (copyAbstractOutputWithHoles 0 holes body)

/-- Every edge in a finite chain over an arbitrary fixed rule environment is
the production semantic step for that same environment. -/
theorem expands_parameters_finite_chain_in_environment (code : BindingCode)
    (rules : List (Nat × Tree)) (parameters : List AbstractTree)
    (body source target : AbstractTree)
    (chain : ParameterizedExpansionChainInEnvironment code rules parameters body
      source target) :
    Expands rules (instantiateTree code source) (instantiateTree code target) := by
  induction chain with
  | one arguments holes fuel selected matched safe fuelEnough =>
      exact expands_parameters_tree_instantiation_in_environment code rules
        parameters arguments holes body fuel selected matched safe fuelEnough
  | @append source middle prior arguments holes fuel selected matched safe fuelEnough
      joins ih =>
      have lastStep := expands_parameters_tree_instantiation_in_environment code rules
        parameters arguments holes body fuel selected matched safe fuelEnough
      have alignedLast : Expands rules (instantiateTree code middle)
          (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [joins]
        exact lastStep
      exact Expands.trans ih alignedLast

/-- Finite parameterized derivations whose templates may contain recursively
nested registered macro calls. This mirrors the neutral-list chain while
using the stronger macro-aware one-step transport theorem at every edge. -/
def abstractCounterNeutralListHead (macros : List String) :
    List AbstractTree → Bool
  | .atom head :: _ =>
      !(macros.contains head.name) && head.name != "match" &&
        head.name != "let" && head.name != "lambda"
  | _ => true

theorem counterNeutralListHead_abstract_instantiation (code : BindingCode)
    (macros : List String) (items : List AbstractTree) :
    counterNeutralListHead macros (instantiateAbstractTreeList code items) =
      abstractCounterNeutralListHead macros items := by
  rw [instantiateAbstractTreeList_eq_map]
  cases items with
  | nil => rfl
  | cons head tail =>
      cases head <;>
        simp [counterNeutralListHead, abstractCounterNeutralListHead,
          instantiateTree, instantiateAtom]

mutual
  inductive AbstractMacroAwareCopyTreeSafe (macros : List String)
      (holes : List (String × AbstractTree)) : AbstractTree → Type where
    | atom (atom : AbstractAtom) :
        AbstractMacroAwareCopyTreeSafe macros holes (.atom atom)
    | ordinaryList (items : List AbstractTree)
        (dispatch : abstractCounterNeutralListHead macros items = true)
        (children : AbstractMacroAwareCopyTreesSafe macros holes items) :
        AbstractMacroAwareCopyTreeSafe macros holes (.list items)
    | macroCall (head : AbstractAtom) (arguments : List AbstractTree)
        (known : macros.contains head.name = true)
        (notSubstituted : (lookup head.name holes).isNone = true)
        (children : AbstractMacroAwareCopyTreesSafe macros holes arguments) :
        AbstractMacroAwareCopyTreeSafe macros holes
          (.list (.atom head :: arguments))

  inductive AbstractMacroAwareCopyTreesSafe (macros : List String)
      (holes : List (String × AbstractTree)) : List AbstractTree → Type where
    | nil : AbstractMacroAwareCopyTreesSafe macros holes []
    | cons (head : AbstractTree) (tail : List AbstractTree)
        (headSafe : AbstractMacroAwareCopyTreeSafe macros holes head)
        (tailSafe : AbstractMacroAwareCopyTreesSafe macros holes tail) :
        AbstractMacroAwareCopyTreesSafe macros holes (head :: tail)
end

noncomputable def AbstractMacroAwareCopyTreeSafe.instantiate
    (code : BindingCode) (macros : List String)
    (holes : List (String × AbstractTree)) (tree : AbstractTree)
    (safe : AbstractMacroAwareCopyTreeSafe macros holes tree) :
    MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
      (instantiateTree code tree) := by
  exact AbstractMacroAwareCopyTreeSafe.rec
    (motive_1 := fun tree _ =>
      MacroAwareCopyTreeSafe macros (instantiateAbstractHoles code holes)
        (instantiateTree code tree))
    (motive_2 := fun trees _ =>
      MacroAwareCopyTreesSafe macros (instantiateAbstractHoles code holes)
        (instantiateAbstractTreeList code trees))
    (fun atom => MacroAwareCopyTreeSafe.atom (instantiateAtom code atom))
    (fun items dispatch children childrenSafe => by
      have dispatchConcrete : counterNeutralListHead macros
          (instantiateAbstractTreeList code items) = true := by
        rw [counterNeutralListHead_abstract_instantiation]
        exact dispatch
      exact MacroAwareCopyTreeSafe.ordinaryList (instantiateAbstractTreeList code items)
        dispatchConcrete childrenSafe)
    (fun head arguments known notSubstituted children childrenSafe => by
      have notSubstitutedConcrete :
          (lookup (instantiateAtom code head).name
            (instantiateAbstractHoles code holes)).isNone = true := by
        cases lookupHead : lookup head.name holes with
        | none =>
            simp [instantiateAbstractHoles, instantiateAtom,
              lookup_instantiatedAbstractHoles, lookupHead]
        | some value => simp [lookupHead] at notSubstituted
      exact MacroAwareCopyTreeSafe.macroCall (instantiateAtom code head)
        (instantiateAbstractTreeList code arguments) known notSubstitutedConcrete
        childrenSafe)
    MacroAwareCopyTreesSafe.nil
    (fun head tail headSafe tailSafe headSafeIH tailSafeIH =>
      MacroAwareCopyTreesSafe.cons _ _ headSafeIH tailSafeIH)
    safe

inductive MacroAwareParameterizedExpansionChainInEnvironment (code : BindingCode)
    (rules : List (Nat × Tree)) (parameters : List AbstractTree)
    (body : AbstractTree) : AbstractTree → AbstractTree → Prop where
  | one (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (fuel : Nat)
      (selected : (0, instantiateTree code
        (abstractParameterizedMacroRule parameters body)) ∈ rules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (safe : AbstractMacroAwareCopyTreeSafe (macroNames rules) holes body)
      (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
      MacroAwareParameterizedExpansionChainInEnvironment code rules parameters body
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body)
  | append {source middle : AbstractTree}
      (prior : MacroAwareParameterizedExpansionChainInEnvironment code rules
        parameters body source middle)
      (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (fuel : Nat)
      (selected : (0, instantiateTree code
        (abstractParameterizedMacroRule parameters body)) ∈ rules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (safe : AbstractMacroAwareCopyTreeSafe (macroNames rules) holes body)
      (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel)
      (joins : middle = abstractParameterizedMacroInput arguments) :
      MacroAwareParameterizedExpansionChainInEnvironment code rules parameters body source
        (copyAbstractOutputWithHoles 0 holes body)

/-- Every edge of a macro-aware parameterized chain is a production semantic
step, and abstract endpoint joins compose with `Expands.trans`. -/
theorem expands_macroAware_parameters_finite_chain_in_environment
    (code : BindingCode) (rules : List (Nat × Tree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : MacroAwareParameterizedExpansionChainInEnvironment code rules
      parameters body source target) :
    Expands rules (instantiateTree code source) (instantiateTree code target) := by
  induction chain with
  | one arguments holes fuel selected matched safe fuelEnough =>
      exact expands_parameters_macroAware_instantiation_in_environment code rules
        parameters arguments holes body fuel selected matched
        (safe.instantiate code (macroNames rules) holes body) fuelEnough
  | @append source middle prior arguments holes fuel selected matched safe fuelEnough
      joins ih =>
      have lastStep := expands_parameters_macroAware_instantiation_in_environment code rules
        parameters arguments holes body fuel selected matched
        (safe.instantiate code (macroNames rules) holes body) fuelEnough
      have alignedLast : Expands rules (instantiateTree code middle)
          (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [joins]
        exact lastStep
      exact Expands.trans ih alignedLast

/-- A single reusable edge may select its own parameter list and body. This
relation removes the fixed-rule restriction of
`ParameterizedExpansionChainInEnvironment` while keeping the operational
conditions for each invocation explicit. -/
def ParameterizedExpansionEdge (code : BindingCode)
    (rules : List (Nat × Tree)) (source target : AbstractTree) : Prop :=
  ∃ (parameters arguments : List AbstractTree)
    (holes : List (String × AbstractTree)) (body : AbstractTree) (fuel : Nat),
      source = abstractParameterizedMacroInput arguments ∧
      target = copyAbstractOutputWithHoles 0 holes body ∧
      (0, instantiateTree code
        (abstractParameterizedMacroRule parameters body)) ∈ rules ∧
      abstractHoleEntries parameters arguments = some holes ∧
      NeutralCopyTreeSafe (macroNames rules) (instantiateTree code body) ∧
      referenceTreeFuel (instantiateTree code body) ≤ fuel

/-- Data carried by one parameterized invocation. Unlike the proof-only edge
relation above, this record can be traversed to emit a certificate table. -/
structure ParameterizedExpansionEdgeData (code : BindingCode)
    (rules : List (Nat × Tree)) (source target : AbstractTree) where
  parameters : List AbstractTree
  arguments : List AbstractTree
  holes : List (String × AbstractTree)
  body : AbstractTree
  fuel : Nat
  sourceEq : source = abstractParameterizedMacroInput arguments
  targetEq : target = copyAbstractOutputWithHoles 0 holes body
  selected : (0, instantiateTree code
    (abstractParameterizedMacroRule parameters body)) ∈ rules
  matched : abstractHoleEntries parameters arguments = some holes
  safe : NeutralCopyTreeSafe (macroNames rules) (instantiateTree code body)
  fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel

theorem parameterizedExpansionEdgeData_nonempty
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (edge : ParameterizedExpansionEdge code rules source target) :
    Nonempty (ParameterizedExpansionEdgeData code rules source target) := by
  rcases edge with ⟨parameters, arguments, holes, body, fuel,
    sourceEq, targetEq, selected, matched, safe, fuelEnough⟩
  exact ⟨⟨parameters, arguments, holes, body, fuel, sourceEq, targetEq,
    selected, matched, safe, fuelEnough⟩⟩

noncomputable def chooseParameterizedExpansionEdgeData
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (edge : ParameterizedExpansionEdge code rules source target) :
    ParameterizedExpansionEdgeData code rules source target :=
  Classical.choice (parameterizedExpansionEdgeData_nonempty code rules source target edge)

/-- Type-valued counterpart of the heterogeneous proof chain. It retains the
successful invocation data needed by a recursive certificate producer. -/
inductive ParameterizedExpansionTrace (code : BindingCode)
    (rules : List (Nat × Tree)) : AbstractTree → AbstractTree → Type where
  | one {source target : AbstractTree}
      (edge : ParameterizedExpansionEdgeData code rules source target) :
      ParameterizedExpansionTrace code rules source target
  | append {source middle target : AbstractTree}
      (prior : ParameterizedExpansionTrace code rules source middle)
      (edge : ParameterizedExpansionEdgeData code rules middle target) :
      ParameterizedExpansionTrace code rules source target

noncomputable def ParameterizedExpansionEdgeData.toSharedDAGEntry
    (edge : ParameterizedExpansionEdgeData code rules source target) :
    SharedDAGEntry :=
  .macroStep 0 edge.fuel 9 9
    (instantiateTree code (abstractParameterizedMacroRule edge.parameters edge.body))
    (instantiateTree code (abstractParameterizedMacroInput edge.arguments))
    (instantiateTree code (copyAbstractOutputWithHoles 0 edge.holes edge.body))

theorem ParameterizedExpansionEdgeData.checkStepAccepted
    (edge : ParameterizedExpansionEdgeData code rules source target) :
    ExpansionCertificate.checkStep rules 0 edge.fuel 9 9
      (instantiateTree code
        (abstractParameterizedMacroRule edge.parameters edge.body))
      (instantiateTree code (abstractParameterizedMacroInput edge.arguments))
      (instantiateTree code
        (copyAbstractOutputWithHoles 0 edge.holes edge.body)) = true :=
  checkStep_parameters_tree_instantiation_in_environment code rules
    edge.parameters edge.arguments edge.holes edge.body edge.fuel
    edge.selected edge.matched edge.safe edge.fuelEnough

noncomputable def ParameterizedExpansionEdgeData.toVerifiedSummary
    (edge : ParameterizedExpansionEdgeData code rules source target) :
    VerifiedSummary rules :=
  macroStepSummary rules 0 edge.fuel 9 9
    (instantiateTree code
      (abstractParameterizedMacroRule edge.parameters edge.body))
    (instantiateTree code (abstractParameterizedMacroInput edge.arguments))
    (instantiateTree code
      (copyAbstractOutputWithHoles 0 edge.holes edge.body))
    edge.checkStepAccepted

theorem ParameterizedExpansionEdgeData.verifyEntry
    (edge : ParameterizedExpansionEdgeData code rules source target)
    (verifiedPrefix : List (VerifiedSummary rules)) :
    verifySharedDAGEntry rules edge.toSharedDAGEntry verifiedPrefix =
      some edge.toVerifiedSummary := by
  simp [toSharedDAGEntry, verifySharedDAGEntry, toVerifiedSummary,
    ParameterizedExpansionEdgeData.checkStepAccepted]

def ParameterizedExpansionTrace.stepCount :
    ParameterizedExpansionTrace code rules source target → Nat
  | .one _ => 1
  | .append prior _ => prior.stepCount + 1

/-- Sequential DAG layout for a data-carrying trace. Every new invocation is
checked once; the final row composes the previous root summary with that
invocation. The checker proof follows separately. -/
noncomputable def ParameterizedExpansionTrace.toSharedDAGEntries :
    ParameterizedExpansionTrace code rules source target → List SharedDAGEntry
  | .one edge => [edge.toSharedDAGEntry]
  | .append prior edge =>
      let priorEntries := prior.toSharedDAGEntries
      priorEntries ++ [edge.toSharedDAGEntry,
        .trans (priorEntries.length - 1) priorEntries.length]

theorem ParameterizedExpansionTrace.toSharedDAGEntries_length
    (trace : ParameterizedExpansionTrace code rules source target) :
    trace.toSharedDAGEntries.length + 1 = 2 * trace.stepCount := by
  induction trace with
  | one edge => simp [toSharedDAGEntries, stepCount]
  | @append _ middle prior edge ih =>
      simp only [toSharedDAGEntries, List.length_append,
        List.length_cons, List.length_nil]
      simp only [stepCount]
      omega

/-- The sequential table emitted from any data-carrying parameterized trace
is accepted by the direct shared-DAG verifier, with its whole-chain endpoints
at the final root. -/
theorem ParameterizedExpansionTrace.sharedDAG_checked
    (trace : ParameterizedExpansionTrace code rules source target) :
    ∃ verifiedPrefix root,
      verifySharedDAGAux rules trace.toSharedDAGEntries [] none =
        some (verifiedPrefix, some root) ∧
      verifiedPrefix.length = trace.toSharedDAGEntries.length ∧
      root.source = instantiateTree code source ∧
      root.target = instantiateTree code target := by
  induction trace with
  | one edge =>
      let edgeSummary := edge.toVerifiedSummary
      refine ⟨[edgeSummary], edgeSummary, ?_, ?_, ?_, ?_⟩
      · simp [toSharedDAGEntries, verifySharedDAGAux, edgeSummary,
          edge.verifyEntry]
      · simp [edgeSummary, ParameterizedExpansionEdgeData.toVerifiedSummary,
          macroStepSummary,
          toSharedDAGEntries]
      · change instantiateTree code
          (abstractParameterizedMacroInput edge.arguments) = _
        exact congrArg (instantiateTree code) edge.sourceEq.symm
      · change instantiateTree code
          (copyAbstractOutputWithHoles 0 edge.holes edge.body) = _
        exact congrArg (instantiateTree code) edge.targetEq.symm
  | append prior edge ih =>
      obtain ⟨priorPrefix, priorRoot, priorAccepted, priorLength,
        priorSource, priorTarget⟩ := ih
      let edgeSummary := edge.toVerifiedSummary
      let priorEntries := prior.toSharedDAGEntries
      let stepEntry := edge.toSharedDAGEntry
      let compositionEntry : SharedDAGEntry :=
        .trans (priorEntries.length - 1) priorEntries.length
      have priorEntriesNonempty : priorEntries ≠ [] := by
        intro empty
        change prior.toSharedDAGEntries = [] at empty
        have rowCount := prior.toSharedDAGEntries_length
        rw [empty] at rowCount
        have positiveSteps : prior.stepCount > 0 := by
          cases prior <;> simp [stepCount]
        simp at rowCount
        omega
      have priorRootLast : priorRoot = priorPrefix.get? (priorPrefix.length - 1) :=
        verifySharedDAGAux_success_root_last rules priorEntries [] none
          priorPrefix (some priorRoot) priorAccepted priorEntriesNonempty
      have priorPrefixLength : priorPrefix.length = priorEntries.length := by
        simpa using verifySharedDAGAux_success_prefix_length rules priorEntries
          [] none priorPrefix (some priorRoot) priorAccepted
      have firstFound :
          priorPrefix.get? (priorEntries.length - 1) = some priorRoot := by
        have indexEq : priorEntries.length - 1 = priorPrefix.length - 1 := by
          omega
        rw [indexEq, ← priorRootLast]
      have firstFoundExtended :
          (priorPrefix ++ [edgeSummary]).get? (priorEntries.length - 1) =
            some priorRoot := by
        rw [List.get?_append (by
          have countPositive : prior.stepCount > 0 := by
            cases prior <;> simp [stepCount]
          have rowsPositive : priorEntries.length > 0 := by
            have count := prior.toSharedDAGEntries_length
            omega
          omega)]
        exact firstFound
      have secondFound :
          (priorPrefix ++ [edgeSummary]).get? priorEntries.length =
            some edgeSummary := by
        have indexEq : priorEntries.length = priorPrefix.length := by
          omega
        rw [indexEq, List.get?_append_right (by omega)]
        simp
      have join : priorRoot.target = edgeSummary.source := by
        exact priorTarget.trans (congrArg (instantiateTree code) edge.sourceEq)
      let compositionSummary := transSummary priorRoot edgeSummary join
      have stepAccepted :
          verifySharedDAGEntry rules stepEntry priorPrefix = some edgeSummary := by
        exact edge.verifyEntry priorPrefix
      have compositionAccepted :
          verifySharedDAGEntry rules compositionEntry
            (priorPrefix ++ [edgeSummary]) = some compositionSummary := by
        exact verifySharedDAGEntry_trans (priorPrefix ++ [edgeSummary])
          (priorEntries.length - 1) priorEntries.length priorRoot edgeSummary
          firstFoundExtended secondFound join
      refine ⟨priorPrefix ++ [edgeSummary, compositionSummary],
        compositionSummary, ?_, ?_, ?_, ?_⟩
      · change verifySharedDAGAux rules
          (priorEntries ++ [stepEntry, compositionEntry]) [] none = _
        exact verifySharedDAGAux_append_two rules priorEntries [] none
          priorPrefix priorRoot stepEntry compositionEntry edgeSummary
          compositionSummary priorAccepted stepAccepted compositionAccepted
      · simp [toSharedDAGEntries, priorEntries, priorLength]
      · change priorRoot.source = instantiateTree code source
        exact priorSource
      · change (transSummary priorRoot edgeSummary join).target = _
        change edgeSummary.target = _
        change instantiateTree code
          (copyAbstractOutputWithHoles 0 edge.holes edge.body) = _
        exact congrArg (instantiateTree code) edge.targetEq.symm

/-- Any edge satisfying the production matcher, dispatch, and fuel premises
is an `Expands` step, even when adjacent edges use different rules. -/
theorem expands_parameterized_edge (code : BindingCode)
    (rules : List (Nat × Tree)) (source target : AbstractTree)
    (edge : ParameterizedExpansionEdge code rules source target) :
    Expands rules (instantiateTree code source) (instantiateTree code target) := by
  rcases edge with ⟨parameters, arguments, holes, body, fuel,
    rfl, rfl, selected, matched, safe, fuelEnough⟩
  exact expands_parameters_tree_instantiation_in_environment code rules
    parameters arguments holes body fuel selected matched safe fuelEnough

/-- Finite expansion composition with a potentially different parameterized
rule at every edge. The join equality is retained as evidence, so the theorem
does not infer compatibility between unrelated abstract endpoints. -/
inductive HeterogeneousParameterizedExpansionChain (code : BindingCode)
    (rules : List (Nat × Tree)) : AbstractTree → AbstractTree → Prop where
  | one {source target : AbstractTree}
      (edge : ParameterizedExpansionEdge code rules source target) :
      HeterogeneousParameterizedExpansionChain code rules source target
  | append {source middle target : AbstractTree}
      (prior : HeterogeneousParameterizedExpansionChain code rules source middle)
      (edge : ParameterizedExpansionEdge code rules middle target) :
      HeterogeneousParameterizedExpansionChain code rules source target


theorem HeterogeneousParameterizedExpansionChain.toTrace
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain code rules source target) :
    Nonempty (ParameterizedExpansionTrace code rules source target) := by
  induction chain with
  | one edge =>
      exact ⟨.one (chooseParameterizedExpansionEdgeData code rules _ _ edge)⟩
  | append prior edge ih =>
      exact ⟨.append (Classical.choice ih)
        (chooseParameterizedExpansionEdgeData code rules _ _ edge)⟩

/-- Every finite heterogeneous parameterized chain can be materialized as a
shared-DAG certificate accepted by the direct checker, with its chain
endpoints preserved. -/
theorem HeterogeneousParameterizedExpansionChain.has_sharedDAG
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain code rules source target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true := by
  obtain ⟨trace⟩ := chain.toTrace code rules source target
  obtain ⟨verifiedPrefix, root, accepted, _prefixLength, sourceEq, targetEq⟩ :=
    trace.sharedDAG_checked
  let certificate : SharedDAGCertificate := ⟨trace.toSharedDAGEntries⟩
  refine ⟨certificate, ?_, ?_⟩
  · simp [certificate, checkedSharedDAGEndpoints, accepted, sourceEq, targetEq]
  · simp [certificate, checkSharedDAG, accepted]

/-- Every heterogeneous chain has a direct-checker-accepted SharedDAG
certificate whose table has exactly `2 * steps - 1` rows, where `steps` is
the number of macro invocations represented by its materialized trace. -/
theorem HeterogeneousParameterizedExpansionChain.has_sharedDAG_withEntryCount
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain code rules source target) :
    ∃ certificate : SharedDAGCertificate, ∃ steps : Nat,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true ∧
      certificate.entries.length + 1 = 2 * steps := by
  obtain ⟨trace⟩ := chain.toTrace code rules source target
  obtain ⟨verifiedPrefix, root, accepted, _prefixLength, sourceEq, targetEq⟩ :=
    trace.sharedDAG_checked
  let certificate : SharedDAGCertificate := ⟨trace.toSharedDAGEntries⟩
  refine ⟨certificate, trace.stepCount, ?_, ?_, ?_⟩
  · simp [certificate, checkedSharedDAGEndpoints, accepted, sourceEq, targetEq]
  · simp [certificate, checkSharedDAG, accepted]
  · simpa [certificate] using trace.toSharedDAGEntries_length

theorem expands_heterogeneous_parameterized_chain (code : BindingCode)
    (rules : List (Nat × Tree)) (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain code rules source target) :
    Expands rules (instantiateTree code source) (instantiateTree code target) := by
  induction chain with
  | one edge => exact expands_parameterized_edge code rules _ _ edge
  | append prior edge ih =>
      exact Expands.trans ih (expands_parameterized_edge code rules _ _ edge)

/-- A parameterized expansion chain also has a production tree certificate.
The witness preserves the exact abstract chain endpoints after realization,
and every macro edge is checked by the real `checkStep`. This makes the
semantic reuse slice consumable by certificate clients instead of stopping
at the `Expands` relation. -/
theorem parameterized_chain_has_checked_certificate
    (code : BindingCode) (rules : List (Nat × Tree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : ParameterizedExpansionChainInEnvironment code rules parameters body
      source target) :
    ∃ certificate : NLisp.ExpansionCertificate.Certificate,
      NLisp.ExpansionCertificate.source certificate = instantiateTree code source ∧
      NLisp.ExpansionCertificate.target certificate = instantiateTree code target ∧
      NLisp.ExpansionCertificate.check rules certificate = true := by
  induction chain with
  | one arguments holes fuel selected matched safe fuelEnough =>
      refine ⟨.macroStep 0 fuel 9 9
        (instantiateTree code (abstractParameterizedMacroRule parameters body))
        (instantiateTree code (abstractParameterizedMacroInput arguments))
        (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)), rfl, rfl, ?_⟩
      simpa [NLisp.ExpansionCertificate.check] using
        checkStep_parameters_tree_instantiation_in_environment code rules
          parameters arguments holes body fuel selected matched safe fuelEnough
  | @append source middle prior arguments holes fuel selected matched safe fuelEnough
      joins ih =>
      obtain ⟨previous, previousSource, previousTarget, previousChecked⟩ := ih
      let step : NLisp.ExpansionCertificate.Certificate := .macroStep 0 fuel 9 9
        (instantiateTree code (abstractParameterizedMacroRule parameters body))
        (instantiateTree code (abstractParameterizedMacroInput arguments))
        (instantiateTree code (copyAbstractOutputWithHoles 0 holes body))
      have stepChecked : NLisp.ExpansionCertificate.check rules step = true := by
        simpa [step, NLisp.ExpansionCertificate.check] using
          checkStep_parameters_tree_instantiation_in_environment code rules
            parameters arguments holes body fuel selected matched safe fuelEnough
      refine ⟨.trans previous step, previousSource, rfl, ?_⟩
      change (NLisp.ExpansionCertificate.check rules previous &&
        NLisp.ExpansionCertificate.check rules step &&
        decide (NLisp.ExpansionCertificate.target previous =
          NLisp.ExpansionCertificate.source step)) = true
      rw [previousChecked, stepChecked]
      simp only [Bool.true_and]
      apply decide_eq_true_eq.mpr
      rw [previousTarget, joins]
      simp [step, NLisp.ExpansionCertificate.source]

/-- A heterogeneous parameterized edge has a legacy-checkable tree
certificate. -/
theorem parameterized_edge_has_checked_certificate
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (edge : ParameterizedExpansionEdge code rules source target) :
    ∃ certificate : NLisp.ExpansionCertificate.Certificate,
      NLisp.ExpansionCertificate.source certificate = instantiateTree code source ∧
      NLisp.ExpansionCertificate.target certificate = instantiateTree code target ∧
      NLisp.ExpansionCertificate.check rules certificate = true := by
  rcases edge with ⟨parameters, arguments, holes, body, fuel,
    sourceEq, targetEq, selected, matched, safe, fuelEnough⟩
  subst source
  subst target
  refine ⟨.macroStep 0 fuel 9 9
    (instantiateTree code (abstractParameterizedMacroRule parameters body))
    (instantiateTree code (abstractParameterizedMacroInput arguments))
    (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)), rfl, rfl, ?_⟩
  simpa [NLisp.ExpansionCertificate.check] using
    checkStep_parameters_tree_instantiation_in_environment code rules
      parameters arguments holes body fuel selected matched safe fuelEnough

/-- Every heterogeneous parameterized chain builds a compositional tree
certificate accepted by the existing total checker. -/
theorem heterogeneous_parameterized_chain_has_checked_certificate
    (code : BindingCode) (rules : List (Nat × Tree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain code rules source target) :
    ∃ certificate : NLisp.ExpansionCertificate.Certificate,
      NLisp.ExpansionCertificate.source certificate = instantiateTree code source ∧
      NLisp.ExpansionCertificate.target certificate = instantiateTree code target ∧
      NLisp.ExpansionCertificate.check rules certificate = true := by
  induction chain with
  | one edge =>
      simpa using parameterized_edge_has_checked_certificate code rules _ _ edge
  | @append source middle prior edge ih =>
      obtain ⟨previous, previousSource, previousTarget, previousChecked⟩ := ih
      obtain ⟨step, stepSource, stepTarget, stepChecked⟩ :=
        parameterized_edge_has_checked_certificate code rules source middle edge
      refine ⟨.trans previous step, previousSource, ?_, ?_⟩
      · simpa using stepTarget
      · change (NLisp.ExpansionCertificate.check rules previous &&
          NLisp.ExpansionCertificate.check rules step &&
          decide (NLisp.ExpansionCertificate.target previous =
            NLisp.ExpansionCertificate.source step)) = true
        rw [previousChecked, stepChecked]
        simp only [Bool.true_and]
        apply decide_eq_true_eq.mpr
        rw [previousTarget, ← stepSource]

/-- A two-edge heterogeneous chain has a direct shared-DAG certificate. The
table stores each checked macro step once and combines them by a forward
reference to the two verified summaries. -/
theorem heterogeneous_two_edge_shared_dag
    (code : BindingCode) (rules : List (Nat × Tree))
    (source middle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source middle)
    (secondEdge : ParameterizedExpansionEdge code rules middle target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true := by
  rcases firstEdge with ⟨firstParameters, firstArguments, firstHoles,
    firstBody, firstFuel, firstSource, firstTarget, firstSelected,
    firstMatched, firstSafe, firstFuelEnough⟩
  rcases secondEdge with ⟨secondParameters, secondArguments, secondHoles,
    secondBody, secondFuel, secondSource, secondTarget, secondSelected,
    secondMatched, secondSafe, secondFuelEnough⟩
  let firstRule := instantiateTree code
    (abstractParameterizedMacroRule firstParameters firstBody)
  let firstInput := instantiateTree code
    (abstractParameterizedMacroInput firstArguments)
  let firstOutput := instantiateTree code
    (copyAbstractOutputWithHoles 0 firstHoles firstBody)
  let secondRule := instantiateTree code
    (abstractParameterizedMacroRule secondParameters secondBody)
  let secondInput := instantiateTree code
    (abstractParameterizedMacroInput secondArguments)
  let secondOutput := instantiateTree code
    (copyAbstractOutputWithHoles 0 secondHoles secondBody)
  let firstStep : SharedDAGEntry := .macroStep 0 firstFuel 9 9
    firstRule firstInput firstOutput
  let secondStep : SharedDAGEntry := .macroStep 0 secondFuel 9 9
    secondRule secondInput secondOutput
  let certificate : SharedDAGCertificate :=
    ⟨[firstStep, secondStep, .trans 0 1]⟩
  have firstAccepted : ExpansionCertificate.checkStep rules 0 firstFuel 9 9
      firstRule firstInput firstOutput = true := by
    simpa [firstRule, firstInput, firstOutput] using
      checkStep_parameters_tree_instantiation_in_environment code rules
        firstParameters firstArguments firstHoles firstBody firstFuel
        firstSelected firstMatched firstSafe firstFuelEnough
  have secondAccepted : ExpansionCertificate.checkStep rules 0 secondFuel 9 9
      secondRule secondInput secondOutput = true := by
    simpa [secondRule, secondInput, secondOutput] using
      checkStep_parameters_tree_instantiation_in_environment code rules
        secondParameters secondArguments secondHoles secondBody secondFuel
        secondSelected secondMatched secondSafe secondFuelEnough
  have outputsJoinConcrete :
      instantiateTree code (copyAbstractOutputWithHoles 0 firstHoles firstBody) =
        instantiateTree code (abstractParameterizedMacroInput secondArguments) :=
    congrArg (instantiateTree code) (firstTarget.symm.trans secondSource)
  refine ⟨certificate, ?_, ?_⟩
  · simp [certificate, checkedSharedDAGEndpoints, verifySharedDAGAux,
      verifySharedDAGEntry, transSummary, macroStepSummary, firstStep, secondStep,
      firstAccepted, secondAccepted,
      firstRule, firstInput, firstOutput, secondRule, secondInput, secondOutput]
    simp [outputsJoinConcrete, firstSource, secondTarget]
  · simp [certificate, checkSharedDAG, verifySharedDAGAux, verifySharedDAGEntry,
      transSummary, macroStepSummary,
      firstStep, secondStep, firstAccepted, secondAccepted,
      firstRule, firstInput, firstOutput, secondRule, secondInput, secondOutput]
    simp [outputsJoinConcrete]

/-- Three heterogeneous parameterized steps are represented directly in the
shared-DAG checker. The third row composes the prior summary with the final
step, so the final endpoints denote the whole three-step chain. -/
theorem heterogeneous_three_edge_shared_dag
    (code : BindingCode) (rules : List (Nat × Tree))
    (source firstMiddle secondMiddle target : AbstractTree)
    (firstEdge : ParameterizedExpansionEdge code rules source firstMiddle)
    (secondEdge : ParameterizedExpansionEdge code rules firstMiddle secondMiddle)
    (thirdEdge : ParameterizedExpansionEdge code rules secondMiddle target) :
    ∃ certificate : SharedDAGCertificate,
      checkedSharedDAGEndpoints rules certificate = some
        (instantiateTree code source, instantiateTree code target) ∧
      checkSharedDAG rules certificate = true := by
  rcases firstEdge with ⟨p₁, a₁, h₁, b₁, f₁, s₁, t₁, m₁, q₁, n₁, u₁⟩
  rcases secondEdge with ⟨p₂, a₂, h₂, b₂, f₂, s₂, t₂, m₂, q₂, n₂, u₂⟩
  rcases thirdEdge with ⟨p₃, a₃, h₃, b₃, f₃, s₃, t₃, m₃, q₃, n₃, u₃⟩
  let r₁ := instantiateTree code (abstractParameterizedMacroRule p₁ b₁)
  let i₁ := instantiateTree code (abstractParameterizedMacroInput a₁)
  let o₁ := instantiateTree code (copyAbstractOutputWithHoles 0 h₁ b₁)
  let r₂ := instantiateTree code (abstractParameterizedMacroRule p₂ b₂)
  let i₂ := instantiateTree code (abstractParameterizedMacroInput a₂)
  let o₂ := instantiateTree code (copyAbstractOutputWithHoles 0 h₂ b₂)
  let r₃ := instantiateTree code (abstractParameterizedMacroRule p₃ b₃)
  let i₃ := instantiateTree code (abstractParameterizedMacroInput a₃)
  let o₃ := instantiateTree code (copyAbstractOutputWithHoles 0 h₃ b₃)
  let e₁ : SharedDAGEntry := .macroStep 0 f₁ 9 9 r₁ i₁ o₁
  let e₂ : SharedDAGEntry := .macroStep 0 f₂ 9 9 r₂ i₂ o₂
  let e₃ : SharedDAGEntry := .macroStep 0 f₃ 9 9 r₃ i₃ o₃
  let certificate : SharedDAGCertificate :=
    ⟨[e₁, e₂, .trans 0 1, e₃, .trans 2 3]⟩
  have accepted₁ : ExpansionCertificate.checkStep rules 0 f₁ 9 9 r₁ i₁ o₁ = true := by
    simpa [r₁, i₁, o₁] using
      checkStep_parameters_tree_instantiation_in_environment code rules p₁ a₁ h₁ b₁ f₁ m₁ q₁ n₁ u₁
  have accepted₂ : ExpansionCertificate.checkStep rules 0 f₂ 9 9 r₂ i₂ o₂ = true := by
    simpa [r₂, i₂, o₂] using
      checkStep_parameters_tree_instantiation_in_environment code rules p₂ a₂ h₂ b₂ f₂ m₂ q₂ n₂ u₂
  have accepted₃ : ExpansionCertificate.checkStep rules 0 f₃ 9 9 r₃ i₃ o₃ = true := by
    simpa [r₃, i₃, o₃] using
      checkStep_parameters_tree_instantiation_in_environment code rules p₃ a₃ h₃ b₃ f₃ m₃ q₃ n₃ u₃
  have join₁Concrete :
      instantiateTree code (copyAbstractOutputWithHoles 0 h₁ b₁) =
        instantiateTree code (abstractParameterizedMacroInput a₂) :=
    congrArg (instantiateTree code) (t₁.symm.trans s₂)
  have join₂Concrete :
      instantiateTree code (copyAbstractOutputWithHoles 0 h₂ b₂) =
        instantiateTree code (abstractParameterizedMacroInput a₃) :=
    congrArg (instantiateTree code) (t₂.symm.trans s₃)
  refine ⟨certificate, ?_, ?_⟩
  · simp [certificate, checkedSharedDAGEndpoints, verifySharedDAGAux,
      verifySharedDAGEntry, transSummary, macroStepSummary, e₁, e₂, e₃,
      accepted₁, accepted₂, accepted₃, r₁, i₁, o₁, r₂, i₂, o₂, r₃, i₃, o₃]
    simp [join₁Concrete, join₂Concrete, s₁, t₃]
  · simp [certificate, checkSharedDAG, verifySharedDAGAux,
      verifySharedDAGEntry, transSummary, macroStepSummary, e₁, e₂, e₃,
      accepted₁, accepted₂, accepted₃, r₁, i₁, o₁, r₂, i₂, o₂, r₃, i₃, o₃]
    simp [join₁Concrete, join₂Concrete]

/-- Membership of a shared abstract dependency transports from one concrete
rule environment to another. The rule's spelling, origin, and abstract
identity fields are unchanged; only token realization differs. -/
theorem instantiateRuleEnvironment_member_recode
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (origin : Nat) (rule : AbstractTree)
    (selected : (origin, instantiateTree first rule) ∈
      instantiateRuleEnvironment first abstractRules) :
    (origin, instantiateTree second rule) ∈
      instantiateRuleEnvironment second abstractRules := by
  unfold instantiateRuleEnvironment at selected ⊢
  rcases List.mem_map.mp selected with ⟨entry, member, mapped⟩
  cases entry with
  | mk entryOrigin entryRule =>
      rcases Prod.mk.inj mapped with ⟨originEq, ruleEq⟩
      subst entryOrigin
      have abstractRuleEq : entryRule = rule := instantiateTree_injective first ruleEq
      subst entryRule
      exact List.mem_map.mpr ⟨(origin, rule), member, rfl⟩

private theorem macroRuleName_instantiateTree_eq (first second : BindingCode)
    (rule : AbstractTree) :
    (match instantiateTree first rule with
      | .list [.list (.atom head :: _), _, _, _] => some head.name
      | _ => none) =
    (match instantiateTree second rule with
      | .list [.list (.atom head :: _), _, _, _] => some head.name
      | _ => none) := by
  cases rule with
  | atom atom => simp [instantiateTree]
  | list children =>
      cases children with
      | nil => simp [instantiateTree]
      | cons firstChild rest1 =>
          cases rest1 with
          | nil => simp [instantiateTree]
          | cons secondChild rest2 =>
              cases rest2 with
              | nil => simp [instantiateTree]
              | cons thirdChild rest3 =>
                  cases rest3 with
                  | nil => simp [instantiateTree]
                  | cons fourthChild rest4 =>
                      cases rest4 with
                      | nil =>
                          cases firstChild with
                          | atom atom => simp [instantiateTree]
                          | list headChildren =>
                              cases headChildren with
                              | nil => simp [instantiateTree]
                              | cons head tail =>
                                  cases head with
                                  | atom atom => simp [instantiateTree, instantiateAtom]
                                  | list nested => simp [instantiateTree]
                      | cons extra remaining => simp [instantiateTree]

private theorem filterMap_cons_eq {α β : Type} (f : α → Option β)
    (head : α) (tail : List α) :
    List.filterMap f (head :: tail) =
      (match f head with
       | none => List.filterMap f tail
       | some value => value :: List.filterMap f tail) := rfl

theorem macroNames_instantiateRuleEnvironment_eq
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree)) :
    macroNames (instantiateRuleEnvironment first abstractRules) =
      macroNames (instantiateRuleEnvironment second abstractRules) := by
  induction abstractRules with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨origin, rule⟩
      change List.filterMap
          (fun entry => match entry.2 with
            | .list [.list (.atom head :: _), _, _, _] => some head.name
            | _ => none)
          ((origin, instantiateTree first rule) ::
            (instantiateRuleEnvironment first rest)) =
        List.filterMap
          (fun entry => match entry.2 with
            | .list [.list (.atom head :: _), _, _, _] => some head.name
            | _ => none)
          ((origin, instantiateTree second rule) ::
            (instantiateRuleEnvironment second rest))
      rw [filterMap_cons_eq, filterMap_cons_eq]
      simp only [Prod.snd]
      rw [macroRuleName_instantiateTree_eq first second rule]
      have ih' : List.filterMap
          (fun entry : Nat × Tree => match entry.2 with
            | .list [.list (.atom head :: _), _, _, _] => some head.name
            | _ => none)
          (instantiateRuleEnvironment first rest) =
        List.filterMap
          (fun entry : Nat × Tree => match entry.2 with
            | .list [.list (.atom head :: _), _, _, _] => some head.name
            | _ => none)
          (instantiateRuleEnvironment second rest) := ih
      split
      case h_1 => exact ih'
      case h_2 value _ => exact congrArg (fun names => value :: names) ih'

/-- A shared abstract chain equipped with the concrete compatibility evidence
needed in two potentially different token and rule environments. Abstract
matching and endpoints are shared; rule membership, dispatch safety, and fuel
are checked independently in each destination environment. -/
inductive PairedParameterizedExpansionChain
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (parameters : List AbstractTree) (body : AbstractTree) :
    AbstractTree → AbstractTree → Prop where
  | one (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (firstFuel secondFuel : Nat)
      (firstSelected : (0, instantiateTree first
        (abstractParameterizedMacroRule parameters body)) ∈ firstRules)
      (secondSelected : (0, instantiateTree second
        (abstractParameterizedMacroRule parameters body)) ∈ secondRules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
        (instantiateTree first body))
      (secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
        (instantiateTree second body))
      (firstFuelEnough : referenceTreeFuel (instantiateTree first body) ≤ firstFuel)
      (secondFuelEnough : referenceTreeFuel (instantiateTree second body) ≤ secondFuel) :
      PairedParameterizedExpansionChain first second firstRules secondRules
        parameters body (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body)
  | append {source middle : AbstractTree}
      (prior : PairedParameterizedExpansionChain first second firstRules secondRules
        parameters body source middle)
      (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (firstFuel secondFuel : Nat)
      (firstSelected : (0, instantiateTree first
        (abstractParameterizedMacroRule parameters body)) ∈ firstRules)
      (secondSelected : (0, instantiateTree second
        (abstractParameterizedMacroRule parameters body)) ∈ secondRules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
        (instantiateTree first body))
      (secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
        (instantiateTree second body))
      (firstFuelEnough : referenceTreeFuel (instantiateTree first body) ≤ firstFuel)
      (secondFuelEnough : referenceTreeFuel (instantiateTree second body) ≤ secondFuel)
      (joins : middle = abstractParameterizedMacroInput arguments) :
      PairedParameterizedExpansionChain first second firstRules secondRules
        parameters body source (copyAbstractOutputWithHoles 0 holes body)

/-- A shared macro-step template stores one fuel value. This evidence relation
tracks paired chains whose corresponding edges use the same fuel. -/
inductive FuelAlignedPairedParameterizedExpansionChain
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (parameters : List AbstractTree) (body : AbstractTree) :
    AbstractTree → AbstractTree → Prop where
  | one (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (firstFuel secondFuel : Nat)
      (firstSelected : (0, instantiateTree first
        (abstractParameterizedMacroRule parameters body)) ∈ firstRules)
      (secondSelected : (0, instantiateTree second
        (abstractParameterizedMacroRule parameters body)) ∈ secondRules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
        (instantiateTree first body))
      (secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
        (instantiateTree second body))
      (firstFuelEnough : referenceTreeFuel (instantiateTree first body) ≤ firstFuel)
      (secondFuelEnough : referenceTreeFuel (instantiateTree second body) ≤ secondFuel)
      (sameFuel : firstFuel = secondFuel) :
      FuelAlignedPairedParameterizedExpansionChain first second firstRules secondRules
        parameters body (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body)
  | append {source middle : AbstractTree}
      (prior : PairedParameterizedExpansionChain first second firstRules secondRules
        parameters body source middle)
      (priorFuelAligned : FuelAlignedPairedParameterizedExpansionChain
        first second firstRules secondRules parameters body source middle)
      (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (firstFuel secondFuel : Nat)
      (firstSelected : (0, instantiateTree first
        (abstractParameterizedMacroRule parameters body)) ∈ firstRules)
      (secondSelected : (0, instantiateTree second
        (abstractParameterizedMacroRule parameters body)) ∈ secondRules)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (firstSafe : NeutralCopyTreeSafe (macroNames firstRules)
        (instantiateTree first body))
      (secondSafe : NeutralCopyTreeSafe (macroNames secondRules)
        (instantiateTree second body))
      (firstFuelEnough : referenceTreeFuel (instantiateTree first body) ≤ firstFuel)
      (secondFuelEnough : referenceTreeFuel (instantiateTree second body) ≤ secondFuel)
      (sameFuel : firstFuel = secondFuel)
      (joins : middle = abstractParameterizedMacroInput arguments) :
      FuelAlignedPairedParameterizedExpansionChain first second firstRules secondRules
        parameters body source (copyAbstractOutputWithHoles 0 holes body)

/-- One abstract expansion chain realizes as semantic derivations in both
destinations when every edge carries its environment-specific compatibility
evidence. This theorem exposes the reuse condition for differing rule lists
without assuming that rule or dispatch compatibility can be inferred. -/
theorem expands_paired_parameters_finite_chain
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : PairedParameterizedExpansionChain first second firstRules secondRules
      parameters body source target) :
    Expands firstRules (instantiateTree first source) (instantiateTree first target) ∧
      Expands secondRules (instantiateTree second source) (instantiateTree second target) := by
  induction chain with
  | one arguments holes firstFuel secondFuel firstSelected secondSelected matched
      firstSafe secondSafe firstFuelEnough secondFuelEnough =>
      exact ⟨expands_parameters_tree_instantiation_in_environment first firstRules
          parameters arguments holes body firstFuel firstSelected matched firstSafe
          firstFuelEnough,
        expands_parameters_tree_instantiation_in_environment second secondRules
          parameters arguments holes body secondFuel secondSelected matched secondSafe
          secondFuelEnough⟩
  | @append source middle prior arguments holes firstFuel secondFuel firstSelected
      secondSelected matched firstSafe secondSafe firstFuelEnough secondFuelEnough joins ih =>
      have firstStep := expands_parameters_tree_instantiation_in_environment first
        firstRules parameters arguments holes body firstFuel firstSelected matched
        firstSafe firstFuelEnough
      have secondStep := expands_parameters_tree_instantiation_in_environment second
        secondRules parameters arguments holes body secondFuel secondSelected matched
        secondSafe secondFuelEnough
      have firstAligned : Expands firstRules (instantiateTree first middle)
          (instantiateTree first (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [joins]
        exact firstStep
      have secondAligned : Expands secondRules (instantiateTree second middle)
          (instantiateTree second (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [joins]
        exact secondStep
      exact ⟨Expands.trans ih.1 firstAligned, Expands.trans ih.2 secondAligned⟩

/-- Lift a paired, checked macro chain into a derivation template composed of
reflexive trees, list contexts, and transitivity. Each macro node carries the
environment-specific rule-selection, dispatch-safety, and fuel evidence from
`PairedParameterizedExpansionChain`; the abstract endpoints and joins are
shared between the two binding realizations. -/
inductive ReusableParameterizedDerivation
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree)) :
    AbstractTree → AbstractTree → Prop where
  | refl (tree : AbstractTree) :
      ReusableParameterizedDerivation first second firstRules secondRules tree tree
  | congList (pre suffix : List AbstractTree) (source target : AbstractTree)
      (child : ReusableParameterizedDerivation first second firstRules secondRules
        source target) :
      ReusableParameterizedDerivation first second firstRules secondRules
        (.list (pre ++ source :: suffix)) (.list (pre ++ target :: suffix))
  | macroStep (parameters : List AbstractTree) (body source target : AbstractTree)
      (chain : PairedParameterizedExpansionChain first second firstRules secondRules
        parameters body source target) :
      ReusableParameterizedDerivation first second firstRules secondRules source target
  | trans {source middle target : AbstractTree}
      (firstDerivation : ReusableParameterizedDerivation first second
        firstRules secondRules source middle)
      (secondDerivation : ReusableParameterizedDerivation first second
        firstRules secondRules middle target) :
      ReusableParameterizedDerivation first second firstRules secondRules source target

/-- Forget the other destination's checker evidence while retaining one valid
parameterized chain. These projections let the chain certificate theorem
reuse the already proved production-checker bridge for each environment. -/
def PairedParameterizedExpansionChain.firstProjection
    (chain : PairedParameterizedExpansionChain first second firstRules secondRules
      parameters body source target) :
    ParameterizedExpansionChainInEnvironment first firstRules parameters body
      source target := by
  induction chain with
  | one arguments holes firstFuel secondFuel firstSelected secondSelected matched
      firstSafe secondSafe firstFuelEnough secondFuelEnough =>
      exact .one arguments holes firstFuel firstSelected matched firstSafe firstFuelEnough
  | @append source middle prior arguments holes firstFuel secondFuel firstSelected
      secondSelected matched firstSafe secondSafe firstFuelEnough secondFuelEnough joins ih =>
      exact .append ih arguments holes firstFuel firstSelected matched firstSafe
        firstFuelEnough joins

def PairedParameterizedExpansionChain.secondProjection
    (chain : PairedParameterizedExpansionChain first second firstRules secondRules
      parameters body source target) :
    ParameterizedExpansionChainInEnvironment second secondRules parameters body
      source target := by
  induction chain with
  | one arguments holes firstFuel secondFuel firstSelected secondSelected matched
      firstSafe secondSafe firstFuelEnough secondFuelEnough =>
      exact .one arguments holes secondFuel secondSelected matched secondSafe secondFuelEnough
  | @append source middle prior arguments holes firstFuel secondFuel firstSelected
      secondSelected matched firstSafe secondSafe firstFuelEnough secondFuelEnough joins ih =>
      exact .append ih arguments holes secondFuel secondSelected matched secondSafe
        secondFuelEnough joins

/-- A paired invocation chain has independently accepted certificates in both
destinations, even when their concrete rule lists differ. -/
theorem pairedParameterizedChain_checked_certificates
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : PairedParameterizedExpansionChain first second firstRules secondRules
      parameters body source target) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.source firstCertificate = instantiateTree first source ∧
      NLisp.ExpansionCertificate.target firstCertificate = instantiateTree first target ∧
      NLisp.ExpansionCertificate.check firstRules firstCertificate = true ∧
      NLisp.ExpansionCertificate.source secondCertificate = instantiateTree second source ∧
      NLisp.ExpansionCertificate.target secondCertificate = instantiateTree second target ∧
      NLisp.ExpansionCertificate.check secondRules secondCertificate = true := by
  obtain ⟨firstCertificate, firstSource, firstTarget, firstChecked⟩ :=
    parameterized_chain_has_checked_certificate first firstRules parameters body source target
      chain.firstProjection
  obtain ⟨secondCertificate, secondSource, secondTarget, secondChecked⟩ :=
    parameterized_chain_has_checked_certificate second secondRules parameters body source target
      chain.secondProjection
  exact ⟨firstCertificate, secondCertificate, firstSource, firstTarget, firstChecked,
    secondSource, secondTarget, secondChecked⟩

theorem Expands.congList (rules : List (Nat × Tree))
    (pre suffix : List Tree) (source target : Tree)
    (edge : Expands rules source target) :
    Expands rules (.list (pre ++ source :: suffix))
      (.list (pre ++ target :: suffix)) := by
  induction pre with
  | nil => simpa using Expands.cons edge (Expands.refl (.list suffix))
  | cons head tail ih =>
      simpa [List.cons_append] using Expands.cons (Expands.refl head) ih

/-- Every accepted shared parameterized derivation realizes as an actual C
`Expands` proof in both binding environments. The only environment-specific
conditions occur at macro nodes and are retained in their paired evidence. -/
theorem reusableParameterizedDerivation_sound
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (source target : AbstractTree)
    (derivation : ReusableParameterizedDerivation first second
      firstRules secondRules source target) :
    Expands firstRules (instantiateTree first source) (instantiateTree first target) ∧
      Expands secondRules (instantiateTree second source) (instantiateTree second target) := by
  induction derivation with
  | refl tree => exact ⟨.refl _, .refl _⟩
  | congList pre suffix source target _child ih =>
      refine ⟨?_, ?_⟩
      · simpa [instantiateTree_list, instantiateAbstractTreeList_eq_map,
          List.map_append] using Expands.congList firstRules (instantiateAbstractTreeList first pre)
          (instantiateAbstractTreeList first suffix) (instantiateTree first source)
          (instantiateTree first target) ih.1
      · simpa [instantiateTree_list, instantiateAbstractTreeList_eq_map,
          List.map_append] using Expands.congList secondRules (instantiateAbstractTreeList second pre)
          (instantiateAbstractTreeList second suffix) (instantiateTree second source)
          (instantiateTree second target) ih.2
  | macroStep parameters body source target chain =>
      exact expands_paired_parameters_finite_chain first second firstRules secondRules
        parameters body source target chain
  | trans _firstDerivation _secondDerivation ihFirst ihSecond =>
      exact ⟨Expands.trans ihFirst.1 ihSecond.1, Expands.trans ihFirst.2 ihSecond.2⟩

/-- The composed reusable derivation has accepted legacy certificates in both
destinations. This theorem covers the relation's reflexive, list-context,
parameterized-macro-chain, and transitivity constructors, so the current
transport result is connected to the independent checker after composition. -/
theorem reusableParameterizedDerivation_checked_certificates
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (source target : AbstractTree)
    (derivation : ReusableParameterizedDerivation first second
      firstRules secondRules source target) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.source firstCertificate = instantiateTree first source ∧
      NLisp.ExpansionCertificate.target firstCertificate = instantiateTree first target ∧
      NLisp.ExpansionCertificate.check firstRules firstCertificate = true ∧
      NLisp.ExpansionCertificate.source secondCertificate = instantiateTree second source ∧
      NLisp.ExpansionCertificate.target secondCertificate = instantiateTree second target ∧
      NLisp.ExpansionCertificate.check secondRules secondCertificate = true := by
  induction derivation with
  | refl tree =>
      exact ⟨.refl (instantiateTree first tree), .refl (instantiateTree second tree),
        rfl, rfl, by simp [NLisp.ExpansionCertificate.check],
        rfl, rfl, by simp [NLisp.ExpansionCertificate.check]⟩
  | congList pre suffix source target _child ih =>
      obtain ⟨firstChild, secondChild, firstSource, firstTarget, firstChecked,
        secondSource, secondTarget, secondChecked⟩ := ih
      refine ⟨.congList (instantiateAbstractTreeList first pre)
          (instantiateAbstractTreeList first suffix) firstChild,
        .congList (instantiateAbstractTreeList second pre)
          (instantiateAbstractTreeList second suffix) secondChild, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [NLisp.ExpansionCertificate.source, instantiateTree_list,
          instantiateAbstractTreeList_eq_map, List.map_append, firstSource]
      · simp [NLisp.ExpansionCertificate.target, instantiateTree_list,
          instantiateAbstractTreeList_eq_map, List.map_append, firstTarget]
      · simpa [NLisp.ExpansionCertificate.check] using firstChecked
      · simp [NLisp.ExpansionCertificate.source, instantiateTree_list,
          instantiateAbstractTreeList_eq_map, List.map_append, secondSource]
      · simp [NLisp.ExpansionCertificate.target, instantiateTree_list,
          instantiateAbstractTreeList_eq_map, List.map_append, secondTarget]
      · simpa [NLisp.ExpansionCertificate.check] using secondChecked
  | macroStep parameters body source target chain =>
      exact pairedParameterizedChain_checked_certificates first second firstRules secondRules
        parameters body source target chain
  | trans _firstDerivation _secondDerivation ihFirst ihSecond =>
      obtain ⟨firstLeft, secondLeft, firstLeftSource, firstLeftTarget, firstLeftChecked,
        secondLeftSource, secondLeftTarget, secondLeftChecked⟩ := ihFirst
      obtain ⟨firstRight, secondRight, firstRightSource, firstRightTarget, firstRightChecked,
        secondRightSource, secondRightTarget, secondRightChecked⟩ := ihSecond
      have firstJoin : NLisp.ExpansionCertificate.target firstLeft =
          NLisp.ExpansionCertificate.source firstRight := by
        rw [firstLeftTarget, firstRightSource]
      have secondJoin : NLisp.ExpansionCertificate.target secondLeft =
          NLisp.ExpansionCertificate.source secondRight := by
        rw [secondLeftTarget, secondRightSource]
      exact ⟨.trans firstLeft firstRight, .trans secondLeft secondRight,
        firstLeftSource, firstRightTarget,
        NLisp.ExpansionCertificate.check_trans firstLeftChecked firstRightChecked firstJoin,
        secondLeftSource, secondRightTarget,
        NLisp.ExpansionCertificate.check_trans secondLeftChecked secondRightChecked secondJoin⟩

/-- Compose two transported invocations of the same abstract parameterized
rule. The explicit abstract boundary equation is the interface join required
by `Expands.trans`; after realization, the first copier output is exactly the
second macro call input. -/
theorem expands_parameters_two_steps_instantiation (code : BindingCode)
    (parameters arguments₁ arguments₂ : List AbstractTree)
    (holes₁ holes₂ : List (String × AbstractTree)) (body : AbstractTree)
    (fuel₁ fuel₂ : Nat)
    (matchedAbstract₁ : abstractHoleEntries parameters arguments₁ = some holes₁)
    (matchedAbstract₂ : abstractHoleEntries parameters arguments₂ = some holes₂)
    (safe₁ : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (safe₂ : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough₁ : referenceTreeFuel (instantiateTree code body) ≤ fuel₁)
    (fuelEnough₂ : referenceTreeFuel (instantiateTree code body) ≤ fuel₂)
    (joined : copyAbstractOutputWithHoles 0 holes₁ body =
      abstractParameterizedMacroInput arguments₂) :
    Expands
      [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
      (instantiateTree code (abstractParameterizedMacroInput arguments₁))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes₂ body)) := by
  have first := expands_parameters_tree_instantiation code parameters arguments₁
    holes₁ body fuel₁ matchedAbstract₁ safe₁ fuelEnough₁
  have second := expands_parameters_tree_instantiation code parameters arguments₂
    holes₂ body fuel₂ matchedAbstract₂ safe₂ fuelEnough₂
  have joinedConcrete := congrArg (instantiateTree code) joined
  have secondAligned : Expands
      [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes₁ body))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes₂ body)) := by
    rw [joinedConcrete]
    exact second
  exact Expands.trans first secondAligned

/-- The neutral-dispatch guard only reads list shape and atom spelling. Both
are preserved when the same abstract syntax is realized by different binding
codes. -/
theorem counterNeutralListHead_instantiate_code_eq (first second : BindingCode)
    (macros : List String) (trees : List AbstractTree) :
    counterNeutralListHead macros (instantiateAbstractTreeList first trees) =
      counterNeutralListHead macros (instantiateAbstractTreeList second trees) := by
  rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
  cases trees with
  | nil => rfl
  | cons head tail =>
      cases head <;>
        simp [counterNeutralListHead, instantiateTree, instantiateAtom]

/-- Constructor counts are independent of the token realization. -/
theorem treeNodeCount_instantiate_code_eq (first second : BindingCode)
    (tree : AbstractTree) :
    treeNodeCount (instantiateTree first tree) =
      treeNodeCount (instantiateTree second tree) := by
  refine AbstractTree.rec
    (motive_1 := fun tree =>
      treeNodeCount (instantiateTree first tree) =
        treeNodeCount (instantiateTree second tree))
    (motive_2 := fun trees =>
      treeListNodeCount (instantiateAbstractTreeList first trees) =
        treeListNodeCount (instantiateAbstractTreeList second trees))
    ?atom ?list (by rfl) ?cons tree
  · intro atom
    rfl
  · intro children childrenEq
    change treeListNodeCount (instantiateAbstractTreeList first children) + 1 =
      treeListNodeCount (instantiateAbstractTreeList second children) + 1
    exact congrArg Nat.succ childrenEq
  · intro head tail headEq tailEq
    rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
    simp only [treeListNodeCount, List.map_cons]
    change treeNodeCount (instantiateTree first head) +
        treeListNodeCount (List.map (instantiateTree first) tail) =
      treeNodeCount (instantiateTree second head) +
        treeListNodeCount (List.map (instantiateTree second) tail)
    have tailEq' : treeListNodeCount (List.map (instantiateTree first) tail) =
        treeListNodeCount (List.map (instantiateTree second) tail) := by
      simpa only [instantiateAbstractTreeList_eq_map] using tailEq
    rw [headEq, tailEq']

/-- The reference fuel measure ignores identity realization and depends only
on the abstract tree constructors. -/
theorem referenceTreeFuel_instantiate_code_eq (first second : BindingCode)
    (tree : AbstractTree) :
    referenceTreeFuel (instantiateTree first tree) =
      referenceTreeFuel (instantiateTree second tree) := by
  rw [referenceTreeFuel, referenceTreeFuel, treeNodeCount_instantiate_code_eq]

/-- The copier's conservative-dispatch condition is invariant under changing
only the token realization in a `BindingCode`. -/
theorem neutralCopyTreeSafe_instantiate_code_iff (first second : BindingCode)
    (macros : List String) (tree : AbstractTree) :
    NeutralCopyTreeSafe macros (instantiateTree first tree) ↔
      NeutralCopyTreeSafe macros (instantiateTree second tree) := by
  refine AbstractTree.rec
    (motive_1 := fun tree =>
      NeutralCopyTreeSafe macros (instantiateTree first tree) ↔
        NeutralCopyTreeSafe macros (instantiateTree second tree))
    (motive_2 := fun trees =>
      NeutralCopyTreesSafe macros (instantiateAbstractTreeList first trees) ↔
        NeutralCopyTreesSafe macros (instantiateAbstractTreeList second trees))
    ?atom ?list (by rfl) ?cons tree
  · intro atom
    rfl
  · intro children childrenSafe
    change (counterNeutralListHead macros
          (instantiateAbstractTreeList first children) = true ∧
        NeutralCopyTreesSafe macros (instantiateAbstractTreeList first children)) ↔
      (counterNeutralListHead macros
          (instantiateAbstractTreeList second children) = true ∧
        NeutralCopyTreesSafe macros (instantiateAbstractTreeList second children))
    rw [counterNeutralListHead_instantiate_code_eq first second macros children]
    exact and_congr_right fun _ => childrenSafe
  · intro head tail headSafe tailSafe
    rw [instantiateAbstractTreeList_eq_map, instantiateAbstractTreeList_eq_map]
    simp only [NeutralCopyTreeSafe, NeutralCopyTreesSafe, List.map_cons,
      Tree.rec, Tree.rec_1]
    apply and_congr headSafe
    simpa only [NeutralCopyTreesSafe, instantiateAbstractTreeList_eq_map] using tailSafe

/-- Recode a macro-aware parameterized chain across two binding realizations.
Abstract copier safety is retained unchanged, while rule membership, macro
registration, and fuel bounds agree across the realizations. -/
theorem MacroAwareParameterizedExpansionChainInEnvironment.recode
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : MacroAwareParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    MacroAwareParameterizedExpansionChainInEnvironment second
      (instantiateRuleEnvironment second abstractRules) parameters body source target := by
  induction chain with
  | one arguments holes fuel selected matched safe fuelEnough =>
      have selectedSecond := instantiateRuleEnvironment_member_recode first second
        abstractRules 0 (abstractParameterizedMacroRule parameters body) selected
      have namesAgree := macroNames_instantiateRuleEnvironment_eq
        first second abstractRules
      have safeAtDestination : AbstractMacroAwareCopyTreeSafe
          (macroNames (instantiateRuleEnvironment second abstractRules)) holes body := by
        rw [← namesAgree]
        exact safe
      have fuelSecond : referenceTreeFuel (instantiateTree second body) ≤ fuel := by
        rw [← referenceTreeFuel_instantiate_code_eq first second body]
        exact fuelEnough
      exact .one arguments holes fuel selectedSecond matched safeAtDestination fuelSecond
  | @append source middle prior arguments holes fuel selected matched safe fuelEnough
      joins ih =>
      have selectedSecond := instantiateRuleEnvironment_member_recode first second
        abstractRules 0 (abstractParameterizedMacroRule parameters body) selected
      have namesAgree := macroNames_instantiateRuleEnvironment_eq
        first second abstractRules
      have safeAtDestination : AbstractMacroAwareCopyTreeSafe
          (macroNames (instantiateRuleEnvironment second abstractRules)) holes body := by
        rw [← namesAgree]
        exact safe
      have fuelSecond : referenceTreeFuel (instantiateTree second body) ≤ fuel := by
        rw [← referenceTreeFuel_instantiate_code_eq first second body]
        exact fuelEnough
      exact .append ih arguments holes fuel selectedSecond matched safeAtDestination
        fuelSecond joins

/-- A macro-aware abstract chain denotes a production expansion in both the
source and destination binding realizations of its shared rule environment. -/
theorem expands_macroAware_parameters_cross_instantiations
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : MacroAwareParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    Expands (instantiateRuleEnvironment first abstractRules)
        (instantiateTree first source) (instantiateTree first target) ∧
      Expands (instantiateRuleEnvironment second abstractRules)
        (instantiateTree second source) (instantiateTree second target) := by
  exact ⟨expands_macroAware_parameters_finite_chain_in_environment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target chain,
    expands_macroAware_parameters_finite_chain_in_environment second
      (instantiateRuleEnvironment second abstractRules) parameters body source target
      (chain.recode first second abstractRules parameters body source target)⟩

/-- Recode a checked parameterized chain to the second binding realization
when both concrete rule lists instantiate one shared abstract rule list.
Rule selection follows by transporting list membership; ordinary-copy
dispatch safety and the reference-tree fuel bound are invariant under the
binding realization. Rule-name preservation follows from the shared abstract
rule list, so no separate dispatch compatibility premise is needed. -/
theorem ParameterizedExpansionChainInEnvironment.recode
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : ParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    ParameterizedExpansionChainInEnvironment second
      (instantiateRuleEnvironment second abstractRules) parameters body source target := by
  induction chain with
  | one arguments holes fuel selected matched safe fuelEnough =>
      have selectedSecond := instantiateRuleEnvironment_member_recode first second
        abstractRules 0 (abstractParameterizedMacroRule parameters body) selected
      have macroNamesAgree := macroNames_instantiateRuleEnvironment_eq
        first second abstractRules
      have safeSecond : NeutralCopyTreeSafe
          (macroNames (instantiateRuleEnvironment second abstractRules))
          (instantiateTree second body) := by
        rw [← macroNamesAgree]
        exact (neutralCopyTreeSafe_instantiate_code_iff first second
          (macroNames (instantiateRuleEnvironment first abstractRules)) body).mp safe
      have fuelSecond : referenceTreeFuel (instantiateTree second body) ≤ fuel := by
        rw [← referenceTreeFuel_instantiate_code_eq first second body]
        exact fuelEnough
      exact .one arguments holes fuel selectedSecond matched safeSecond fuelSecond
  | @append source middle prior arguments holes fuel selected matched safe fuelEnough
      joins ih =>
      have selectedSecond := instantiateRuleEnvironment_member_recode first second
        abstractRules 0 (abstractParameterizedMacroRule parameters body) selected
      have macroNamesAgree := macroNames_instantiateRuleEnvironment_eq
        first second abstractRules
      have safeSecond : NeutralCopyTreeSafe
          (macroNames (instantiateRuleEnvironment second abstractRules))
          (instantiateTree second body) := by
        rw [← macroNamesAgree]
        exact (neutralCopyTreeSafe_instantiate_code_iff first second
          (macroNames (instantiateRuleEnvironment first abstractRules)) body).mp safe
      have fuelSecond : referenceTreeFuel (instantiateTree second body) ≤ fuel := by
        rw [← referenceTreeFuel_instantiate_code_eq first second body]
        exact fuelEnough
      exact .append ih arguments holes fuel selectedSecond matched safeSecond
        fuelSecond joins

/-- Transport one heterogeneous edge between two concrete binding codes when
both rule lists come from the same abstract rule environment. -/
theorem ParameterizedExpansionEdge.recode
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (edge : ParameterizedExpansionEdge first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ParameterizedExpansionEdge second
      (instantiateRuleEnvironment second abstractRules) source target := by
  rcases edge with ⟨parameters, arguments, holes, body, fuel,
    sourceEq, targetEq, selected, matched, safe, fuelEnough⟩
  refine ⟨parameters, arguments, holes, body, fuel, sourceEq, targetEq, ?_,
    matched, ?_, ?_⟩
  · exact instantiateRuleEnvironment_member_recode first second abstractRules
      0 (abstractParameterizedMacroRule parameters body) selected
  · have namesAgree := macroNames_instantiateRuleEnvironment_eq
      first second abstractRules
    rw [← namesAgree]
    exact (neutralCopyTreeSafe_instantiate_code_iff first second
      (macroNames (instantiateRuleEnvironment first abstractRules)) body).mp safe
  · rw [← referenceTreeFuel_instantiate_code_eq first second body]
    exact fuelEnough

/-- Recode a heterogeneous chain edge by edge. Each edge retains its own rule
and body data; only the shared abstract rule environment is transported. -/
theorem HeterogeneousParameterizedExpansionChain.recode
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    HeterogeneousParameterizedExpansionChain second
      (instantiateRuleEnvironment second abstractRules) source target := by
  induction chain with
  | one edge => exact .one (edge.recode first second abstractRules _ _)
  | append prior edge ih =>
      exact .append ih (edge.recode first second abstractRules _ _)

/-- Trace materialization of a heterogeneous chain and its recoded chain has
the same number of macro invocations, independently of the realized token
identities. -/
theorem HeterogeneousParameterizedExpansionChain.recode_traces_stepCount_eq
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ firstTrace : ParameterizedExpansionTrace first
        (instantiateRuleEnvironment first abstractRules) source target,
      ∃ secondTrace : ParameterizedExpansionTrace second
        (instantiateRuleEnvironment second abstractRules) source target,
        firstTrace.stepCount = secondTrace.stepCount := by
  induction chain with
  | one edge =>
      let firstTrace := ParameterizedExpansionTrace.one
        (chooseParameterizedExpansionEdgeData first
          (instantiateRuleEnvironment first abstractRules) _ _ edge)
      let secondTrace := ParameterizedExpansionTrace.one
        (chooseParameterizedExpansionEdgeData second
          (instantiateRuleEnvironment second abstractRules) _ _
          (edge.recode first second abstractRules _ _))
      exact ⟨firstTrace, secondTrace, rfl⟩
  | append prior edge ih =>
      obtain ⟨firstPrior, secondPrior, priorCount⟩ := ih
      let firstEdge := chooseParameterizedExpansionEdgeData first
        (instantiateRuleEnvironment first abstractRules) _ _ edge
      let secondEdge := chooseParameterizedExpansionEdgeData second
        (instantiateRuleEnvironment second abstractRules) _ _
        (edge.recode first second abstractRules _ _)
      refine ⟨.append firstPrior firstEdge, .append secondPrior secondEdge, ?_⟩
      simp [ParameterizedExpansionTrace.stepCount, priorCount]

/-- Heterogeneous parameterized expansion evidence is reusable across two
binding realizations of one shared abstract rule environment. -/
theorem expands_heterogeneous_parameterized_chain_cross_instantiations
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    Expands (instantiateRuleEnvironment first abstractRules)
        (instantiateTree first source) (instantiateTree first target) ∧
      Expands (instantiateRuleEnvironment second abstractRules)
        (instantiateTree second source) (instantiateTree second target) := by
  exact ⟨expands_heterogeneous_parameterized_chain first
      (instantiateRuleEnvironment first abstractRules) source target chain,
    expands_heterogeneous_parameterized_chain second
      (instantiateRuleEnvironment second abstractRules) source target
      (chain.recode first second abstractRules source target)⟩

/-- A checked parameterized chain over a shared abstract rule environment
produces legacy-accepted tree certificates in both concrete token
realizations. This strengthens semantic T1 transport to the actual independent
certificate checker for the current binder-free parameterized-copy slice. -/
theorem parameterized_chain_checked_certificates_cross_instantiations
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : ParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.source firstCertificate = instantiateTree first source ∧
      NLisp.ExpansionCertificate.target firstCertificate = instantiateTree first target ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      NLisp.ExpansionCertificate.source secondCertificate = instantiateTree second source ∧
      NLisp.ExpansionCertificate.target secondCertificate = instantiateTree second target ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment second abstractRules) secondCertificate = true := by
  obtain ⟨firstCertificate, firstSource, firstTarget, firstChecked⟩ :=
    parameterized_chain_has_checked_certificate first
      (instantiateRuleEnvironment first abstractRules) parameters body source target chain
  obtain ⟨secondCertificate, secondSource, secondTarget, secondChecked⟩ :=
    parameterized_chain_has_checked_certificate second
      (instantiateRuleEnvironment second abstractRules) parameters body source target
      (chain.recode first second abstractRules parameters body source target)
  exact ⟨firstCertificate, secondCertificate, firstSource, firstTarget, firstChecked,
    secondSource, secondTarget, secondChecked⟩

/-- A heterogeneous chain with a potentially different parameter list and
template body at each edge also yields independently checked certificates in
both token realizations of one shared abstract rule environment. -/
theorem heterogeneous_parameterized_chain_checked_certificates_cross_instantiations
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ firstCertificate secondCertificate,
      NLisp.ExpansionCertificate.source firstCertificate = instantiateTree first source ∧
      NLisp.ExpansionCertificate.target firstCertificate = instantiateTree first target ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      NLisp.ExpansionCertificate.source secondCertificate = instantiateTree second source ∧
      NLisp.ExpansionCertificate.target secondCertificate = instantiateTree second target ∧
      NLisp.ExpansionCertificate.check
        (instantiateRuleEnvironment second abstractRules) secondCertificate = true := by
  obtain ⟨firstCertificate, firstSource, firstTarget, firstChecked⟩ :=
    heterogeneous_parameterized_chain_has_checked_certificate first
      (instantiateRuleEnvironment first abstractRules) source target chain
  obtain ⟨secondCertificate, secondSource, secondTarget, secondChecked⟩ :=
    heterogeneous_parameterized_chain_has_checked_certificate second
      (instantiateRuleEnvironment second abstractRules) source target
      (chain.recode first second abstractRules source target)
  exact ⟨firstCertificate, secondCertificate, firstSource, firstTarget, firstChecked,
    secondSource, secondTarget, secondChecked⟩

/-- Materialize one shared-DAG certificate per realization of a heterogeneous
chain over a common abstract rule environment. Both certificates are accepted
by the direct shared-DAG checker and retain their realization-specific roots. -/
theorem heterogeneous_parameterized_chain_sharedDAG_cross_instantiations
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ firstCertificate secondCertificate,
      checkedSharedDAGEndpoints (instantiateRuleEnvironment first abstractRules)
        firstCertificate = some (instantiateTree first source, instantiateTree first target) ∧
      checkSharedDAG (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      checkedSharedDAGEndpoints (instantiateRuleEnvironment second abstractRules)
        secondCertificate = some (instantiateTree second source, instantiateTree second target) ∧
      checkSharedDAG (instantiateRuleEnvironment second abstractRules) secondCertificate = true := by
  obtain ⟨firstCertificate, firstEndpoints, firstChecked⟩ :=
    chain.has_sharedDAG first (instantiateRuleEnvironment first abstractRules) source target
  obtain ⟨secondCertificate, secondEndpoints, secondChecked⟩ :=
    (chain.recode first second abstractRules source target).has_sharedDAG second
      (instantiateRuleEnvironment second abstractRules) source target
  exact ⟨firstCertificate, secondCertificate, firstEndpoints, firstChecked,
    secondEndpoints, secondChecked⟩

/-- The two checker-accepted SharedDAG certificates for recoded heterogeneous
chains have equal row counts, exactly `2 * steps - 1` for the common number of
macro invocations. -/
theorem heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_entryCount
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ firstCertificate secondCertificate steps,
      checkedSharedDAGEndpoints (instantiateRuleEnvironment first abstractRules)
        firstCertificate = some (instantiateTree first source, instantiateTree first target) ∧
      checkSharedDAG (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      checkedSharedDAGEndpoints (instantiateRuleEnvironment second abstractRules)
        secondCertificate = some (instantiateTree second source, instantiateTree second target) ∧
      checkSharedDAG (instantiateRuleEnvironment second abstractRules) secondCertificate = true ∧
      firstCertificate.entries.length + 1 = 2 * steps ∧
      secondCertificate.entries.length + 1 = 2 * steps := by
  obtain ⟨firstTrace, secondTrace, countEq⟩ :=
    chain.recode_traces_stepCount_eq first second abstractRules source target
  obtain ⟨firstPrefix, firstRoot, firstAccepted, _firstLength, firstSource, firstTarget⟩ :=
    firstTrace.sharedDAG_checked
  obtain ⟨secondPrefix, secondRoot, secondAccepted, _secondLength,
    secondSource, secondTarget⟩ := secondTrace.sharedDAG_checked
  let firstCertificate : SharedDAGCertificate := ⟨firstTrace.toSharedDAGEntries⟩
  let secondCertificate : SharedDAGCertificate := ⟨secondTrace.toSharedDAGEntries⟩
  refine ⟨firstCertificate, secondCertificate, firstTrace.stepCount, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [firstCertificate, checkedSharedDAGEndpoints, firstAccepted,
      firstSource, firstTarget]
  · simp [firstCertificate, checkSharedDAG, firstAccepted]
  · simp [secondCertificate, checkedSharedDAGEndpoints, secondAccepted,
      secondSource, secondTarget]
  · simp [secondCertificate, checkSharedDAG, secondAccepted]
  · simpa [firstCertificate] using firstTrace.toSharedDAGEntries_length
  · calc
      secondCertificate.entries.length + 1 = 2 * secondTrace.stepCount := by
        simpa [secondCertificate] using secondTrace.toSharedDAGEntries_length
      _ = 2 * firstTrace.stepCount := by rw [countEq]

/-- A single-environment checked chain therefore proves semantic expansion
under both realizations of the same abstract rule environment. -/
theorem expands_parameters_environment_chain_cross_instantiations
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : ParameterizedExpansionChainInEnvironment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target) :
    Expands (instantiateRuleEnvironment first abstractRules)
        (instantiateTree first source) (instantiateTree first target) ∧
      Expands (instantiateRuleEnvironment second abstractRules)
        (instantiateTree second source) (instantiateTree second target) := by
  exact ⟨expands_parameters_finite_chain_in_environment first
      (instantiateRuleEnvironment first abstractRules) parameters body source target chain,
    expands_parameters_finite_chain_in_environment second
      (instantiateRuleEnvironment second abstractRules) parameters body source target
      (chain.recode first second abstractRules parameters body source target)⟩

/-- A finite chain of invocations of one binder-free parameterized rule.
Every link supplies the abstract matcher result, ordinary-dispatch condition,
and concrete fuel bound; `joins` is the abstract boundary equality required
to compose adjacent semantic steps. -/
inductive ParameterizedExpansionChain (code : BindingCode)
    (parameters : List AbstractTree) (body : AbstractTree) :
    AbstractTree → AbstractTree → Prop where
  | one (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (fuel : Nat)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
      (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
      ParameterizedExpansionChain code parameters body
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body)
  | append {source middle : AbstractTree}
      (priorChain : ParameterizedExpansionChain code parameters body source middle)
      (arguments : List AbstractTree) (holes : List (String × AbstractTree))
      (fuel : Nat)
      (matched : abstractHoleEntries parameters arguments = some holes)
      (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
      (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel)
      (joins : middle = abstractParameterizedMacroInput arguments) :
      ParameterizedExpansionChain code parameters body source
        (copyAbstractOutputWithHoles 0 holes body)

/-- Recode a finite chain for another token realization. Matcher results are
abstract, while the copier guard and fuel evidence are invariant under
`BindingCode` by the preceding structural lemmas. -/
theorem ParameterizedExpansionChain.recode (first second : BindingCode)
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : ParameterizedExpansionChain first parameters body source target) :
    ParameterizedExpansionChain second parameters body source target := by
  induction chain with
  | one arguments holes fuel matched safe fuelEnough =>
      exact .one arguments holes fuel matched
        ((neutralCopyTreeSafe_instantiate_code_iff first second ["m"] body).mp safe)
        (by rw [← referenceTreeFuel_instantiate_code_eq first second body]; exact fuelEnough)
  | @append source middle priorChain arguments holes fuel matched safe fuelEnough joins ih =>
      exact .append ih arguments holes fuel matched
        ((neutralCopyTreeSafe_instantiate_code_iff first second ["m"] body).mp safe)
        (by rw [← referenceTreeFuel_instantiate_code_eq first second body]; exact fuelEnough)
        joins

/- Convert a finite one-rule parameterized chain into one abstract proof
template. Since the chain is a proposition, this states existence instead of
eliminating its proof into template data. -/
theorem ParameterizedExpansionChain.exists_template_endpoints
    (first second : BindingCode) (parameters : List AbstractTree)
    (body source target : AbstractTree)
    (chain : ParameterizedExpansionChain first parameters body source target) :
    ∃ template : DerivationTemplate,
      templateSource first template = instantiateTree first source ∧
        templateTarget first template = instantiateTree first target ∧
        templateSource second template = instantiateTree second source ∧
        templateTarget second template = instantiateTree second target := by
  induction chain with
  | one arguments holes fuel _matched _safe _fuelEnough =>
      exact ⟨.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body), rfl, rfl, rfl, rfl⟩
  | @append source middle _prior _arguments _holes fuel _matched _safe _fuelEnough _joins ih =>
      obtain ⟨template, firstSourceEq, _firstMiddleEq,
        secondSourceEq, _secondMiddleEq⟩ := ih
      refine ⟨.trans template
        (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
          (abstractParameterizedMacroInput _arguments)
          (copyAbstractOutputWithHoles 0 _holes body)), ?_, ?_, ?_, ?_⟩
      · exact firstSourceEq
      · rfl
      · exact secondSourceEq
      · rfl

theorem ParameterizedExpansionChain.checkTemplate_step
    (code : BindingCode) (parameters arguments : List AbstractTree)
    (holes : List (String × AbstractTree)) (body : AbstractTree) (fuel : Nat)
    (matched : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe ["m"] (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    ExpansionCertificate.checkStep
      (instantiateRuleEnvironment code
        [(0, abstractParameterizedMacroRule parameters body)])
      0 fuel 9 9 (instantiateTree code (abstractParameterizedMacroRule parameters body))
      (instantiateTree code (abstractParameterizedMacroInput arguments))
      (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) = true := by
  have selected : (0, instantiateTree code (abstractParameterizedMacroRule parameters body)) ∈
      instantiateRuleEnvironment code
        [(0, abstractParameterizedMacroRule parameters body)] := by
    simp [instantiateRuleEnvironment]
  have macroNamesEq : macroNames
      (instantiateRuleEnvironment code
        [(0, abstractParameterizedMacroRule parameters body)]) = ["m"] := by
    change [(instantiateAtom code abstractLiteralMacroHead).name] = ["m"]
    simp [abstractLiteralMacroHead, instantiateAtom]
  have safe' : NeutralCopyTreeSafe
      (macroNames (instantiateRuleEnvironment code
        [(0, abstractParameterizedMacroRule parameters body)]))
      (instantiateTree code body) := by
    simpa [macroNamesEq] using safe
  exact checkStep_parameters_tree_instantiation_in_environment code
    (instantiateRuleEnvironment code
      [(0, abstractParameterizedMacroRule parameters body)])
    parameters arguments holes body fuel selected matched safe' fuelEnough

theorem checkTemplate_step_in_abstract_environment
    (code : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (parameters arguments : List AbstractTree) (holes : List (String × AbstractTree))
    (body : AbstractTree) (fuel : Nat)
    (selected : (0, instantiateTree code
      (abstractParameterizedMacroRule parameters body)) ∈
        instantiateRuleEnvironment code abstractRules)
    (matched : abstractHoleEntries parameters arguments = some holes)
    (safe : NeutralCopyTreeSafe
      (macroNames (instantiateRuleEnvironment code abstractRules))
      (instantiateTree code body))
    (fuelEnough : referenceTreeFuel (instantiateTree code body) ≤ fuel) :
    checkTemplate abstractRules code
      (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body)) = true := by
  have accepted := checkStep_parameters_tree_instantiation_in_environment code
    (instantiateRuleEnvironment code abstractRules) parameters arguments holes body fuel
    selected matched safe fuelEnough
  simpa [checkTemplate, checkTemplateDirect] using accepted

/-- One abstract template witnesses both endpoints and checker acceptance
for a finite chain of parameterized invocations in two token realizations.
The chain is restricted to the binder-free, ordinary-dispatch-safe copier
slice represented by `ParameterizedExpansionChain`. -/
theorem ParameterizedExpansionChain.exists_shared_checked_template
    (first second : BindingCode) (parameters : List AbstractTree)
    (body source target : AbstractTree)
    (chain : ParameterizedExpansionChain first parameters body source target) :
    ∃ template : DerivationTemplate,
      templateSource first template = instantiateTree first source ∧
        templateTarget first template = instantiateTree first target ∧
        checkTemplate [(0, abstractParameterizedMacroRule parameters body)]
          first template = true ∧
        templateSource second template = instantiateTree second source ∧
        templateTarget second template = instantiateTree second target ∧
        checkTemplate [(0, abstractParameterizedMacroRule parameters body)]
          second template = true := by
  induction chain with
  | one arguments holes fuel matched safe fuelEnough =>
      have secondSafe : NeutralCopyTreeSafe ["m"] (instantiateTree second body) :=
        (neutralCopyTreeSafe_instantiate_code_iff first second ["m"] body).mp safe
      have firstAccepted := ParameterizedExpansionChain.checkTemplate_step
        first parameters arguments holes body fuel matched safe fuelEnough
      have secondAccepted := ParameterizedExpansionChain.checkTemplate_step
        second parameters arguments holes body fuel matched secondSafe
          (by rw [← referenceTreeFuel_instantiate_code_eq first second body]; exact fuelEnough)
      refine ⟨.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body), rfl, rfl, ?_, rfl, rfl, ?_⟩
      · simpa [checkTemplate, checkTemplateDirect] using firstAccepted
      · simpa [checkTemplate, checkTemplateDirect] using secondAccepted
  | @append source middle prior arguments holes fuel matched safe fuelEnough joins ih =>
      obtain ⟨template, firstSourceEq, _firstMiddleEq, firstPriorAccepted,
        secondSourceEq, _secondMiddleEq, secondPriorAccepted⟩ := ih
      have secondSafe : NeutralCopyTreeSafe ["m"] (instantiateTree second body) :=
        (neutralCopyTreeSafe_instantiate_code_iff first second ["m"] body).mp safe
      have firstStepAccepted := ParameterizedExpansionChain.checkTemplate_step
        first parameters arguments holes body fuel matched safe fuelEnough
      have secondStepAccepted := ParameterizedExpansionChain.checkTemplate_step
        second parameters arguments holes body fuel matched secondSafe
          (by rw [← referenceTreeFuel_instantiate_code_eq first second body]; exact fuelEnough)
      have firstBoundary : templateTarget first template = templateSource first
          (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
            (abstractParameterizedMacroInput arguments)
            (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [_firstMiddleEq, joins]
        rfl
      have secondBoundary : templateTarget second template = templateSource second
          (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
            (abstractParameterizedMacroInput arguments)
            (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [_secondMiddleEq, joins]
        rfl
      refine ⟨.trans template
        (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
          (abstractParameterizedMacroInput arguments)
          (copyAbstractOutputWithHoles 0 holes body)), firstSourceEq, rfl, ?_,
        secondSourceEq, rfl, ?_⟩
      · have firstPriorDirect : checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] first template = true := by
          simpa [checkTemplate] using firstPriorAccepted
        have firstStepDirect : checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] first
            (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) = true := by
          simpa [checkTemplate, checkTemplateDirect] using firstStepAccepted
        change (checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] first template &&
          checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] first
            (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) &&
          decide (templateTarget first template = templateSource first
            (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)))) = true
        rw [firstPriorDirect, firstStepDirect, firstBoundary]
        simp
      · have secondPriorDirect : checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] second template = true := by
          simpa [checkTemplate] using secondPriorAccepted
        have secondStepDirect : checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] second
            (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) = true := by
          simpa [checkTemplate, checkTemplateDirect] using secondStepAccepted
        change (checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] second template &&
          checkTemplateDirect
            [(0, abstractParameterizedMacroRule parameters body)] second
            (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) &&
          decide (templateTarget second template = templateSource second
            (.macroStep 0 fuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)))) = true
        rw [secondPriorDirect, secondStepDirect, secondBoundary]
        simp

/-- Generalize the shared-template result to two explicitly paired concrete
rule environments. The environment equalities are the compatibility premise:
each side's complete dispatch set must be the realization of the same
abstract rule list. The paired chain then supplies per-side selection, safety,
and fuel evidence at every step. -/
theorem PairedParameterizedExpansionChain.exists_shared_checked_template
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (aligned : FuelAlignedPairedParameterizedExpansionChain first second
      firstRules secondRules parameters body source target)
    (firstRulesAgree : firstRules = instantiateRuleEnvironment first abstractRules)
    (secondRulesAgree : secondRules = instantiateRuleEnvironment second abstractRules) :
    ∃ template : DerivationTemplate,
      templateSource first template = instantiateTree first source ∧
        templateTarget first template = instantiateTree first target ∧
        checkTemplate abstractRules first template = true ∧
        templateSource second template = instantiateTree second source ∧
        templateTarget second template = instantiateTree second target ∧
        checkTemplate abstractRules second template = true := by
  induction aligned with
  | one arguments holes firstFuel secondFuel firstSelected secondSelected matched
      firstSafe secondSafe firstFuelEnough secondFuelEnough sameFuel =>
      have fuelEq : firstFuel = secondFuel := sameFuel
      subst secondFuel
      have firstSelected' : (0, instantiateTree first
          (abstractParameterizedMacroRule parameters body)) ∈
            instantiateRuleEnvironment first abstractRules := by
        rw [← firstRulesAgree]
        exact firstSelected
      have secondSelected' : (0, instantiateTree second
          (abstractParameterizedMacroRule parameters body)) ∈
            instantiateRuleEnvironment second abstractRules := by
        rw [← secondRulesAgree]
        exact secondSelected
      have firstSafe' : NeutralCopyTreeSafe
          (macroNames (instantiateRuleEnvironment first abstractRules))
          (instantiateTree first body) := by
        simpa [firstRulesAgree] using firstSafe
      have secondSafe' : NeutralCopyTreeSafe
          (macroNames (instantiateRuleEnvironment second abstractRules))
          (instantiateTree second body) := by
        simpa [secondRulesAgree] using secondSafe
      have firstAccepted := checkTemplate_step_in_abstract_environment first
        abstractRules parameters arguments holes body firstFuel firstSelected'
        matched firstSafe' firstFuelEnough
      have secondAccepted := checkTemplate_step_in_abstract_environment second
        abstractRules parameters arguments holes body firstFuel secondSelected'
        matched secondSafe' secondFuelEnough
      refine ⟨.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
        (abstractParameterizedMacroInput arguments)
        (copyAbstractOutputWithHoles 0 holes body), rfl, rfl, ?_, rfl, rfl, ?_⟩
      · exact firstAccepted
      · exact secondAccepted
  | @append source middle prior _priorFuelAligned arguments holes firstFuel secondFuel
      firstSelected secondSelected matched firstSafe secondSafe firstFuelEnough
      secondFuelEnough sameFuel joins ih =>
      have fuelEq : firstFuel = secondFuel := sameFuel
      subst secondFuel
      obtain ⟨template, firstSourceEq, _firstMiddleEq, firstPriorAccepted,
        secondSourceEq, _secondMiddleEq, secondPriorAccepted⟩ := ih
      have firstSelected' : (0, instantiateTree first
          (abstractParameterizedMacroRule parameters body)) ∈
            instantiateRuleEnvironment first abstractRules := by
        rw [← firstRulesAgree]
        exact firstSelected
      have secondSelected' : (0, instantiateTree second
          (abstractParameterizedMacroRule parameters body)) ∈
            instantiateRuleEnvironment second abstractRules := by
        rw [← secondRulesAgree]
        exact secondSelected
      have firstSafe' : NeutralCopyTreeSafe
          (macroNames (instantiateRuleEnvironment first abstractRules))
          (instantiateTree first body) := by
        simpa [firstRulesAgree] using firstSafe
      have secondSafe' : NeutralCopyTreeSafe
          (macroNames (instantiateRuleEnvironment second abstractRules))
          (instantiateTree second body) := by
        simpa [secondRulesAgree] using secondSafe
      have firstStepAccepted := checkTemplate_step_in_abstract_environment first
        abstractRules parameters arguments holes body firstFuel firstSelected'
        matched firstSafe' firstFuelEnough
      have secondStepAccepted := checkTemplate_step_in_abstract_environment second
        abstractRules parameters arguments holes body firstFuel secondSelected'
        matched secondSafe' secondFuelEnough
      have firstBoundary : templateTarget first template = templateSource first
          (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
            (abstractParameterizedMacroInput arguments)
            (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [_firstMiddleEq, joins]
        rfl
      have secondBoundary : templateTarget second template = templateSource second
          (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
            (abstractParameterizedMacroInput arguments)
            (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [_secondMiddleEq, joins]
        rfl
      refine ⟨.trans template
        (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
          (abstractParameterizedMacroInput arguments)
          (copyAbstractOutputWithHoles 0 holes body)), firstSourceEq, rfl, ?_,
        secondSourceEq, rfl, ?_⟩
      · have firstPriorDirect : checkTemplateDirect abstractRules first template = true := by
          simpa [checkTemplate] using firstPriorAccepted
        have firstStepDirect : checkTemplateDirect abstractRules first
            (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) = true := by
          simpa [checkTemplate] using firstStepAccepted
        change (checkTemplateDirect abstractRules first template &&
          checkTemplateDirect abstractRules first
            (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) &&
          decide (templateTarget first template = templateSource first
            (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)))) = true
        rw [firstPriorDirect, firstStepDirect, firstBoundary]
        simp
      · have secondPriorDirect : checkTemplateDirect abstractRules second template = true := by
          simpa [checkTemplate] using secondPriorAccepted
        have secondStepDirect : checkTemplateDirect abstractRules second
            (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) = true := by
          simpa [checkTemplate] using secondStepAccepted
        change (checkTemplateDirect abstractRules second template &&
          checkTemplateDirect abstractRules second
            (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)) &&
          decide (templateTarget second template = templateSource second
            (.macroStep 0 firstFuel 9 9 (abstractParameterizedMacroRule parameters body)
              (abstractParameterizedMacroInput arguments)
              (copyAbstractOutputWithHoles 0 holes body)))) = true
        rw [secondPriorDirect, secondStepDirect, secondBoundary]
        simp

theorem PairedParameterizedExpansionChain.exists_shared_checked_template_sound
    (first second : BindingCode) (firstRules secondRules : List (Nat × Tree))
    (abstractRules : List (Nat × AbstractTree))
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (aligned : FuelAlignedPairedParameterizedExpansionChain first second
      firstRules secondRules parameters body source target)
    (firstRulesAgree : firstRules = instantiateRuleEnvironment first abstractRules)
    (secondRulesAgree : secondRules = instantiateRuleEnvironment second abstractRules) :
    ∃ template : DerivationTemplate,
      checkTemplate abstractRules first template = true ∧
        checkTemplate abstractRules second template = true ∧
        Expands firstRules (instantiateTree first source) (instantiateTree first target) ∧
        Expands secondRules (instantiateTree second source) (instantiateTree second target) := by
  obtain ⟨template, firstSource, firstTarget, firstAccepted,
      secondSource, secondTarget, secondAccepted⟩ :=
    PairedParameterizedExpansionChain.exists_shared_checked_template first second
      firstRules secondRules abstractRules parameters body source target aligned
      firstRulesAgree secondRulesAgree
  have firstSemantic : Expands firstRules
      (instantiateTree first source) (instantiateTree first target) := by
    have checkedSemantic := checkTemplate_sound abstractRules first template firstAccepted
    rw [firstSource, firstTarget] at checkedSemantic
    simpa [firstRulesAgree] using checkedSemantic
  have secondSemantic : Expands secondRules
      (instantiateTree second source) (instantiateTree second target) := by
    have checkedSemantic := checkTemplate_sound abstractRules second template secondAccepted
    rw [secondSource, secondTarget] at checkedSemantic
    simpa [secondRulesAgree] using checkedSemantic
  exact ⟨template, firstAccepted, secondAccepted, firstSemantic, secondSemantic⟩

/-- Every finite abstract chain above realizes as an actual finite expansion
derivation under the same binding code. The proof reuses the production
checker-to-`Expands` result at each link and composes only at the recorded
abstract endpoint equalities. -/
theorem expands_parameters_finite_chain (code : BindingCode)
    (parameters : List AbstractTree) (body source target : AbstractTree)
    (chain : ParameterizedExpansionChain code parameters body source target) :
    Expands
      [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
      (instantiateTree code source) (instantiateTree code target) := by
  induction chain with
  | one arguments holes fuel matched safe fuelEnough =>
      exact expands_parameters_tree_instantiation code parameters arguments holes
        body fuel matched safe fuelEnough
  | @append source middle priorChain arguments holes fuel matched safe fuelEnough joins ih =>
      have lastStep := expands_parameters_tree_instantiation code parameters
        arguments holes body fuel matched safe fuelEnough
      have alignedLast : Expands
          [(0, instantiateTree code (abstractParameterizedMacroRule parameters body))]
          (instantiateTree code middle)
          (instantiateTree code (copyAbstractOutputWithHoles 0 holes body)) := by
        rw [joins]
        exact lastStep
      exact Expands.trans ih alignedLast

/-- A checked abstract chain can be realized under either of two binding
codes. This is the finite-chain reuse theorem across identity environments:
the concrete trees may differ in tokens, but rule dispatch, ordinary-copy
safety, and the required fuel remain valid in both realizations. -/
theorem expands_parameters_finite_chain_cross_instantiations
    (first second : BindingCode) (parameters : List AbstractTree)
    (body source target : AbstractTree)
    (chain : ParameterizedExpansionChain first parameters body source target) :
    Expands
        [(0, instantiateTree first (abstractParameterizedMacroRule parameters body))]
        (instantiateTree first source) (instantiateTree first target) ∧
      Expands
        [(0, instantiateTree second (abstractParameterizedMacroRule parameters body))]
        (instantiateTree second source) (instantiateTree second target) := by
  exact ⟨expands_parameters_finite_chain first parameters body source target chain,
    expands_parameters_finite_chain second parameters body source target
      (chain.recode first second parameters body source target)⟩

end NLisp.ProofSharing
