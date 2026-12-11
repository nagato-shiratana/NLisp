import NLisp.ProofSharing.GeneratedBinderFamily
import NLisp.ProofSharing.Instantiation

/-! # Parametric terminating duplication with fresh binders

This is the generated-binder strengthening of `TerminatingFamily`: each
depth-zero macro invocation emits one typed lambda binder.  The binary rules
duplicate the next lower-level macro call, and the expansion proof threads
the C copier's fresh counter left-to-right.  The concrete-endpoint DAG size
limitation from `TerminatingFamily` still applies; this file proves actual
finite expansion and distinct generated identities, not compact sharing.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ExpansionCertificate

private def generatedBaseTemplate : Tree :=
  .list [.atom ⟨"lambda", none, 2⟩,
    .list [.list [.atom ⟨"x", none, 3⟩, .atom ⟨"Int", none, 4⟩]],
    .atom ⟨"Int", none, 5⟩, .atom ⟨"x", none, 3⟩]

def generatedLevelName (level : Nat) : String :=
  String.mk ('m' :: List.replicate level 'x')

def generatedLevelHead (level : Nat) : Atom :=
  ⟨generatedLevelName level, none, 100 + level⟩

def generatedLevelCallTemplate (level : Nat) : Tree :=
  .list [.atom (generatedLevelHead level)]

def generatedLevelCall (level : Nat) : Tree :=
  .list [.atom {generatedLevelHead level with origin := some 0}]

def generatedBinderTokenAt (fresh position : Nat) : Nat :=
  3 * (fresh + position + 1) + 2

def generatedBinderNameAt (fresh position : Nat) : String :=
  "#%nlisp" ++ toString (fresh + position + 1)

def generatedBaseOutput (fresh : Nat) : Tree :=
  let generatedName := generatedBinderNameAt fresh 0
  let generatedToken := 3 * (fresh + 1) + 2
  .list [.atom ⟨"lambda", none, 2⟩,
    .list [.list [.atom ⟨generatedName, none, generatedToken⟩,
      .atom ⟨"Int", none, 4⟩]],
    .atom ⟨"Int", none, 5⟩,
    .atom ⟨generatedName, none, generatedToken⟩]

def generatedLevelRule (level : Nat) : Tree :=
  .list [.list [.atom (generatedLevelHead level)],
    .atom (generatedLevelHead level), .atom (generatedLevelHead level),
    match level with
    | 0 => generatedBaseTemplate
    | n + 1 => .list [generatedLevelCallTemplate n,
        generatedLevelCallTemplate n]]

def generatedRulesThrough : Nat → List (Nat × Tree)
  | 0 => [(0, generatedLevelRule 0)]
  | depth + 1 => generatedRulesThrough depth ++ [(0, generatedLevelRule (depth + 1))]

theorem generatedRulesThrough_length (depth : Nat) :
    (generatedRulesThrough depth).length = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [generatedRulesThrough, ih]

def generatedLevelOutput (level fresh : Nat) : Tree :=
  match level with
  | 0 => generatedBaseOutput fresh
  | n + 1 => .list [generatedLevelCall n, generatedLevelCall n]

def generatedExpansionTree : Nat → Nat → Tree
  | 0, fresh => generatedBaseOutput fresh
  | depth + 1, fresh =>
      .list [generatedExpansionTree depth fresh,
        generatedExpansionTree depth (fresh + 2 ^ depth)]

theorem generatedLevelName_not_lambda (level : Nat) :
    generatedLevelName level ≠ "lambda" := by
  intro equal
  have heads := congrArg (fun name : String => name.toList.head?) equal
  simp [generatedLevelName, String.toList] at heads

def generatedExpansionCount (depth : Nat) : Nat := 2 ^ depth

private theorem generated_mem_append_left {α : Type} (left right : List α)
    {item : α} (member : item ∈ left) : item ∈ left ++ right := by
  induction left with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | rest
      · exact Or.inl same
      · exact Or.inr (ih rest)

private theorem generated_mem_append_right {α : Type} (left right : List α)
    {item : α} (member : item ∈ right) : item ∈ left ++ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons]
      exact Or.inr ih

private theorem generated_mem_append_iff {α : Type} (left right : List α) (item : α) :
    item ∈ left ++ right ↔ item ∈ left ∨ item ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [List.cons_append, List.mem_cons, ih, or_assoc]

theorem generatedRules_rule_mem (depth level : Nat) (within : level ≤ depth) :
    (0, generatedLevelRule level) ∈ generatedRulesThrough depth := by
  induction depth with
  | zero =>
      have : level = 0 := by omega
      subst level
      simp [generatedRulesThrough]
  | succ depth ih =>
      by_cases same : level = depth + 1
      · subst level
        apply generated_mem_append_right
        simp
      · have lower : level ≤ depth := by omega
        exact generated_mem_append_left _ _ (ih lower)

private theorem generated_mem_filterMap_of_mem {α : Type} {β : Type}
    (f : α → Option β) : ∀ {xs : List α} {item : α} {value : β},
    item ∈ xs → f item = some value → value ∈ xs.filterMap f := by
  intro xs
  induction xs with
  | nil => intro item value member _; simp at member
  | cons head tail ih =>
      intro item value member mapped
      rcases List.mem_cons.mp member with same | inTail
      · subst item
        cases selected : f head with
        | none => simp [selected] at mapped
        | some selectedValue =>
            have sameValue : selectedValue = value :=
              Option.some.inj (selected.symm.trans mapped)
            subst value
            simp [List.filterMap, selected]
      · cases selected : f head with
        | none => simpa [List.filterMap, selected] using ih inTail mapped
        | some selectedValue =>
            simp only [List.filterMap, selected, List.mem_cons]
            exact Or.inr (ih inTail mapped)

private theorem generated_filterMap_append {α : Type} {β : Type}
    (f : α → Option β) (left right : List α) :
    List.filterMap f (left ++ right) = List.filterMap f left ++ List.filterMap f right := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
      cases h : f head <;> simp [List.filterMap, h, ih]

private theorem generated_elem_eq_decide_mem {α : Type} [BEq α] [LawfulBEq α]
    (item : α) (items : List α) : List.elem item items = decide (item ∈ items) := by
  cases h : List.elem item items with
  | false =>
      have notMem : item ∉ items := by
        intro member
        have elemTrue := List.elem_eq_true_of_mem member
        rw [h] at elemTrue
        contradiction
      simp [h, notMem]
  | true =>
      have member := List.mem_of_elem_eq_true h
      simp [h, member]

private theorem generated_elem_false_of_not_mem {α : Type} [BEq α] [LawfulBEq α]
    (item : α) : ∀ {items : List α}, item ∉ items → List.elem item items = false := by
  intro items
  induction items with
  | nil => intro _; rfl
  | cons head tail ih =>
      intro notMem
      apply Bool.eq_false_iff.mpr
      intro isTrue
      exact notMem (List.mem_of_elem_eq_true isTrue)

private theorem generatedMacroName_mem (depth level : Nat) (within : level ≤ depth) :
    generatedLevelName level ∈ CMacroCopy.macroNames (generatedRulesThrough depth) := by
  unfold CMacroCopy.macroNames
  apply generated_mem_filterMap_of_mem
    (fun (_, rule) => match rule with
      | .list [.list (.atom head :: _), _, _, _] => some head.name
      | _ => none)
    (generatedRules_rule_mem depth level within)
  cases level <;> rfl

private theorem generatedMacroNames_lambda_not_macro (depth : Nat) :
    (CMacroCopy.macroNames (generatedRulesThrough depth)).contains "lambda" = false := by
  induction depth with
  | zero =>
      change List.elem "lambda" [generatedLevelName 0] = false
      apply generated_elem_false_of_not_mem
      intro member
      have same : "lambda" = generatedLevelName 0 := by simpa using member
      exact generatedLevelName_not_lambda 0 same.symm
  | succ depth ih =>
      rw [show CMacroCopy.macroNames (generatedRulesThrough (depth + 1)) =
          CMacroCopy.macroNames (generatedRulesThrough depth) ++
            [generatedLevelName (depth + 1)] by
        change List.filterMap (fun (_, rule) => match rule with
            | .list [.list (.atom head :: _), _, _, _] => some head.name
            | _ => none)
          (generatedRulesThrough depth ++ [(0, generatedLevelRule (depth + 1))]) = _
        rw [generated_filterMap_append]
        change _ ++ [generatedLevelName (depth + 1)] = _ ++
          [generatedLevelName (depth + 1)]
        rfl]
      change List.elem "lambda"
        (CMacroCopy.macroNames (generatedRulesThrough depth) ++
          [generatedLevelName (depth + 1)]) = false
      apply generated_elem_false_of_not_mem
      intro member
      rcases (generated_mem_append_iff _ _ _).mp member with left | right
      · have isTrue := List.elem_eq_true_of_mem left
        change List.elem "lambda" (CMacroCopy.macroNames
          (generatedRulesThrough depth)) = false at ih
        rw [ih] at isTrue
        contradiction
      · have same : "lambda" = generatedLevelName (depth + 1) := by simpa using right
        exact generatedLevelName_not_lambda (depth + 1) same.symm

private theorem generated_copyMany_empty (macros : List String) (fuel origin fresh : Nat)
    (holes : Holes) (renames : Renames) :
    CMacroCopy.copyManyWithMacros macros (fuel + 1) origin holes renames fresh [] =
      some ([], fresh) := by
  rfl

private theorem generatedCopyCall (depth level : Nat) (within : level ≤ depth)
    (fuel fresh : Nat) :
    CMacroCopy.copyWithMacros (CMacroCopy.macroNames (generatedRulesThrough depth))
      (fuel + 2) 0 [] [] fresh (generatedLevelCallTemplate level) =
      some (generatedLevelCall level, fresh) := by
  apply CMacroCopy.copyWithMacros_preserves_root_macro_call
    (macros := CMacroCopy.macroNames (generatedRulesThrough depth))
    (fuel := fuel + 1) (origin := 0) (holes := []) (renames := []) (fresh := fresh)
    (final := fresh) (head := generatedLevelHead level) (arguments := [])
    (copiedArguments := [])
  · unfold List.contains
    exact List.elem_eq_true_of_mem (generatedMacroName_mem depth level within)
  · rfl
  · exact generated_copyMany_empty _ fuel 0 fresh [] []

private theorem generatedBaseCopied (depth fresh : Nat) :
    CMacroCopy.copyWithMacros (CMacroCopy.macroNames (generatedRulesThrough depth))
      5 0 [] [] fresh generatedBaseTemplate =
      some (generatedBaseOutput fresh, fresh + 1) := by
  let macros := CMacroCopy.macroNames (generatedRulesThrough depth)
  have notMacro := generatedMacroNames_lambda_not_macro depth
  change (CMacroCopy.operations macros 5).copy 0 [] [] fresh generatedBaseTemplate =
    some (generatedBaseOutput fresh, fresh + 1)
  let generatedName := "#%nlisp" ++ toString (fresh + 1)
  let generatedAtom : Atom := ⟨generatedName, none, 3 * (fresh + 1) + 2⟩
  have xIdentifier : Lexical.identifier "x" = true := by decide
  have binderCopy : CMacroCopy.binder [] [] fresh (.atom ⟨"x", none, 3⟩) =
      some (.atom generatedAtom, [("x", generatedAtom)], fresh + 1) := by
    simp [CMacroCopy.binder, CMacroCopy.lookup, generatedAtom, generatedName,
      xIdentifier]
  have parameterCopy : (CMacroCopy.operations macros 4).copyParameters [] [] fresh
      [.list [.atom ⟨"x", none, 3⟩, .atom ⟨"Int", none, 4⟩]] =
      some ([.list [.atom generatedAtom, .atom ⟨"Int", none, 4⟩]],
        [("x", generatedAtom)], fresh + 1) := by
    rw [CMacroCopy.operations]
    simp only [binderCopy]
    rfl
  have bodyCopy : (CMacroCopy.operations macros 4).copy 0 [] [("x", generatedAtom)]
      (fresh + 1) (.atom ⟨"x", none, 3⟩) = some (.atom generatedAtom, fresh + 1) := by
    rw [CMacroCopy.operations]
    simp only [CMacroCopy.lookup, generatedAtom]
  have parsedNames : CMacroCopy.parameterNames
      [.list [.atom ⟨"x", none, 3⟩, .atom ⟨"Int", none, 4⟩]] = some ["x"] := by
    rfl
  have distinctNames : Lexical.distinctNames ["x"] = true := by decide
  rw [CMacroCopy.operations]
  simp [generatedBaseTemplate, CMacroCopy.named, notMacro, parameterCopy, bodyCopy,
    parsedNames, distinctNames, generatedBaseOutput, generatedName, generatedAtom,
    generatedBinderNameAt]

theorem generatedLevelStep_accepted (depth level : Nat) (within : level ≤ depth)
    (fresh : Nat) :
    ExpansionCertificate.checkStep (generatedRulesThrough depth) 0 5 fresh
      (if level = 0 then fresh + 1 else fresh) (generatedLevelRule level)
      (generatedLevelCall level) (generatedLevelOutput level fresh) = true := by
  cases level with
  | zero =>
      have member := generatedRules_rule_mem depth 0 (by omega)
      have matched : CExpansion.matchRule (generatedLevelRule 0)
          (generatedLevelCall 0) = some ([], generatedBaseTemplate) := by
        simp [CExpansion.matchRule, generatedLevelRule, generatedBaseTemplate,
          generatedLevelHead, generatedLevelCall, generatedLevelName,
          CExpansion.holeEntries]
      have copied := generatedBaseCopied depth fresh
      simp [ExpansionCertificate.checkStep, matched, member, copied,
        generatedLevelOutput]

  | succ level =>
      have member := generatedRules_rule_mem depth (level + 1) (by omega)
      have withinLower : level ≤ depth := by omega
      have copyFirst := generatedCopyCall depth level withinLower 1 fresh
      have copySecond := generatedCopyCall depth level withinLower 0 fresh
      have copyTail : CMacroCopy.copyManyWithMacros
          (CMacroCopy.macroNames (generatedRulesThrough depth)) 3 0 [] [] fresh
          [generatedLevelCallTemplate level] =
          some ([generatedLevelCall level], fresh) := by
        exact CMacroCopy.copyManyWithMacros_cons_build_succ
          (CMacroCopy.macroNames (generatedRulesThrough depth)) 2 0 [] [] fresh
          (generatedLevelCallTemplate level) [] (generatedLevelCall level) []
          fresh fresh (by simpa using copySecond)
          (by exact generated_copyMany_empty _ 1 0 fresh [] [])
      have copyPair : CMacroCopy.copyManyWithMacros
          (CMacroCopy.macroNames (generatedRulesThrough depth)) 4 0 [] [] fresh
          [generatedLevelCallTemplate level, generatedLevelCallTemplate level] =
          some ([generatedLevelCall level, generatedLevelCall level], fresh) := by
        exact CMacroCopy.copyManyWithMacros_cons_build_succ
          (CMacroCopy.macroNames (generatedRulesThrough depth)) 3 0 [] [] fresh
          (generatedLevelCallTemplate level) [generatedLevelCallTemplate level]
          (generatedLevelCall level) [generatedLevelCall level] fresh fresh
          (by simpa using copyFirst) copyTail
      have copyBody : CMacroCopy.copyWithMacros
          (CMacroCopy.macroNames (generatedRulesThrough depth)) 5 0 [] [] fresh
          (.list [generatedLevelCallTemplate level, generatedLevelCallTemplate level]) =
          some (.list [generatedLevelCall level, generatedLevelCall level], fresh) := by
        rw [show CMacroCopy.copyWithMacros
            (CMacroCopy.macroNames (generatedRulesThrough depth)) 5 0 [] [] fresh
            (.list [generatedLevelCallTemplate level, generatedLevelCallTemplate level]) =
            (CMacroCopy.operations
              (CMacroCopy.macroNames (generatedRulesThrough depth)) 5).copy
              0 [] [] fresh
              (.list [generatedLevelCallTemplate level, generatedLevelCallTemplate level])
            by rfl]
        have headSafe : CMacroCopy.counterNeutralListHead
            (CMacroCopy.macroNames (generatedRulesThrough depth))
            [generatedLevelCallTemplate level, generatedLevelCallTemplate level] = true := rfl
        rw [CMacroCopy.copyNeutralList_uses_copyMany _ 4 0 [] [] fresh _ headSafe]
        have copyPair' : (CMacroCopy.operations
            (CMacroCopy.macroNames (generatedRulesThrough depth)) 4).copyMany
            0 [] [] fresh [generatedLevelCallTemplate level,
              generatedLevelCallTemplate level] =
            some ([generatedLevelCall level, generatedLevelCall level], fresh) := by
          simpa [CMacroCopy.copyManyWithMacros] using copyPair
        rw [copyPair']
        rfl
      have matched : CExpansion.matchRule (generatedLevelRule (level + 1))
          (generatedLevelCall (level + 1)) =
            some ([], .list [generatedLevelCallTemplate level,
              generatedLevelCallTemplate level]) := by
        simp [CExpansion.matchRule, generatedLevelRule, generatedLevelHead,
          generatedLevelCall, generatedLevelName, CExpansion.holeEntries]
      simp [ExpansionCertificate.checkStep, matched, member, copyBody,
        generatedLevelOutput]

theorem generatedBaseOutput_same_abstract_shape (fresh : Nat) :
    abstractGeneratedLambda (generatedBaseOutput fresh) =
      abstractGeneratedLambda (generatedBaseOutput 0) := by
  simp [abstractGeneratedLambda, generatedBaseOutput]

theorem generatedBaseStep_reuses_abstract_output (firstFresh secondFresh : Nat) :
    ExpansionCertificate.checkStep (generatedRulesThrough 0) 0 5 firstFresh
      (firstFresh + 1) (generatedLevelRule 0) (generatedLevelCall 0)
      (generatedLevelOutput 0 firstFresh) = true ∧
    ExpansionCertificate.checkStep (generatedRulesThrough 0) 0 5 secondFresh
      (secondFresh + 1) (generatedLevelRule 0) (generatedLevelCall 0)
      (generatedLevelOutput 0 secondFresh) = true ∧
    abstractGeneratedLambda (generatedLevelOutput 0 firstFresh) =
      abstractGeneratedLambda (generatedLevelOutput 0 secondFresh) := by
  refine ⟨generatedLevelStep_accepted 0 0 (by omega) firstFresh,
    generatedLevelStep_accepted 0 0 (by omega) secondFresh, ?_⟩
  simp [generatedLevelOutput, generatedBaseOutput_same_abstract_shape]

/-- The base lambda's generated binder boundary as a typed fresh profile.
Its single offset is introduced at the root lexical boundary. -/
def generatedBaseFreshProfile : FreshProfile where
  count := 1
  binders := [⟨0, "#%generated", .integer, []⟩]

theorem generatedBaseFreshProfile_wellFormed :
    generatedBaseFreshProfile.structurallyWellFormedBool = true := by
  simp [generatedBaseFreshProfile, FreshProfile.structurallyWellFormedBool,
    distinctKeys]

/-- The concrete binder emitted by the C copier is exactly the identity
realized for offset zero in the interface instantiation schedule. -/
theorem generatedBaseOutput_binder_token_matches_profile (fresh : Nat) :
    (match generatedBaseOutput fresh with
      | .list [.atom _, .list [.list [.atom binder, _]], _, _] => binder.token
      | _ => 0) = instantiateGeneratedToken fresh 0 := by
  simp [generatedBaseOutput, instantiateGeneratedToken, freshToken]

theorem generatedBaseOutput_binder_name_matches_offset (fresh : Nat) :
    (match generatedBaseOutput fresh with
      | .list [.atom _, .list [.list [.atom binder, _]], _, _] => binder.name
      | _ => "") = generatedBinderNameAt fresh 0 := by
  simp [generatedBaseOutput, generatedBinderNameAt]

/-- A reusable generated-binder base-step shape has independently accepted
production certificates at both fresh bases. The token identities are tied to
the interface offset schedule, while the abstract outputs coincide. -/
theorem generatedBaseStep_crossInstantiation_certificates
    (firstFresh secondFresh : Nat) :
    ∃ firstCertificate secondCertificate : NLisp.ExpansionCertificate.Certificate,
      NLisp.ExpansionCertificate.source firstCertificate = generatedLevelCall 0 ∧
      NLisp.ExpansionCertificate.target firstCertificate = generatedBaseOutput firstFresh ∧
      NLisp.ExpansionCertificate.check (generatedRulesThrough 0) firstCertificate = true ∧
      NLisp.ExpansionCertificate.source secondCertificate = generatedLevelCall 0 ∧
      NLisp.ExpansionCertificate.target secondCertificate = generatedBaseOutput secondFresh ∧
      NLisp.ExpansionCertificate.check (generatedRulesThrough 0) secondCertificate = true ∧
      generatedBaseFreshProfile.structurallyWellFormedBool = true ∧
      (match generatedBaseOutput firstFresh with
        | .list [.atom _, .list [.list [.atom binder, _]], _, _] => binder.token
        | _ => 0) = instantiateGeneratedToken firstFresh 0 ∧
      (match generatedBaseOutput secondFresh with
        | .list [.atom _, .list [.list [.atom binder, _]], _, _] => binder.token
        | _ => 0) = instantiateGeneratedToken secondFresh 0 ∧
      abstractGeneratedLambda (generatedBaseOutput firstFresh) =
        abstractGeneratedLambda (generatedBaseOutput secondFresh) := by
  let firstCertificate : NLisp.ExpansionCertificate.Certificate :=
    .macroStep 0 5 firstFresh (firstFresh + 1) (generatedLevelRule 0)
      (generatedLevelCall 0) (generatedBaseOutput firstFresh)
  let secondCertificate : NLisp.ExpansionCertificate.Certificate :=
    .macroStep 0 5 secondFresh (secondFresh + 1) (generatedLevelRule 0)
      (generatedLevelCall 0) (generatedBaseOutput secondFresh)
  refine ⟨firstCertificate, secondCertificate, rfl, rfl, ?_, rfl, rfl, ?_,
    generatedBaseFreshProfile_wellFormed, ?_, ?_, ?_⟩
  · simpa [firstCertificate, NLisp.ExpansionCertificate.check] using
      generatedLevelStep_accepted 0 0 (by omega) firstFresh
  · simpa [secondCertificate, NLisp.ExpansionCertificate.check] using
      generatedLevelStep_accepted 0 0 (by omega) secondFresh
  · exact generatedBaseOutput_binder_token_matches_profile firstFresh
  · exact generatedBaseOutput_binder_token_matches_profile secondFresh
  · rw [generatedBaseOutput_same_abstract_shape firstFresh,
      generatedBaseOutput_same_abstract_shape secondFresh]

theorem generatedLevelStep_expands (depth level : Nat) (within : level ≤ depth)
    (fresh : Nat) :
    Expands (generatedRulesThrough depth) (generatedLevelCall level)
      (generatedLevelOutput level fresh) := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound
      (generatedLevelStep_accepted depth level within fresh)
  exact .macroStep 0 5 fresh (if level = 0 then fresh + 1 else fresh)
    (generatedLevelRule level) (generatedLevelCall level) template
    (generatedLevelOutput level fresh) holes member matched copied

theorem generatedExpansionTree_expands (depth level fresh : Nat)
    (within : level ≤ depth) :
    Expands (generatedRulesThrough depth) (generatedLevelCall level)
      (generatedExpansionTree level fresh) := by
  induction level generalizing depth fresh with
  | zero =>
      simpa [generatedExpansionTree, generatedLevelOutput] using
        generatedLevelStep_expands depth 0 (by omega) fresh
  | succ level ih =>
      have root := generatedLevelStep_expands depth (level + 1) (by omega) fresh
      have lower : level ≤ depth := by omega
      have left := ih depth fresh lower
      have right := ih depth (fresh + 2 ^ level) lower
      simpa [generatedExpansionTree, generatedLevelOutput] using
        Expands.trans root (.cons left (.cons right (.refl (.list []))))

/-- Build the explicit tree certificate corresponding to the recursively
expanded generated-binder family. The right child starts after the complete
fresh-counter range consumed by the left child. -/
def generatedExpansionTreeCertificate (depth level fresh : Nat) :
    NLisp.ExpansionCertificate.Certificate :=
  match level with
  | 0 => .macroStep 0 5 fresh (fresh + 1) (generatedLevelRule 0)
      (generatedLevelCall 0) (generatedBaseOutput fresh)
  | n + 1 =>
      .trans
        (.macroStep 0 5 fresh fresh (generatedLevelRule (n + 1))
          (generatedLevelCall (n + 1))
          (.list [generatedLevelCall n, generatedLevelCall n]))
        (.trans
          (.congList [] [generatedLevelCall n]
            (generatedExpansionTreeCertificate depth n fresh))
          (.congList [generatedExpansionTree n fresh] []
            (generatedExpansionTreeCertificate depth n (fresh + 2 ^ n))))

theorem generatedExpansionTreeCertificate_endpoints (depth level fresh : Nat) :
    NLisp.ExpansionCertificate.source
        (generatedExpansionTreeCertificate depth level fresh) =
        generatedLevelCall level ∧
      NLisp.ExpansionCertificate.target
        (generatedExpansionTreeCertificate depth level fresh) =
        generatedExpansionTree level fresh := by
  induction level generalizing fresh with
  | zero => exact ⟨rfl, rfl⟩
  | succ level ih =>
      constructor
      · rfl
      · simp [generatedExpansionTreeCertificate, generatedExpansionTree,
          NLisp.ExpansionCertificate.target, ih]

/-- The complete explicit certificate is accepted by the production checker
for every family depth, level within that depth, and fresh base. -/
theorem generatedExpansionTreeCertificate_accepted (depth level fresh : Nat)
    (within : level ≤ depth) :
    NLisp.ExpansionCertificate.check (generatedRulesThrough depth)
      (generatedExpansionTreeCertificate depth level fresh) = true := by
  induction level generalizing depth fresh with
  | zero =>
      simpa [generatedExpansionTreeCertificate, NLisp.ExpansionCertificate.check] using
        generatedLevelStep_accepted depth 0 (by omega) fresh
  | succ level ih =>
      have rootAccepted := generatedLevelStep_accepted depth (level + 1)
        (by omega) fresh
      have leftAccepted := ih depth fresh (by omega)
      have rightAccepted := ih depth (fresh + 2 ^ level) (by omega)
      have leftEndpoints := generatedExpansionTreeCertificate_endpoints depth level fresh
      have rightEndpoints := generatedExpansionTreeCertificate_endpoints depth level
        (fresh + 2 ^ level)
      have rootAccepted' :
          NLisp.ExpansionCertificate.checkStep (generatedRulesThrough depth) 0 5
            fresh fresh (generatedLevelRule (level + 1))
            (generatedLevelCall (level + 1))
            (.list [generatedLevelCall level, generatedLevelCall level]) = true := by
        simpa [generatedLevelOutput] using rootAccepted
      simp [generatedExpansionTreeCertificate, NLisp.ExpansionCertificate.check,
        rootAccepted', leftAccepted, rightAccepted, leftEndpoints, rightEndpoints,
        NLisp.ExpansionCertificate.source, NLisp.ExpansionCertificate.target,
        generatedExpansionTree]

/-- Exact constructor count for the explicit tree certificate. Each binary
expansion adds one macro step, two context nodes, and two transitivity nodes. -/
theorem generatedExpansionTreeCertificate_nodeCount (depth level fresh : Nat) :
    NLisp.ExpansionCertificate.certificateNodeCount
        (generatedExpansionTreeCertificate depth level fresh) =
      6 * 2 ^ level - 5 := by
  induction level generalizing fresh with
  | zero => rfl
  | succ level ih =>
      have powLower : 1 ≤ 2 ^ level := by
        have positive : 0 < 2 ^ level := Nat.pow_pos (by decide)
        omega
      have leftCount := ih fresh
      have rightCount := ih (fresh + 2 ^ level)
      simp [generatedExpansionTreeCertificate,
        NLisp.ExpansionCertificate.certificateNodeCount, leftCount, rightCount,
        Nat.pow_succ]
      omega

/-- Compact family certificate: it stores the depth and one copy of each
rule dependency. The exponentially many binder instances are represented by
the counter schedule proved above, rather than enumerated as tree entries. -/
structure GeneratedFamilyDAGCertificate where
  depth : Nat
  fresh : Nat
  rules : List (Nat × Tree)
  deriving Repr

def generatedFamilyDAGCertificate (depth fresh : Nat) : GeneratedFamilyDAGCertificate :=
  ⟨depth, fresh, generatedRulesThrough depth⟩

noncomputable def generatedFamilyStepCheck (environmentDepth fresh level : Nat) : Bool :=
  NLisp.ExpansionCertificate.checkStep (generatedRulesThrough environmentDepth)
    0 5 fresh (if level = 0 then fresh + 1 else fresh)
    (generatedLevelRule level) (generatedLevelCall level)
    (generatedLevelOutput level fresh)

noncomputable def generatedFamilyRowsAccepted (environmentDepth fresh : Nat) : Nat → Bool
  | 0 => generatedFamilyStepCheck environmentDepth fresh 0
  | level + 1 => generatedFamilyStepCheck environmentDepth fresh (level + 1) &&
      generatedFamilyRowsAccepted environmentDepth fresh level

theorem generatedFamilyRowsAccepted_step (environmentDepth fresh remaining level : Nat)
    (within : level ≤ remaining)
    (accepted : generatedFamilyRowsAccepted environmentDepth fresh remaining = true) :
    generatedFamilyStepCheck environmentDepth fresh level = true := by
  induction remaining generalizing level with
  | zero =>
      have levelZero : level = 0 := by omega
      subst level
      simpa [generatedFamilyRowsAccepted] using accepted
  | succ remaining ih =>
      simp only [generatedFamilyRowsAccepted, Bool.and_eq_true] at accepted
      by_cases same : level = remaining + 1
      · subst level
        simpa [generatedFamilyRowsAccepted] using accepted.1
      · exact ih level (by omega) accepted.2

theorem generatedLevelStep_accepted_of_representative (environmentDepth level representative fresh : Nat)
    (within : level ≤ environmentDepth)
    (representativeAccepted : generatedFamilyStepCheck environmentDepth representative level = true) :
    NLisp.ExpansionCertificate.checkStep (generatedRulesThrough environmentDepth) 0 5
      fresh (if level = 0 then fresh + 1 else fresh) (generatedLevelRule level)
      (generatedLevelCall level) (generatedLevelOutput level fresh) = true := by
  have representativeStep := generatedLevelStep_accepted environmentDepth level within representative
  have freshStep := generatedLevelStep_accepted environmentDepth level within fresh
  have sameCheck : generatedFamilyStepCheck environmentDepth representative level =
      generatedFamilyStepCheck environmentDepth fresh level := by
    simp [generatedFamilyStepCheck, representativeStep, freshStep]
  change generatedFamilyStepCheck environmentDepth fresh level = true
  rw [← sameCheck]
  exact representativeAccepted

theorem generatedExpansionTreeCertificate_accepted_of_rows
    (depth level fresh representative : Nat) (within : level ≤ depth)
    (rowsAccepted : generatedFamilyRowsAccepted depth representative depth = true) :
    NLisp.ExpansionCertificate.check (generatedRulesThrough depth)
      (generatedExpansionTreeCertificate depth level fresh) = true := by
  induction level generalizing depth fresh representative with
  | zero =>
      have row := generatedFamilyRowsAccepted_step depth representative depth 0
        (Nat.zero_le _) rowsAccepted
      have step := generatedLevelStep_accepted_of_representative depth 0
        representative fresh (by omega) row
      simpa [generatedExpansionTreeCertificate, NLisp.ExpansionCertificate.check] using step
  | succ level ih =>
      have row := generatedFamilyRowsAccepted_step depth representative depth
        (level + 1) (by omega) rowsAccepted
      have rootAccepted := generatedLevelStep_accepted_of_representative depth
        (level + 1) representative fresh (by omega) row
      have rootAccepted' : NLisp.ExpansionCertificate.checkStep
          (generatedRulesThrough depth) 0 5 fresh fresh
          (generatedLevelRule (level + 1)) (generatedLevelCall (level + 1))
          (.list [generatedLevelCall level, generatedLevelCall level]) = true := by
        simpa [generatedLevelOutput] using rootAccepted
      have leftAccepted := ih depth fresh representative (by omega) rowsAccepted
      have rightAccepted := ih depth (fresh + 2 ^ level) representative (by omega)
        rowsAccepted
      have leftEndpoints := generatedExpansionTreeCertificate_endpoints depth level fresh
      have rightEndpoints := generatedExpansionTreeCertificate_endpoints depth level
        (fresh + 2 ^ level)
      simp [generatedExpansionTreeCertificate, NLisp.ExpansionCertificate.check,
        rootAccepted', leftAccepted, rightAccepted, leftEndpoints, rightEndpoints,
        NLisp.ExpansionCertificate.source, NLisp.ExpansionCertificate.target,
        generatedExpansionTree]

theorem generatedFamilyRowsAccepted_canonical (environmentDepth fresh remaining : Nat)
    (within : remaining ≤ environmentDepth) :
    generatedFamilyRowsAccepted environmentDepth fresh remaining = true := by
  induction remaining with
  | zero =>
      simpa [generatedFamilyRowsAccepted] using
        generatedLevelStep_accepted environmentDepth 0 (by omega) fresh
  | succ level ih =>
      have current := generatedLevelStep_accepted environmentDepth (level + 1)
        (by omega) fresh
      have current' : NLisp.ExpansionCertificate.checkStep
          (generatedRulesThrough environmentDepth) 0 5 fresh fresh
          (generatedLevelRule (level + 1)) (generatedLevelCall (level + 1))
          (generatedLevelOutput (level + 1) fresh) = true := by
        simpa using current
      have current'' : generatedFamilyStepCheck environmentDepth fresh (level + 1) = true := by
        simpa [generatedFamilyStepCheck] using current'
      simp [generatedFamilyRowsAccepted, current'', ih (by omega)]

/-- Validate the rule table and one representative production macro step per
level. The universal fresh-counter step theorem transports these rows to every
generated-binder instance in the expanded family. -/
noncomputable def checkGeneratedFamilyDAG (certificate : GeneratedFamilyDAGCertificate) : Bool :=
  decide (certificate.rules = generatedRulesThrough certificate.depth) &&
    generatedFamilyRowsAccepted certificate.depth certificate.fresh certificate.depth

theorem checkGeneratedFamilyDAG_canonical (depth fresh : Nat) :
    checkGeneratedFamilyDAG (generatedFamilyDAGCertificate depth fresh) = true := by
  unfold checkGeneratedFamilyDAG generatedFamilyDAGCertificate
  simp [generatedFamilyRowsAccepted_canonical depth fresh depth (Nat.le_refl depth)]

theorem checkGeneratedFamilyDAG_sound (certificate : GeneratedFamilyDAGCertificate)
    (accepted : checkGeneratedFamilyDAG certificate = true) :
    ∃ treeCertificate,
      NLisp.ExpansionCertificate.source treeCertificate =
        generatedLevelCall certificate.depth ∧
      NLisp.ExpansionCertificate.target treeCertificate =
        generatedExpansionTree certificate.depth certificate.fresh ∧
      NLisp.ExpansionCertificate.check certificate.rules treeCertificate = true := by
  unfold checkGeneratedFamilyDAG at accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  let treeCertificate := generatedExpansionTreeCertificate
    certificate.depth certificate.depth certificate.fresh
  have rowsAccepted :
      generatedFamilyRowsAccepted certificate.depth certificate.fresh certificate.depth = true :=
    accepted.2
  have treeAccepted := generatedExpansionTreeCertificate_accepted_of_rows
    certificate.depth certificate.depth certificate.fresh certificate.fresh
    (Nat.le_refl certificate.depth) rowsAccepted
  refine ⟨treeCertificate, ?_, ?_, ?_⟩
  · exact (generatedExpansionTreeCertificate_endpoints
      certificate.depth certificate.depth certificate.fresh).1
  · exact (generatedExpansionTreeCertificate_endpoints
      certificate.depth certificate.depth certificate.fresh).2
  · rw [accepted.1]
    exact treeAccepted

def generatedFamilyDAGRowCount (certificate : GeneratedFamilyDAGCertificate) : Nat :=
  certificate.depth + 1

theorem generatedFamilyDAGRowCount_exact (certificate : GeneratedFamilyDAGCertificate) :
    generatedFamilyDAGRowCount certificate = certificate.depth + 1 := by
  simp [generatedFamilyDAGRowCount]

theorem checkGeneratedFamilyDAG_rejects_missing_rules (depth fresh : Nat) :
    checkGeneratedFamilyDAG ⟨depth, fresh, []⟩ = false := by
  have noRules : ¬ ([] = generatedRulesThrough depth) := by
    intro equal
    have lengths := congrArg List.length equal
    simp [generatedRulesThrough_length] at lengths
  simp [checkGeneratedFamilyDAG, noRules]

theorem generatedFamilyDAG_rows_le_treeCertificate_nodes (depth fresh : Nat) :
    generatedFamilyDAGRowCount (generatedFamilyDAGCertificate depth fresh) ≤
      NLisp.ExpansionCertificate.certificateNodeCount
        (generatedExpansionTreeCertificate depth depth fresh) := by
  simp only [generatedFamilyDAGRowCount, generatedFamilyDAGCertificate]
  rw [generatedExpansionTreeCertificate_nodeCount]
  induction depth with
  | zero => decide
  | succ depth ih =>
      have positive : 0 < 2 ^ depth := Nat.pow_pos (by decide)
      simp only [Nat.pow_succ]
      omega

theorem generatedBinderFamily_expands (depth fresh : Nat) :
    Expands (generatedRulesThrough depth) (generatedLevelCall depth)
      (generatedExpansionTree depth fresh) :=
  generatedExpansionTree_expands depth depth fresh (Nat.le_refl depth)

theorem generatedExpansionTree_leaf_count (depth fresh : Nat) :
    generatedExpansionCount depth = 2 ^ depth := rfl

theorem generatedBinderTokenAt_injective (fresh left right : Nat)
    (different : left ≠ right) :
    generatedBinderTokenAt fresh left ≠ generatedBinderTokenAt fresh right := by
  unfold generatedBinderTokenAt
  omega

private theorem generatedRangeLoop_append (n : Nat) : ∀ left right : List Nat,
    List.range.loop n (left ++ right) = List.range.loop n left ++ right := by
  induction n with
  | zero => intro left right; rfl
  | succ n ih =>
      intro left right
      simp only [List.range.loop]
      exact ih (n :: left) right

private theorem generatedRange_succ (n : Nat) :
    List.range (n + 1) = List.range n ++ [n] := by
  simp only [List.range]
  exact generatedRangeLoop_append n [] [n]

private theorem generatedRange_add (n m : Nat) :
    List.range (n + m) = List.range n ++
      (List.range m).map (fun index => n + index) := by
  induction m with
  | zero => simp [List.range, List.range.loop]
  | succ m ih =>
      rw [Nat.add_succ, generatedRange_succ (n + m), ih, generatedRange_succ m]
      simp [Nat.add_assoc]

/-- Extract the generated binder token at each leaf of the actual recursively
constructed expansion tree. The base case reads the binder field from the
generated lambda; the recursive case follows the two actual output children. -/
def generatedExpansionTreeBinderTokens : Nat → Nat → List Nat
  | 0, fresh =>
      match generatedExpansionTree 0 fresh with
      | .list [.atom _, .list [.list [.atom binder, _]], _, _] => [binder.token]
      | _ => []
  | depth + 1, fresh =>
      match generatedExpansionTree (depth + 1) fresh with
      | .list [_, _] =>
          generatedExpansionTreeBinderTokens depth fresh ++
            generatedExpansionTreeBinderTokens depth (fresh + 2 ^ depth)
      | _ => []

/-- Extract the concrete generated binder spelling from each leaf, in the
same order as the token traversal. Names are part of the interface too: the
copier's printed fresh name is determined by the same relative counter. -/
def generatedExpansionTreeBinderNames : Nat → Nat → List String
  | 0, fresh =>
      match generatedExpansionTree 0 fresh with
      | .list [.atom _, .list [.list [.atom binder, _]], _, _] => [binder.name]
      | _ => []
  | depth + 1, fresh =>
      match generatedExpansionTree (depth + 1) fresh with
      | .list [_, _] =>
          generatedExpansionTreeBinderNames depth fresh ++
            generatedExpansionTreeBinderNames depth (fresh + 2 ^ depth)
      | _ => []
theorem generatedBinderTokenAt_shift (fresh offset position : Nat) :
    generatedBinderTokenAt (fresh + offset) position =
      generatedBinderTokenAt fresh (offset + position) := by
  unfold generatedBinderTokenAt
  omega

theorem generatedBinderNameAt_shift (fresh offset position : Nat) :
    generatedBinderNameAt (fresh + offset) position =
      generatedBinderNameAt fresh (offset + position) := by
  unfold generatedBinderNameAt
  have counters : fresh + offset + position + 1 = fresh + (offset + position) + 1 := by omega
  exact congrArg (fun counter => "#%nlisp" ++ toString counter) counters

private theorem generatedBinderTokenAt_shiftList (fresh offset : Nat)
    (positions : List Nat) :
    positions.map (fun position => generatedBinderTokenAt (fresh + offset) position) =
      positions.map (fun position => generatedBinderTokenAt fresh (offset + position)) := by
  induction positions with
  | nil => rfl
  | cons head tail ih => simp [ih, generatedBinderTokenAt_shift]

private theorem generatedBinderNameAt_shiftList (fresh offset : Nat)
    (positions : List Nat) :
    positions.map (fun position => generatedBinderNameAt (fresh + offset) position) =
      positions.map (fun position => generatedBinderNameAt fresh (offset + position)) := by
  induction positions with
  | nil => rfl
  | cons head tail ih => simp [ih, generatedBinderNameAt_shift]

theorem generatedExpansionTreeBinderTokens_eq_range_map (depth fresh : Nat) :
    generatedExpansionTreeBinderTokens depth fresh =
      (List.range (2 ^ depth)).map (fun position => generatedBinderTokenAt fresh position) := by
  induction depth generalizing fresh with
  | zero =>
      simp [generatedExpansionTreeBinderTokens, generatedExpansionTree,
        generatedBaseOutput, generatedBinderTokenAt, List.range, List.range.loop]
  | succ depth ih =>
      have count : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
        simp [Nat.pow_succ]
        omega
      have rangeSplit := generatedRange_add (2 ^ depth) (2 ^ depth)
      change (generatedExpansionTreeBinderTokens depth fresh ++
        generatedExpansionTreeBinderTokens depth (fresh + 2 ^ depth)) = _
      rw [ih fresh, ih (fresh + 2 ^ depth), count, rangeSplit]
      simp only [List.map_append, List.map_map, Function.comp_apply]
      rw [generatedBinderTokenAt_shiftList fresh (2 ^ depth)]
      change List.map (fun position => generatedBinderTokenAt fresh position)
          (List.range (2 ^ depth)) ++
        List.map (fun position => generatedBinderTokenAt fresh (2 ^ depth + position))
          (List.range (2 ^ depth)) = _
      rfl

theorem generatedExpansionTreeBinderNames_eq_range_map (depth fresh : Nat) :
    generatedExpansionTreeBinderNames depth fresh =
      (List.range (2 ^ depth)).map (fun position => generatedBinderNameAt fresh position) := by
  induction depth generalizing fresh with
  | zero =>
      simp [generatedExpansionTreeBinderNames, generatedExpansionTree,
        generatedBaseOutput, generatedBinderNameAt, List.range, List.range.loop]
  | succ depth ih =>
      have count : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by
        simp [Nat.pow_succ]
        omega
      have rangeSplit := generatedRange_add (2 ^ depth) (2 ^ depth)
      change generatedExpansionTreeBinderNames depth fresh ++
        generatedExpansionTreeBinderNames depth (fresh + 2 ^ depth) = _
      rw [ih fresh, ih (fresh + 2 ^ depth), count, rangeSplit]
      simp only [List.map_append, List.map_map, Function.comp_apply]
      rw [generatedBinderNameAt_shiftList fresh (2 ^ depth)]
      change List.map (fun position => generatedBinderNameAt fresh position)
          (List.range (2 ^ depth)) ++
        List.map (fun position => generatedBinderNameAt fresh (2 ^ depth + position))
          (List.range (2 ^ depth)) = _
      rfl

/-- A successful compact family check retains both observable parts of each
generated binding: its printed name and exact token identity at the relative
offset assigned by the left-to-right C copier schedule. -/
theorem checkGeneratedFamilyDAG_sound_with_binding_schedule
    (certificate : GeneratedFamilyDAGCertificate)
    (accepted : checkGeneratedFamilyDAG certificate = true) :
    ∃ treeCertificate,
      NLisp.ExpansionCertificate.source treeCertificate =
        generatedLevelCall certificate.depth ∧
      NLisp.ExpansionCertificate.target treeCertificate =
        generatedExpansionTree certificate.depth certificate.fresh ∧
      NLisp.ExpansionCertificate.check certificate.rules treeCertificate = true ∧
      generatedExpansionTreeBinderNames certificate.depth certificate.fresh =
        (List.range (2 ^ certificate.depth)).map
          (generatedBinderNameAt certificate.fresh) ∧
      generatedExpansionTreeBinderTokens certificate.depth certificate.fresh =
        (List.range (2 ^ certificate.depth)).map
          (generatedBinderTokenAt certificate.fresh) := by
  obtain ⟨treeCertificate, source, target, checked⟩ :=
    checkGeneratedFamilyDAG_sound certificate accepted
  exact ⟨treeCertificate, source, target, checked,
    generatedExpansionTreeBinderNames_eq_range_map certificate.depth certificate.fresh,
    generatedExpansionTreeBinderTokens_eq_range_map certificate.depth certificate.fresh⟩

/-- Distinct left-to-right leaf positions receive distinct C generated-token
identities. `generatedExpansionTree` assigns offsets by reserving exactly
`2^depth` counters for its left subtree before starting the right subtree. -/
theorem generatedExpansionTree_leaf_positions_have_distinct_ids
    (depth fresh left right : Nat) (different : left ≠ right) :
    generatedBinderTokenAt fresh left ≠ generatedBinderTokenAt fresh right :=
  generatedBinderTokenAt_injective fresh left right different

theorem generatedExpansionTree_binder_id_sequence_is_injective (depth fresh : Nat) :
    generatedExpansionTreeBinderTokens depth fresh =
        (List.range (2 ^ depth)).map
          (fun position => generatedBinderTokenAt fresh position) ∧
      ∀ left right, left ≠ right →
        generatedBinderTokenAt fresh left ≠ generatedBinderTokenAt fresh right :=
  ⟨generatedExpansionTreeBinderTokens_eq_range_map depth fresh,
    fun left right different => generatedBinderTokenAt_injective fresh left right different⟩

/-- Abstract outputs at every leaf of the actual recursive expansion tree.
The expansion reserves disjoint fresh-counter ranges for its two children. -/
def generatedExpansionTreeAbstractLeaves : Nat → Nat → List Tree
  | 0, fresh => [abstractGeneratedLambda (generatedBaseOutput fresh)]
  | depth + 1, fresh =>
      generatedExpansionTreeAbstractLeaves depth fresh ++
        generatedExpansionTreeAbstractLeaves depth (fresh + 2 ^ depth)

private theorem generated_replicate_add (left right : Nat) (tree : Tree) :
    List.replicate (left + right) tree =
      List.replicate left tree ++ List.replicate right tree := by
  induction left with
  | zero => simp
  | succ left ih =>
      rw [Nat.succ_add]
      change tree :: List.replicate (left + right) tree =
        tree :: (List.replicate left tree ++ List.replicate right tree)
      exact congrArg (List.cons tree) ih

/-- All leaves have one reusable abstract derivation shape even though their
concrete generated identities differ. -/
theorem generatedExpansionTreeAbstractLeaves_eq_replicate (depth fresh : Nat) :
    generatedExpansionTreeAbstractLeaves depth fresh =
      List.replicate (2 ^ depth)
        (abstractGeneratedLambda (generatedBaseOutput 0)) := by
  induction depth generalizing fresh with
  | zero =>
      simpa [generatedExpansionTreeAbstractLeaves] using
        generatedBaseOutput_same_abstract_shape fresh
  | succ depth ih =>
      change generatedExpansionTreeAbstractLeaves depth fresh ++
        generatedExpansionTreeAbstractLeaves depth (fresh + 2 ^ depth) = _
      rw [ih fresh, ih (fresh + 2 ^ depth)]
      rw [show 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth by
        simp [Nat.pow_succ]; omega]
      exact (generated_replicate_add (2 ^ depth) (2 ^ depth)
        (abstractGeneratedLambda (generatedBaseOutput 0))).symm

/-- The output-shape sharing theorem and generated-ID injectivity together
separate reusable derivation data from per-instantiation binder identities. -/
theorem generatedExpansionTree_shared_shape_with_distinct_ids
    (depth fresh : Nat) :
    generatedExpansionTreeAbstractLeaves depth fresh =
        List.replicate (2 ^ depth)
          (abstractGeneratedLambda (generatedBaseOutput 0)) ∧
      generatedExpansionTreeBinderTokens depth fresh =
        (List.range (2 ^ depth)).map
          (fun position => generatedBinderTokenAt fresh position) ∧
      ∀ left right, generatedBinderTokenAt fresh left =
        generatedBinderTokenAt fresh right → left = right := by
  exact ⟨generatedExpansionTreeAbstractLeaves_eq_replicate depth fresh,
    generatedExpansionTreeBinderTokens_eq_range_map depth fresh,
    fun left right equal => by
      unfold generatedBinderTokenAt at equal
      omega⟩

end NLisp.ProofSharing
