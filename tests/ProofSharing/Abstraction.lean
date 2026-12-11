import NLisp.ProofSharing.AbstractCopierTransport
import NLisp.ProofSharing.CheckedInterface

open NLisp.CMacroCopy NLisp.ProofSharing

def offsetInterface (offsets : List Nat) (count : Nat) : BindingInterface where
  ruleDependencies := []
  holeContracts := []
  externalBindings := []
  rigidBindings := []
  generated := ⟨count, offsets.map (fun offset =>
    ⟨offset, "generated", .integer, []⟩)⟩
  inputTypes := []
  outputType := .integer

-- These checks record the proved boundary of Phase 1. In particular, the
-- round trip is conditional on an explicit identity-preserving BindingCode.
example (code : BindingCode) (tree : Tree) :
    instantiateTree code (abstractTree code tree) = tree :=
  instantiateTree_abstractTree code tree

/-- A captured argument nested beneath a registered macro-call head is copied
by the production macro-call branch and agrees with the abstract output map. -/
example (code : BindingCode) (fresh : Nat) (captured : AbstractTree) :
    let holes : List (String × AbstractTree) := [("x", captured)]
    let body : AbstractTree := .list [
      .atom ⟨"m", none, .rigid 0⟩,
      .atom ⟨"x", none, .external 0⟩]
    copyWithMacros ["m"] 3 9 (instantiateAbstractHoles code holes) [] fresh
        (instantiateTree code body) =
      some (instantiateTree code (copyAbstractOutputWithHoles 9 holes body), fresh) := by
  let holes : List (String × AbstractTree) := [("x", captured)]
  let body : AbstractTree := .list [
    .atom ⟨"m", none, .rigid 0⟩,
    .atom ⟨"x", none, .external 0⟩]
  have namesDifferent : ("m" : String) ≠ "x" := by decide
  have safe : MacroAwareCopyTreeSafe ["m"] (instantiateAbstractHoles code holes)
      (instantiateTree code body) := by
    apply MacroAwareCopyTreeSafe.macroCall
    · simp [instantiateTree, instantiateAtom]
    · simp [instantiateAbstractHoles, holes, lookup, instantiateTree, instantiateAtom,
        namesDifferent]
    · exact .cons _ _ (.atom _) .nil
  let copied := copyOutputWithHoles 9 (instantiateAbstractHoles code holes)
    (instantiateTree code body)
  have accepted : copyWithMacros ["m"] 3 9 (instantiateAbstractHoles code holes) []
      fresh (instantiateTree code body) = some (copied, fresh) := by
    simp [copied, copyWithMacros, operations, copyManyWithMacros,
      instantiateTree, instantiateAtom, instantiateAbstractHoles,
      holes, lookup, copyOutputWithHoles, namesDifferent]
  have result := copyWithMacros_abstract_external_holes_macroaware_instantiates_of_success
    code ["m"] 9 fresh 3 holes body safe copied accepted
  change copyWithMacros ["m"] 3 9 (instantiateAbstractHoles code holes) [] fresh
      (instantiateTree code body) =
    some (instantiateTree code (copyAbstractOutputWithHoles 9 holes body), fresh)
  rw [accepted, result]

example (code : BindingCode) (left right : Atom) :
    (abstractAtom code left).binding = (abstractAtom code right).binding ↔
      left.token = right.token :=
  abstractAtom_binding_eq_iff_token_eq code left right

example (instantiation : BindingInstantiation) (left right : Atom)
    (leftReference : BindingWitness instantiation left.token)
    (rightReference : BindingWitness instantiation right.token) :
    (abstractAtomUsing instantiation left leftReference).binding =
        (abstractAtomUsing instantiation right rightReference).binding ↔
      left.token = right.token :=
  abstractAtomUsing_binding_eq_iff instantiation left right
    leftReference rightReference

#print axioms instantiateTree_abstractTree
#print axioms abstractAtom_binding_eq_iff_token_eq
#print axioms copyWithMacros_abstract_external_holes_macroaware_instantiates_of_success
#print axioms checkStep_success_macroaware_abstract_output
#print axioms expands_checkStep_success_macroaware_abstract_output
#print axioms BindingInstantiation.realize_eq_iff_of_valid
#print axioms abstractAtomUsing_binding_eq_iff
#print axioms checkInterfaceStructure_sound
#print axioms checkHoleContractsAgainstInputs_eq_true_iff
#print axioms BindingInterface.checkMacroContract_sound
#print axioms BindingInterface.checkMacroContract_eq_true_iff
#print axioms checkTypedBindingUses_eq_true_iff
#print axioms checkInterfaceForTypedTree_eq_true_iff
#print axioms checkTypedScopedBindingUses_eq_true_iff
#print axioms checkInterfaceForResolvedTypedTree_eq_true_iff
#print axioms freshToken_sourceClass
#print axioms instantiateGeneratedToken_injective
#print axioms instantiateGeneratedToken_base_eq_iff
#print axioms disjoint_generated_intervals
#print axioms disjoint_generated_intervals_either_order
#print axioms generated_offsets_no_collision
#print axioms counterToken_has_relative_offset
#print axioms deriveCopyCounterProfile_finalCounter
#print axioms advancingBindingTokens_eq_relativeOffsets
#print axioms deriveLetBindingOffsets_bounded
#print axioms CheckedBindingSchedule.copy_token_offsets
#print axioms matchCaseBinderOffsets_tokenSchedule
#print axioms matchCaseBinderOffsets_lt_total
#print axioms CheckedMatchCaseSchedule.copy_token_offsets
#print axioms relativeBindingOffsets_nodup
#print axioms matchCaseBinderOffsets_distinct
#print axioms checkGeneratedOffsetProfile_sound
#print axioms checkGeneratedOffsetProfile_realizes_generated_tokens
#print axioms materializedCheckedLet_binders_match_copied_bindings
#print axioms materializedCheckedMatch_metadata_matches_extraction
#print axioms materializedCheckedMatch_binders_match_copied_metadata
#print axioms materializeGeneratedBindings_get?_correspondence
#print axioms pairGeneratedBindingMetadata_names
#print axioms extractTypedMatchMetadataFromSources_names
#print axioms matchCaseBinderIndexBases_get?_tail
#print axioms matchCaseBinderIndexBases_emptyPattern_get?_tail
#print axioms matchCaseBinderOffsetBases_get?_tail
#print axioms matchCaseBinderOffsetBases_emptyPattern_get?_tail
#print axioms matchCaseBinderOffsets_case_local_index
#print axioms extractTypedMatchBinderNamesFromSources_get?_case
#print axioms extractTypedMatchMetadataFromSources_get?_case_name
#print axioms matchCaseBinderOffsets_boundPattern_get?_tail
#print axioms matchCaseBinderOffsets_boundPattern_get?_pattern
#print axioms matchCaseBinderOffsets_emptyPattern_get?

def shadowingMatchMetadata : List GeneratedBindingMetadata :=
  [⟨"x", .integer, [0]⟩, ⟨"x", .boolean, [1]⟩]

example (binders : List GeneratedBinding)
    (materialized : materializeGeneratedBindings [0, 2] shadowingMatchMetadata =
      some binders) :
    (binders.get? 1).map GeneratedBinding.offset = some 2 ∧
    (binders.get? 1).map (fun binder =>
      GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) =
        some ⟨"x", .boolean, [1]⟩ := by
  have aligned := materializeGeneratedBindings_get?_correspondence
    [0, 2] shadowingMatchMetadata binders materialized 1
  simpa [shadowingMatchMetadata] using aligned

example :
    (deriveCopyCounterProfile [] [] (.atom ⟨"x", none, 1⟩)).isSome = true := rfl

def profiledMatch : NLisp.CMacroCopy.Tree := .list
  [.atom ⟨"match", none, 1⟩,
   .list [.atom ⟨"scrutinee", none, 1⟩],
   .list [.list [], .atom ⟨"body", none, 1⟩]]

example : (deriveCopyCounterProfile [] [] profiledMatch).isSome = true := rfl

def profiledMacroCall : NLisp.CMacroCopy.Tree := .list
  [.atom ⟨"m", none, 1⟩, .list [.atom ⟨"argument", none, 1⟩]]

example : (deriveCopyCounterProfile ["m"] [] profiledMacroCall).isSome = true := rfl

def profiledNestedMacroCall : NLisp.CMacroCopy.Tree := .list
  [.atom ⟨"m", none, 1⟩, .list [profiledMacroCall]]

example : (deriveCopyCounterProfile ["m"] [] profiledNestedMacroCall).isSome = true := rfl

def profiledMacroCallWithMatch : NLisp.CMacroCopy.Tree := .list
  [.atom ⟨"m", none, 1⟩, .list [profiledMatch]]

example : (deriveCopyCounterProfile ["m"] [] profiledMacroCallWithMatch).isSome = true := rfl

def profiledMatchWithMacroCall : NLisp.CMacroCopy.Tree := .list
  [.atom ⟨"match", none, 1⟩,
   .list [.atom ⟨"scrutinee", none, 1⟩],
   .list [.list [], profiledMacroCall]]

example : (deriveCopyCounterProfile ["m"] [] profiledMatchWithMacroCall).isSome = true := rfl

def profiledBindings : List NLisp.CMacroCopy.Tree :=
  [.list [.list [.atom ⟨"x", none, 1⟩, .atom ⟨"Int", none, 1⟩], profiledMacroCall]]

def profiledAtomicBindings : List NLisp.CMacroCopy.Tree :=
  [.list [.list [.atom ⟨"x", none, 1⟩, .atom ⟨"Integer", none, 1⟩],
    .atom ⟨"value", none, 1⟩]]

theorem profiledAtomicCopy_result :
    NLisp.CMacroCopy.copyBindingsWithMacros [] 4 0 [] [] [] 4 profiledAtomicBindings =
      some ([.list [.list [.atom ⟨"#%nlisp5", none, 17⟩,
        .atom ⟨"Integer", none, 1⟩], .atom ⟨"value", some 0, 1⟩]],
        [("x", ⟨"#%nlisp5", none, 17⟩)], 5) := by
  decide

example :
    NLisp.CMacroCopy.bindingTokens
        [.list [.list [.atom ⟨"#%nlisp5", none, 17⟩, .atom ⟨"Integer", none, 1⟩],
          .atom ⟨"value", some 0, 1⟩]] =
      [instantiateGeneratedToken 4 0] := by
  have offsets := (show deriveLetBindingOffsets [] [] profiledAtomicBindings = some [0] by rfl)
  cases scheduleResult : deriveLetBindingSchedule [] [] profiledAtomicBindings with
  | none => simp [deriveLetBindingOffsets, scheduleResult] at offsets
  | some checked =>
      have scheduleOffsets : relativeBindingOffsets checked.schedule = [0] := by
        simpa [deriveLetBindingOffsets, scheduleResult] using offsets
      rw [checked.copy_token_offsets profiledAtomicCopy_result, scheduleOffsets]
      simp [relativeBindingOffsets, instantiateGeneratedToken, freshToken]

def profiledAtomicSchedule : CheckedBindingSchedule [] [] profiledAtomicBindings :=
  (deriveLetBindingSchedule [] [] profiledAtomicBindings).get (by decide)

def generatedXMetadata : GeneratedBindingMetadata := ⟨"x", .integer, []⟩

example : extractLetBindingMetadata [] profiledAtomicBindings =
    some [generatedXMetadata] := rfl

example : extractLetBindingMetadata []
    [.list [.list [.atom ⟨"x", none, 1⟩, .atom ⟨"MysteryType", none, 1⟩],
      .atom ⟨"value", none, 1⟩]] = none := rfl

example : materializeGeneratedBindings [0] [generatedXMetadata] =
    some [⟨0, "x", .integer, []⟩] := rfl

example : materializeGeneratedBindings [0, 1] [generatedXMetadata] = none := rfl

example : materializeFreshProfile profiledAtomicSchedule.offsetProfile
    [generatedXMetadata] = some ⟨1, [⟨0, "x", .integer, []⟩]⟩ := by
  rfl

example : ∃ result,
    materializeLetBindingInterface (offsetInterface [] 0)
      profiledAtomicSchedule.offsetProfile [] profiledAtomicBindings = some result ∧
      checkInterfaceStructure result = true := by
  let materialized := materializeLetBindingInterface (offsetInterface [] 0)
    profiledAtomicSchedule.offsetProfile [] profiledAtomicBindings
  have succeeds : materialized.isSome = true := by decide
  cases resultEq : materialized with
  | none => simp [resultEq] at succeeds
  | some result =>
      exact ⟨result, resultEq,
        materializeLetBindingInterface_structure_sound (offsetInterface [] 0)
          profiledAtomicSchedule.offsetProfile [] profiledAtomicBindings result
          (by decide) resultEq⟩

example : ∃ result,
    materializeCheckedLetBindingInterface (offsetInterface [] 0)
      profiledAtomicSchedule [] = some result ∧
      result.generated.binders.map (fun binder =>
        GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) =
          [generatedXMetadata] ∧
      NLisp.CMacroCopy.bindingTokens
        [.list [.list [.atom ⟨"#%nlisp5", none, 17⟩, .atom ⟨"Integer", none, 1⟩],
          .atom ⟨"value", some 0, 1⟩]] =
        result.generated.binders.map
          (fun binder => instantiateGeneratedToken 4 binder.offset) := by
  let materialized := materializeCheckedLetBindingInterface
    (offsetInterface [] 0) profiledAtomicSchedule []
  have succeeds : materialized.isSome = true := by decide
  cases resultEq : materialized with
  | none => simp [resultEq] at succeeds
  | some result =>
      have facts := materializedCheckedLet_binders_match_copied_bindings
        (offsetInterface [] 0) result profiledAtomicSchedule [] [generatedXMetadata]
        rfl (by simpa [materialized] using resultEq) profiledAtomicCopy_result
      refine ⟨result, ?_, ?_, ?_⟩
      · simpa [materialized] using resultEq
      · simpa using facts.1
      · simpa only [profiledAtomicCopy_result] using facts.2

example : PairwiseDistinct (relativeBindingOffsets profiledAtomicSchedule.schedule) :=
  CheckedBindingSchedule.offsets_distinct profiledAtomicSchedule

example : checkGeneratedOffsetEvidence (offsetInterface [0] 1)
    (relativeBindingOffsets profiledAtomicSchedule.schedule)
    profiledAtomicSchedule.totalAdvance = true := by rfl

example : checkGeneratedOffsetEvidence (offsetInterface [0] 1)
    (relativeBindingOffsets profiledAtomicSchedule.schedule)
    profiledAtomicSchedule.totalAdvance = true :=
  CheckedBindingSchedule.offset_evidence (offsetInterface [0] 1)
    profiledAtomicSchedule (by rfl) (by rfl) (by rfl)

example : checkGeneratedOffsetProfile (offsetInterface [0] 1)
    profiledAtomicSchedule.offsetProfile = true :=
  CheckedBindingSchedule.offset_profile_evidence (offsetInterface [0] 1)
    profiledAtomicSchedule (by rfl) (by rfl) (by rfl)

example (instantiation : BindingInstantiation) :
    PairwiseDistinct ((offsetInterface [0] 1).generated.binders.map
        (fun binder => instantiateGeneratedToken instantiation.freshBase binder.offset)) ∧
      (∀ binder, binder ∈ (offsetInterface [0] 1).generated.binders →
        binder.offset < (offsetInterface [0] 1).generated.count) ∧
      (∀ binder, binder ∈ (offsetInterface [0] 1).generated.binders →
        ∀ sourceToken, sourceToken % 3 = 1 →
          instantiateGeneratedToken instantiation.freshBase binder.offset ≠ sourceToken) :=
  checkGeneratedOffsetProfile_realizes_generated_tokens
    (offsetInterface [0] 1) profiledAtomicSchedule.offsetProfile instantiation
    (CheckedBindingSchedule.offset_profile_evidence (offsetInterface [0] 1)
      profiledAtomicSchedule (by rfl) (by rfl) (by rfl))

def profiledCaseRows : List NLisp.CMacroCopy.Tree :=
  [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"x", none, 1⟩],
    .atom ⟨"body", none, 1⟩]]

def profiledTypedCaseRows : List NLisp.CMacroCopy.Tree :=
  [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"x", none, 1⟩,
      .atom ⟨"xs", none, 1⟩], .atom ⟨"body", none, 1⟩]]

example : extractTypedMatchCaseMetadata (.list .integer) [] profiledTypedCaseRows =
    some [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] := rfl

example : extractTypedMatchCaseMetadata (.option .integer) [] profiledTypedCaseRows = none := rfl

def profiledOptionCaseRows : List NLisp.CMacroCopy.Tree :=
  [.list [.list [.atom ⟨"Some", none, 1⟩, .atom ⟨"value", none, 1⟩],
    .atom ⟨"body", none, 1⟩]]

example : extractTypedMatchCaseMetadata (.option .integer) [4]
    profiledOptionCaseRows = some [⟨"value", .integer, [4, 0]⟩] := rfl

def profiledTypedCaseSchedule :
    CheckedMatchCaseSchedule [] [] profiledTypedCaseRows :=
  (deriveMatchCaseSchedule [] [] profiledTypedCaseRows).get (by decide)

example : extractTypedMatchBinderNamesFromSources
    profiledTypedCaseSchedule.sources 0 = some ["x", "xs"] := rfl

example : ([⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] :
    List GeneratedBindingMetadata).map GeneratedBindingMetadata.name = ["x", "xs"] :=
  extractTypedMatchMetadataFromSources_names profiledTypedCaseSchedule.sources
    (.list .integer) [] 0 [⟨"x", .integer, [0]⟩,
      ⟨"xs", .list .integer, [0]⟩] ["x", "xs"] rfl rfl

example : profiledTypedCaseSchedule.offsetProfile.offsets = [0, 1] := rfl

def profiledTypedCaseRowsTwo : List NLisp.CMacroCopy.Tree :=
  [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"x", none, 1⟩,
      .atom ⟨"xs", none, 1⟩], .atom ⟨"first", none, 1⟩],
    .list [.list [.atom ⟨"Cons", none, 2⟩, .atom ⟨"y", none, 2⟩,
      .atom ⟨"ys", none, 2⟩], .atom ⟨"second", none, 2⟩]]


def profiledTypedCaseScheduleTwo :
    CheckedMatchCaseSchedule [] [] profiledTypedCaseRowsTwo :=
  (deriveMatchCaseSchedule [] [] profiledTypedCaseRowsTwo).get (by decide)

example : matchCaseBinderCounts profiledTypedCaseScheduleTwo.sources = [2, 2] := rfl
example : matchCaseBinderIndexBases profiledTypedCaseScheduleTwo.sources = [0, 2] := rfl
example : matchCaseBinderOffsetBases profiledTypedCaseScheduleTwo.sources = [0, 2] := rfl
example : profiledTypedCaseScheduleTwo.offsetProfile.offsets = [0, 1, 2, 3] := rfl
example : extractTypedMatchCaseBinderNamesFromSources
    profiledTypedCaseScheduleTwo.sources 1 = some ["y", "ys"] := rfl

example :
    (([⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩,
      ⟨"y", .integer, [1]⟩, ⟨"ys", .list .integer, [1]⟩] :
        List GeneratedBindingMetadata).get? 3).map GeneratedBindingMetadata.name =
      some "ys" := by
  exact extractTypedMatchMetadataFromSources_get?_case_name
    profiledTypedCaseScheduleTwo.sources (.list .integer) [] 0 1 2 1
    [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩,
      ⟨"y", .integer, [1]⟩, ⟨"ys", .list .integer, [1]⟩]
    ["x", "xs", "y", "ys"] ["y", "ys"] rfl rfl rfl rfl (by decide)

example :
    (["x", "xs", "y", "ys"] : List String).get? 3 = some "ys" := by
  apply extractTypedMatchBinderNamesFromSources_get?_case
    profiledTypedCaseScheduleTwo.sources 0 1 2 1
    ["x", "xs", "y", "ys"] ["y", "ys"] rfl rfl rfl (by decide)

example :
    (matchCaseBinderOffsets profiledTypedCaseScheduleTwo.sources).get? 3 = some 3 := by
  exact matchCaseBinderOffsets_case_local_index
    profiledTypedCaseScheduleTwo.sources 1 2 2 2 1 (by rfl) (by rfl) (by rfl) (by decide)

theorem profiledTypedCaseCopy_result :
    copyCasesWithMacros [] 4 0 [] [] 4 profiledTypedCaseRows =
      some ([.list [.list [.atom ⟨"Cons", none, 1⟩,
        .atom ⟨"#%nlisp5", none, 17⟩, .atom ⟨"#%nlisp6", none, 20⟩],
        .atom ⟨"body", some 0, 1⟩]], 6) := by
  decide

example : extractTypedMatchMetadataFromSources (.list .integer) []
    profiledTypedCaseSchedule.sources 0 =
      some [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] := rfl

example : ([⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] :
      List GeneratedBindingMetadata).length =
    profiledTypedCaseSchedule.offsetProfile.offsets.length :=
  profiledTypedCaseSchedule.typedMetadata_length (.list .integer) []
    ([⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] :
      List GeneratedBindingMetadata) rfl

example : ∃ result,
    materializeCheckedMatchBindingInterface (offsetInterface [] 0)
      profiledTypedCaseSchedule (.list .integer) [] = some result ∧
      checkInterfaceStructure result = true := by
  obtain ⟨result, resultEq⟩ := materializeCheckedMatchBindingInterface_complete
    (offsetInterface [] 0) profiledTypedCaseSchedule (.list .integer) []
    ([⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] :
      List GeneratedBindingMetadata) rfl
  exact ⟨result, resultEq,
    materializeCheckedMatchBindingInterface_structure_sound (offsetInterface [] 0)
      profiledTypedCaseSchedule (.list .integer) [] result (by decide) resultEq⟩

example : ∃ result,
    materializeCheckedMatchBindingInterface (offsetInterface [] 0)
      profiledTypedCaseSchedule (.list .integer) [] = some result ∧
      result.generated.binders.map (fun binder =>
        GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) =
          [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] ∧
      counterPreservingCaseTokens
          [.list [.list [.atom ⟨"Cons", none, 1⟩,
            .atom ⟨"#%nlisp5", none, 17⟩, .atom ⟨"#%nlisp6", none, 20⟩],
            .atom ⟨"body", some 0, 1⟩]] =
        result.generated.binders.map
          (fun binder => instantiateGeneratedToken 4 binder.offset) := by
  have expected : extractTypedMatchMetadataFromSources (.list .integer) []
      profiledTypedCaseSchedule.sources 0 =
        some [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] := rfl
  obtain ⟨result, materialized⟩ := materializeCheckedMatchBindingInterface_complete
    (offsetInterface [] 0) profiledTypedCaseSchedule (.list .integer) []
    [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] expected
  have correspondence := materializedCheckedMatch_binders_match_copied_metadata
    (offsetInterface [] 0) result profiledTypedCaseSchedule (.list .integer) []
    [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩] expected materialized
    profiledTypedCaseCopy_result
  exact ⟨result, materialized, correspondence.1, correspondence.2.2⟩

example : extractMatchCaseBinderNames profiledCaseRows = some ["x"] := rfl

example : extractMatchCaseBinderNames
    [.list [.list [.atom ⟨"Cons", none, 1⟩,
      .list [.atom ⟨"not-a-binder", none, 1⟩]], .atom ⟨"body", none, 1⟩]] = none := rfl

example : (deriveMatchCaseSchedule [] [] profiledCaseRows).map
    CheckedMatchCaseSchedule.offsets = some [0] := rfl

theorem profiledCaseCopy_result :
    NLisp.CMacroCopy.copyCasesWithMacros [] 4 0 [] [] 4 profiledCaseRows =
      some ([.list [.list [.atom ⟨"Cons", none, 1⟩,
        .atom ⟨"#%nlisp5", none, 17⟩], .atom ⟨"body", some 0, 1⟩]], 5) := by
  decide

example :
    NLisp.CMacroCopy.counterPreservingCaseTokens
        [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"#%nlisp5", none, 17⟩],
          .atom ⟨"body", some 0, 1⟩]] =
      [instantiateGeneratedToken 4 0] := by
  have offsets := (show (deriveMatchCaseSchedule [] [] profiledCaseRows).map
    CheckedMatchCaseSchedule.offsets = some [0] by rfl)
  cases scheduleResult : deriveMatchCaseSchedule [] [] profiledCaseRows with
  | none => simp [scheduleResult] at offsets
  | some checked =>
      have scheduleOffsets : checked.offsets = [0] := by
        simpa [scheduleResult] using offsets
      rw [checked.copy_token_offsets profiledCaseCopy_result, scheduleOffsets]
      simp [instantiateGeneratedToken, freshToken]

def profiledCaseSchedule : CheckedMatchCaseSchedule [] [] profiledCaseRows :=
  (deriveMatchCaseSchedule [] [] profiledCaseRows).get (by decide)

example : PairwiseDistinct profiledCaseSchedule.offsets :=
  CheckedMatchCaseSchedule.offsets_distinct profiledCaseSchedule

example : checkGeneratedOffsetEvidence (offsetInterface [0] 1)
    profiledCaseSchedule.offsets profiledCaseSchedule.totalAdvance = true := by rfl

example : checkGeneratedOffsetEvidence (offsetInterface [0] 1)
    profiledCaseSchedule.offsets profiledCaseSchedule.totalAdvance = true :=
  CheckedMatchCaseSchedule.offset_evidence (offsetInterface [0] 1)
    profiledCaseSchedule (by rfl) (by rfl) (by rfl)

example : checkGeneratedOffsetProfile (offsetInterface [0] 1)
    profiledCaseSchedule.offsetProfile = true :=
  CheckedMatchCaseSchedule.offset_profile_evidence (offsetInterface [0] 1)
    profiledCaseSchedule (by rfl) (by rfl) (by rfl)

-- Negative interface checks: reject duplicate offsets, out-of-range offsets,
-- a wrong copied-offset sequence, and an incorrect total counter advance.
example : checkGeneratedOffsetEvidence (offsetInterface [0, 0] 1) [0, 0] 1 = false := by
  decide

example : checkGeneratedOffsetEvidence (offsetInterface [1] 1) [1] 1 = false := by
  decide

example : checkGeneratedOffsetEvidence (offsetInterface [1] 2) [0] 2 = false := by
  decide

example : checkGeneratedOffsetEvidence (offsetInterface [0] 2) [0] 1 = false := by
  decide

example : deriveLetBindingOffsets ["m"] [] profiledBindings = some [0] := rfl

theorem profiledBindings_totalAdvance :
    (deriveLetBindingSchedule ["m"] [] profiledBindings).map
      CheckedBindingSchedule.totalAdvance = some 1 := rfl

example : advancingBindingTokens 4 [2, 0, 3] =
    (relativeBindingOffsets [2, 0, 3]).map (instantiateGeneratedToken 4) := by
  exact advancingBindingTokens_eq_relativeOffsets 4 [2, 0, 3]

example (offset : Nat) (member : offset ∈ [0]) : offset < 1 := by
  have derived := deriveLetBindingOffsets_bounded ["m"] [] profiledBindings [0] rfl offset member
  obtain ⟨schedule, checked, bound⟩ := derived
  have totalEq := congrArg (Option.map CheckedBindingSchedule.totalAdvance) checked
  rw [profiledBindings_totalAdvance] at totalEq
  have scheduleTotal : schedule.totalAdvance = 1 := Option.some.inj totalEq.symm
  omega

def sampleInstantiation : BindingInstantiation where
  freshBase := 0
  externalIdentity := fun slot => 3 * slot + 4
  rigidIdentities := [1]
  external_injective := by
    intro left right same
    exact Nat.mul_left_cancel (by decide : 0 < 3) (Nat.add_right_cancel same)
  external_source_class := by
    intro slot
    simp [Nat.add_mod, Nat.mul_mod]
  rigid_source_class := by
    intro identity member
    simp at member
    subst identity
    decide
  external_rigid_disjoint := by
    intro slot identity member
    simp at member
    subst identity
    intro same
    have four_le : 4 ≤ 3 * slot + 4 := Nat.le_add_left 4 (3 * slot)
    have positive : 1 < 3 * slot + 4 := Nat.lt_of_lt_of_le (by decide) four_le
    exact (Nat.ne_of_gt positive) same

example : sampleInstantiation.Valid (.builtin 0) := by
  change 0 % 3 = 0
  decide
example : sampleInstantiation.Valid (.rigid 1) := by
  change 1 ∈ [1]
  simp
example : sampleInstantiation.Valid (.external 0) := by trivial

example : sampleInstantiation.realize (.external 0) ≠
    sampleInstantiation.realize (.generated 0) := by
  intro same
  have equal := sampleInstantiation.realize_injective_on_valid
    (.external 0) (.generated 0) (by trivial) (by trivial) same
  cases equal

def externalZeroWitness : BindingWitness sampleInstantiation 4 :=
  ⟨.external 0, ⟨trivial, rfl⟩⟩

def externalAtom : Atom := ⟨"v", some 2, 4⟩

example :
    realizeAtom sampleInstantiation
      (abstractAtomUsing sampleInstantiation externalAtom externalZeroWitness) =
        externalAtom :=
  realizeAtom_abstractAtomUsing sampleInstantiation externalAtom externalZeroWitness

def sampleGeneratedNameBase0 (offset : Nat) : String :=
  "#%nlisp" ++ toString (offset + 1)

def sampleGeneratedNameBase5 (offset : Nat) : String :=
  "#%nlisp" ++ toString (5 + offset + 1)

def sampleInstantiationFresh5 : BindingInstantiation :=
  { sampleInstantiation with freshBase := 5 }

def generatedAtomBase0 : Atom := ⟨sampleGeneratedNameBase0 0, some 2,
  instantiateGeneratedToken 0 0⟩

def generatedAtomBase5 : Atom := ⟨sampleGeneratedNameBase5 0, some 2,
  instantiateGeneratedToken 5 0⟩

def generatedWitnessBase0 : BindingWitness sampleInstantiation
    (instantiateGeneratedToken 0 0) :=
  ⟨.generated 0, ⟨trivial, rfl⟩⟩

def generatedWitnessBase5 : BindingWitness sampleInstantiationFresh5
    (instantiateGeneratedToken 5 0) :=
  ⟨.generated 0, ⟨trivial, rfl⟩⟩

def classifyGeneratedTokenBase0 : (identity : Nat) →
    Option (BindingWitness sampleInstantiation identity)
  := fun identity =>
    if same : identity = instantiateGeneratedToken 0 0 then
      some (same ▸ generatedWitnessBase0)
    else none

def classifyGeneratedTokenBase5 : (identity : Nat) →
    Option (BindingWitness sampleInstantiationFresh5 identity)
  := fun identity =>
    if same : identity = instantiateGeneratedToken 5 0 then
      some (same ▸ generatedWitnessBase5)
    else none

def sharedGeneratedAtom : AbstractAtom :=
  ⟨"#%generated", some 2, .generated 0⟩

example : realizeAtomUsingGeneratedName sampleInstantiation
      sampleGeneratedNameBase0 sharedGeneratedAtom ≠
    realizeAtomUsingGeneratedName sampleInstantiation
      sampleGeneratedNameBase5 sharedGeneratedAtom := by
  intro equal
  have namesAgree := (realizeAtomUsingGeneratedName_eq_iff_at_generated
    sampleInstantiation sampleGeneratedNameBase0 sampleGeneratedNameBase5
    sharedGeneratedAtom 0 rfl).mp equal
  have namesDiffer : sampleGeneratedNameBase0 0 ≠ sampleGeneratedNameBase5 0 := by
    decide
  exact namesDiffer namesAgree

example : instantiateGeneratedToken 0 0 ≠ instantiateGeneratedToken 5 0 := by
  intro same
  have basesSame := (instantiateGeneratedToken_base_eq_iff 0 5 0).mp same
  omega

def generatedTreeBase0 : Tree :=
  .list [.atom generatedAtomBase0, .list [.atom generatedAtomBase0]]

def generatedTreeBase5 : Tree :=
  .list [.atom generatedAtomBase5, .list [.atom generatedAtomBase5]]

def sharedGeneratedTree : AbstractTree :=
  .list [.atom sharedGeneratedAtom, .list [.atom sharedGeneratedAtom]]

example :
    realizeAbstractTreeUsingGeneratedNames sampleInstantiation
        sampleGeneratedNameBase0 sharedGeneratedTree = generatedTreeBase0 ∧
      realizeAbstractTreeUsingGeneratedNames sampleInstantiationFresh5
        sampleGeneratedNameBase5 sharedGeneratedTree = generatedTreeBase5 := by
  apply checkedGeneratedTreeSharing_sound sampleInstantiation sampleInstantiationFresh5
    sampleGeneratedNameBase0 sampleGeneratedNameBase5
    classifyGeneratedTokenBase0 classifyGeneratedTokenBase5
    generatedTreeBase0 generatedTreeBase5 sharedGeneratedTree
  · simp [abstractTreeUsingGeneratedNames, abstractTreesUsingGeneratedNames,
      classifyGeneratedTokenBase0,
      generatedAtomBase0, generatedWitnessBase0, sampleGeneratedNameBase0,
      abstractAtomUsingGeneratedName, generatedTreeBase0, sharedGeneratedTree,
      sharedGeneratedAtom]
  · simp [abstractTreeUsingGeneratedNames, abstractTreesUsingGeneratedNames,
      classifyGeneratedTokenBase5,
      generatedAtomBase5, generatedWitnessBase5, sampleGeneratedNameBase5,
      sampleInstantiationFresh5, abstractAtomUsingGeneratedName,
      generatedTreeBase5, sharedGeneratedTree, sharedGeneratedAtom]

def malformedGeneratedAtom : Atom := ⟨"#%nlisp999", some 2,
  instantiateGeneratedToken 0 0⟩

example : abstractTreeUsingGeneratedNames sampleInstantiation
    sampleGeneratedNameBase0 classifyGeneratedTokenBase0
    (.atom malformedGeneratedAtom) = none := by
  have wrongName : "#%nlisp999" ≠ "#%nlisp" ++ toString 1 := by decide
  simp [abstractTreeUsingGeneratedNames, classifyGeneratedTokenBase0,
    malformedGeneratedAtom, sampleGeneratedNameBase0, generatedWitnessBase0,
    wrongName]

/-- Different concrete generated names and token IDs abstract to one
generated-offset atom, then each environment realizes its own spelling and
identity again. -/
example :
    abstractAtomUsingGeneratedName sampleInstantiation
      generatedAtomBase0 generatedWitnessBase0 =
    abstractAtomUsingGeneratedName sampleInstantiationFresh5
      generatedAtomBase5 generatedWitnessBase5 := rfl

example :
    realizeAtomUsingGeneratedName sampleInstantiation sampleGeneratedNameBase0
      (abstractAtomUsingGeneratedName sampleInstantiation
        generatedAtomBase0 generatedWitnessBase0) = generatedAtomBase0 := by
  apply realizeAtomUsingGeneratedName_abstractAtomUsingGeneratedName
  intro offset same
  cases same
  rfl

example :
    realizeAtomUsingGeneratedName sampleInstantiationFresh5 sampleGeneratedNameBase5
      (abstractAtomUsingGeneratedName sampleInstantiationFresh5
        generatedAtomBase5 generatedWitnessBase5) = generatedAtomBase5 := by
  apply realizeAtomUsingGeneratedName_abstractAtomUsingGeneratedName
  intro offset same
  cases same
  rfl

def classifySampleToken : (identity : Nat) →
    Option (BindingWitness sampleInstantiation identity)
  | 4 => some externalZeroWitness
  | _ => none

def externalTree : Tree := .list [.atom externalAtom, .atom externalAtom]

example : abstractTreeUsing sampleInstantiation classifySampleToken externalTree =
    some (.list [.atom ⟨"v", some 2, .external 0⟩,
                 .atom ⟨"v", some 2, .external 0⟩]) := rfl

example : realizeAbstractTree sampleInstantiation
    (.list [.atom ⟨"v", some 2, .external 0⟩,
            .atom ⟨"v", some 2, .external 0⟩]) = externalTree := by
  exact realizeAbstractTree_abstractTreeUsing sampleInstantiation
    classifySampleToken externalTree
    (.list [.atom ⟨"v", some 2, .external 0⟩,
            .atom ⟨"v", some 2, .external 0⟩]) rfl

example : realizeAbstractTree sampleInstantiation
    (.list [.atom ⟨"v", some 2, .external 0⟩,
            .atom ⟨"v", some 2, .external 0⟩]) = externalTree := rfl

#print axioms BindingInstantiation.realize_injective_on_valid
#print axioms realizeAtom_abstractAtomUsing
#print axioms realizeAtomUsingGeneratedName_abstractAtomUsingGeneratedName
#print axioms realizeAtomUsingGeneratedName_eq_iff_at_generated
#print axioms realizeAbstractTree_abstractTreeUsing
#print axioms realizeAbstractTreeUsingGeneratedNames_abstractTreeUsingGeneratedNames
#print axioms checkedGeneratedTreeSharing_sound
#print axioms realizeAbstractTreeUsingGeneratedNames_eq_iff_agreeOnTree
#print axioms realizeAbstractTreeUsingGeneratedNames_eq_iff_bindingsAgreeOnTree
#print axioms bindingRealizationsAgreeOnTree_iff_reuseRequirements
#print axioms realizeAbstractTreeUsingGeneratedNames_eq_iff_reuseRequirements
#print axioms BindingInterface.realizationRequirements_of_tree_coverage
#print axioms BindingInterface.realizations_equal_of_tree_coverage
#print axioms checkInterfaceTreeBindingCoverage_sound
#print axioms checkInterfaceTreeBindingCoverage_complete
#print axioms checkInterfaceTreeBindingCoverage_eq_true_iff
#print axioms checkInterfaceForAbstractTree_eq_true_iff
#print axioms checkInterfaceForAbstractTree_sound
#print axioms BindingInterface.realizations_equal_of_checked_abstract_tree
#print axioms scopePathPrefixBool_eq_true_iff
#print axioms scopePathPrefix_refl
#print axioms scopePathPrefix_trans

example (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract arguments result) :
    interface.checkMacroContract contract = true ↔
      interface.inputContractsWellFormedBool = true ∧
        interface.inputTypes = arguments ∧ interface.outputType = result :=
  interface.checkMacroContract_eq_true_iff contract

example (contracts : List HoleContract) (inputTypes : List NLisp.TypedExpansion.Ty) :
    checkHoleContractsAgainstInputs contracts inputTypes = true ↔
      contracts.map HoleContract.slot = List.range inputTypes.length ∧
        contracts.map HoleContract.type = inputTypes :=
  checkHoleContractsAgainstInputs_eq_true_iff contracts inputTypes

example (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (uses : List TypedBindingUse) (tree : AbstractTree) :
    checkInterfaceForTypedTree interface contract uses tree = true ↔
      checkInterfaceStructure interface = true ∧
      (interface.inputContractsWellFormedBool = true ∧
        interface.inputTypes = arguments ∧ interface.outputType = result) ∧
      TypedBindingUsesAdmitted interface uses ∧
      interfaceCoversAbstractTreeBindings interface tree :=
  checkInterfaceForTypedTree_eq_true_iff interface contract uses tree

example (interface : BindingInterface) (instantiation : BindingInstantiation)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (uses : List TypedScopedBindingUse) (tree : AbstractTree) :
    checkInterfaceForResolvedTypedTree interface instantiation contract uses tree = true ↔
      checkInterfaceStructure interface = true ∧
      (interface.inputContractsWellFormedBool = true ∧
        interface.inputTypes = arguments ∧ interface.outputType = result) ∧
      ScopedTypedBindingUsesValid interface instantiation uses ∧
      interfaceCoversAbstractTreeBindings interface tree :=
  checkInterfaceForResolvedTypedTree_eq_true_iff interface instantiation contract uses tree

def repeatedGeneratedAbstractTree : AbstractTree :=
  .list [.atom ⟨"g", none, .generated 0⟩,
    .list [.atom ⟨"g", none, .generated 0⟩]]

/-- The tree theorem makes the per-offset necessity visible across nested
syntax: changing the scheduled spelling at offset zero prevents equal
realizations even though the abstract tree is shared. -/
example : ¬ (realizeAbstractTreeUsingGeneratedNames sampleInstantiation
    sampleGeneratedNameBase0 repeatedGeneratedAbstractTree =
  realizeAbstractTreeUsingGeneratedNames sampleInstantiation
    sampleGeneratedNameBase5 repeatedGeneratedAbstractTree) := by
  intro realizedEqual
  have namesAgree :=
    (realizeAbstractTreeUsingGeneratedNames_eq_iff_agreeOnTree sampleInstantiation
      sampleGeneratedNameBase0 sampleGeneratedNameBase5 repeatedGeneratedAbstractTree).mp
      realizedEqual
  simp [generatedNamesAgreeOnTree, repeatedGeneratedAbstractTree,
    sampleGeneratedNameBase0, sampleGeneratedNameBase5] at namesAgree
  exact (by decide : "#%nlisp" ++ toString 1 ≠ "#%nlisp" ++ toString 6)
    namesAgree

def sampleInstantiationShiftedExternal : BindingInstantiation where
  freshBase := sampleInstantiation.freshBase
  externalIdentity := fun slot => 3 * slot + 7
  rigidIdentities := sampleInstantiation.rigidIdentities
  external_injective := by
    intro left right equal
    exact Nat.mul_left_cancel (by decide : 0 < 3)
      (Nat.add_right_cancel equal)
  external_source_class := by
    intro slot
    simp [Nat.add_mod, Nat.mul_mod]
  rigid_source_class := sampleInstantiation.rigid_source_class
  external_rigid_disjoint := by
    intro slot identity member
    have identityEq : identity = 1 := by simpa [sampleInstantiation] using member
    subst identity
    change 3 * slot + 7 ≠ 1
    omega

/-- Token identity also carries indispensable reuse information: changing
either the generated fresh base or the external-slot realization prevents the
same abstract tree from realizing identically. -/
example : ¬ (realizeAbstractTreeUsingGeneratedNames sampleInstantiation
    sampleGeneratedNameBase0 repeatedGeneratedAbstractTree =
  realizeAbstractTreeUsingGeneratedNames sampleInstantiationFresh5
    sampleGeneratedNameBase0 repeatedGeneratedAbstractTree) := by
  intro realizedEqual
  have compatible :=
    (realizeAbstractTreeUsingGeneratedNames_eq_iff_reuseRequirements
      sampleInstantiation sampleInstantiationFresh5 sampleGeneratedNameBase0
      sampleGeneratedNameBase0 repeatedGeneratedAbstractTree).mp realizedEqual
  simp [realizationRequirementsAgreeOnTree, repeatedGeneratedAbstractTree,
    sampleInstantiation, sampleInstantiationFresh5, BindingInstantiation.realize,
    instantiateGeneratedToken, freshToken] at compatible

def externalAbstractTree : AbstractTree :=
  .list [.atom ⟨"v", some 2, .external 0⟩]

example : ¬ (realizeAbstractTreeUsingGeneratedNames sampleInstantiation
    sampleGeneratedNameBase0 externalAbstractTree =
  realizeAbstractTreeUsingGeneratedNames sampleInstantiationShiftedExternal
    sampleGeneratedNameBase0 externalAbstractTree) := by
  intro realizedEqual
  have compatible :=
    (realizeAbstractTreeUsingGeneratedNames_eq_iff_reuseRequirements
      sampleInstantiation sampleInstantiationShiftedExternal sampleGeneratedNameBase0
      sampleGeneratedNameBase0 externalAbstractTree).mp realizedEqual
  simp [realizationRequirementsAgreeOnTree, externalAbstractTree,
    sampleInstantiation, sampleInstantiationShiftedExternal,
    BindingInstantiation.realize, sampleGeneratedNameBase0,
    instantiateGeneratedToken, freshToken] at compatible

def reuseInterfaceExample : BindingInterface where
  ruleDependencies := []
  holeContracts := []
  externalBindings := [⟨0, "v", .integer, some 2, []⟩]
  rigidBindings := []
  generated := ⟨1, [⟨0, "g", .integer, []⟩]⟩
  inputTypes := []
  outputType := .integer

def reuseInterfaceMissingExternal : BindingInterface :=
  { reuseInterfaceExample with externalBindings := [] }

def reuseInterfaceTreeExample : AbstractTree :=
  .list [.atom ⟨"v", some 2, .external 0⟩,
    .atom ⟨"g", none, .generated 0⟩]

def reuseInterfaceMacroContract :
    NLisp.TypedExpansion.MacroContract [] .integer := ⟨.int 5⟩

example : checkInterfaceStructure reuseInterfaceExample = true := by decide

example : checkInterfaceTreeBindingCoverage reuseInterfaceExample
    reuseInterfaceTreeExample = true := by
  simp [checkInterfaceTreeBindingCoverage, checkInterfaceTreeBindingCoverageList,
    reuseInterfaceExample, reuseInterfaceTreeExample]

example (interface : BindingInterface) (tree : AbstractTree) :
    checkInterfaceTreeBindingCoverage interface tree = true ↔
      interfaceCoversAbstractTreeBindings interface tree :=
  checkInterfaceTreeBindingCoverage_eq_true_iff interface tree

example (interface : BindingInterface) (tree : AbstractTree) :
    checkInterfaceForAbstractTree interface tree = true ↔
      checkInterfaceStructure interface = true ∧
        interfaceCoversAbstractTreeBindings interface tree :=
  checkInterfaceForAbstractTree_eq_true_iff interface tree

theorem reuseInterfaceTreeAccepted : checkInterfaceForAbstractTree
    reuseInterfaceExample reuseInterfaceTreeExample = true := by
  rw [checkInterfaceForAbstractTree, Bool.and_eq_true]
  constructor
  · decide
  · simp [checkInterfaceTreeBindingCoverage, checkInterfaceTreeBindingCoverageList,
      reuseInterfaceExample, reuseInterfaceTreeExample]

example : checkInterfaceStructure reuseInterfaceMissingExternal = true := by
  decide

example : checkInterfaceTreeBindingCoverage reuseInterfaceMissingExternal
    reuseInterfaceTreeExample = false := by
  simp [checkInterfaceTreeBindingCoverage, checkInterfaceTreeBindingCoverageList,
    reuseInterfaceMissingExternal, reuseInterfaceExample, reuseInterfaceTreeExample]

example : checkInterfaceForAbstractTree reuseInterfaceMissingExternal
    reuseInterfaceTreeExample = false := by
  have structural : checkInterfaceStructure reuseInterfaceMissingExternal = true := by
    decide
  have coverage : checkInterfaceTreeBindingCoverage reuseInterfaceMissingExternal
      reuseInterfaceTreeExample = false := by
    simp [checkInterfaceTreeBindingCoverage, checkInterfaceTreeBindingCoverageList,
      reuseInterfaceMissingExternal, reuseInterfaceExample, reuseInterfaceTreeExample]
  simp [checkInterfaceForAbstractTree, structural, coverage]

/-- The interface-backed sufficiency theorem consumes actual slot and binder
entries, rather than an unchecked statement that two trees are compatible. -/
example : realizeAbstractTreeUsingGeneratedNames sampleInstantiation
    (fun _ => "g") reuseInterfaceTreeExample =
  realizeAbstractTreeUsingGeneratedNames sampleInstantiation
    (fun _ => "g") reuseInterfaceTreeExample := by
  apply BindingInterface.realizations_equal_of_checked_abstract_tree
    reuseInterfaceExample sampleInstantiation sampleInstantiation
    (fun _ => "g") (fun _ => "g") reuseInterfaceTreeExample
    reuseInterfaceTreeAccepted
  · intro binding _
    rfl
  · intro binding member
    simp [reuseInterfaceExample] at member
    subst binding
    rfl
  · intro binding member
    simp [reuseInterfaceExample] at member
    subst binding
    rfl
  · intro _
    rfl

example : instantiateGeneratedToken 0 1 ≠ instantiateGeneratedToken 2 0 := by
  apply disjoint_generated_intervals_either_order 0 2 2 1
  · exact Or.inl (by decide)
  · decide
  · decide

example : instantiateGeneratedToken 2 0 ≠ instantiateGeneratedToken 0 1 := by
  apply disjoint_generated_intervals_either_order 2 1 0 2
  · exact Or.inr (by decide)
  · decide
  · decide

example : instantiateGeneratedToken 7 3 ≠ instantiateGeneratedToken 7 4 := by
  apply generated_offsets_no_collision
  decide

example : scopePathPrefixBool [2, 1] [2, 1, 4] = true := rfl

example : ScopePathPrefix [2, 1] [2, 1, 4] := by
  exact (scopePathPrefixBool_eq_true_iff [2, 1] [2, 1, 4]).mp rfl

example : ScopePathPrefix [2, 1, 4] [2, 1, 4] :=
  scopePathPrefix_refl [2, 1, 4]

example : ScopePathPrefix [2] [2, 1, 4] :=
  scopePathPrefix_trans (by decide : ScopePathPrefix [2] [2, 1])
    (by decide : ScopePathPrefix [2, 1] [2, 1, 4])

example : scopePathPrefixBool [2, 3] [2, 1, 4] = false := rfl

example : scopePathPrefixBool [2, 1, 4] [2, 1] = false := rfl

def visibleExternalUse : TypedBindingUse :=
  ⟨.external 0, "v", .integer, some 2, [3, 1]⟩

def realizedExternalUseScope : NLisp.ScopedSyntax.Scope := [⟨4, .integer⟩]

def realizedExternalUseValue : NLisp.ScopedSyntax.Var
    (NLisp.ScopedSyntax.types realizedExternalUseScope) .integer := .zero

def realizedExternalScopedUse : TypedScopedBindingUse :=
  ⟨visibleExternalUse, realizedExternalUseScope, realizedExternalUseValue⟩

def hiddenExternalUse : TypedBindingUse :=
  ⟨.external 0, "v", .integer, some 2, [4]⟩

def reuseInterfaceHiddenScope : BindingInterface :=
  { reuseInterfaceExample with
    externalBindings := [⟨0, "v", .integer, some 2, [5]⟩] }

set_option maxRecDepth 2048 in
example : checkInterfaceForTypedTree reuseInterfaceExample
    reuseInterfaceMacroContract [visibleExternalUse] reuseInterfaceTreeExample = true := by
  decide

set_option maxRecDepth 2048 in
example : checkInterfaceForTypedTree reuseInterfaceHiddenScope
    reuseInterfaceMacroContract [hiddenExternalUse] reuseInterfaceTreeExample = false := by
  decide

def typedResolutionScope : NLisp.ScopedSyntax.Scope :=
  [⟨101, .integer⟩, ⟨102, .boolean⟩]

def typedBooleanVariable : NLisp.ScopedSyntax.Var
    (NLisp.ScopedSyntax.types typedResolutionScope) .boolean := .succ .zero

def typedIntegerVariable : NLisp.ScopedSyntax.Var
    (NLisp.ScopedSyntax.types typedResolutionScope) .integer := .zero

def typedOccurrenceExpr : NLisp.TypedExpansion.Expr
    [.integer, .boolean] .integer :=
  .ite (.var (.succ .zero)) (.var .zero) (.var .zero)

def typedLambdaOccurrenceExpr : NLisp.TypedExpansion.Expr
    [.integer] (.fn .integer .integer) := .lam (.var .zero)

def nestedVisibilityInterface : BindingInterface :=
  { reuseInterfaceExample with
    externalBindings := [⟨0, "v", .integer, some 2, [3]⟩] }

example : checkTypedBindingUse reuseInterfaceExample visibleExternalUse = true := by
  decide

set_option maxRecDepth 2048 in
example : checkInterfaceForResolvedTypedTree reuseInterfaceExample sampleInstantiation
    reuseInterfaceMacroContract [realizedExternalScopedUse] reuseInterfaceTreeExample = true := by
  decide

example : checkInterfaceForResolvedTypedTree reuseInterfaceExample sampleInstantiation
    reuseInterfaceMacroContract
    [⟨visibleExternalUse, [⟨101, .integer⟩], .zero⟩]
    reuseInterfaceTreeExample = false := by
  decide

example : checkTypedBindingUse nestedVisibilityInterface hiddenExternalUse = false := by
  decide

example : reuseInterfaceExample.AdmitsTypedBindingUse visibleExternalUse := by
  exact checkTypedBindingUse_sound reuseInterfaceExample visibleExternalUse (by decide)

example : checkTypedBindingUse reuseInterfaceExample
    ⟨.external 0, "v", .boolean, some 2, [3]⟩ = false := by
  decide

example : checkTypedBindingUse reuseInterfaceExample
    ⟨.external 0, "v", .integer, some 9, [3]⟩ = false := by
  decide

example : checkTypedBindingUseRealization sampleInstantiation
    visibleExternalUse 4 = true := by decide

example : checkTypedBindingUseRealization sampleInstantiation
    visibleExternalUse 7 = false := by decide

example : checkTypedBindingUseRealization sampleInstantiation
    ⟨.generated 0, "g", .integer, none, [3]⟩ 5 = true := by decide

example : checkTypedBindingUseRealization sampleInstantiation
    ⟨.rigid 1, "r", .integer, some 1, []⟩ 1 = true := by decide

example : checkTypedBindingUseRealization sampleInstantiation
    ⟨.builtin 0, "+", .integer, none, []⟩ 0 = true := by decide

#print axioms checkTypedBindingUseRealization_eq_true_iff
#print axioms typedBindingUse_witness_of_realization_check

example : checkTypedBindingUseAtIdentity reuseInterfaceExample sampleInstantiation
    visibleExternalUse 4 = true := by decide

example : checkTypedBindingUseAtIdentity reuseInterfaceExample sampleInstantiation
    visibleExternalUse 7 = false := by decide

example : checkTypedBindingUseAtIdentity nestedVisibilityInterface sampleInstantiation
    hiddenExternalUse 4 = false := by decide

example : resolveScopedVariable typedResolutionScope
    typedBooleanVariable = ⟨102, .boolean⟩ := rfl

example : resolveScopedVariable typedResolutionScope
    typedIntegerVariable = ⟨101, .integer⟩ := rfl

example : collectTypedVariableOccurrences [] typedOccurrenceExpr =
    [⟨[.integer, .boolean], .boolean, [0], .succ .zero⟩,
      ⟨[.integer, .boolean], .integer, [1], .zero⟩,
      ⟨[.integer, .boolean], .integer, [2], .zero⟩] := rfl

example : collectTypedVariableOccurrences [] typedLambdaOccurrenceExpr =
    [⟨[.integer, .integer], .integer, [0], .zero⟩] := rfl

def totalTypedOccurrenceResolver (occurrence : TypedVariableOccurrence) :
    Option (TypedOccurrenceResolution occurrence) := some {
  binding := .external 0
  name := "v"
  origin := some 2
  scope := occurrence.context.map (fun type => ⟨4, type⟩)
  scopeTypesMatch := by
    simp [NLisp.ScopedSyntax.types, Function.comp_def]
}

example : (resolveTypedVariableOccurrences totalTypedOccurrenceResolver
    (collectTypedVariableOccurrences [] typedOccurrenceExpr)).isSome = true := rfl

def typedResolvedOccurrences :=
  (resolveTypedVariableOccurrences totalTypedOccurrenceResolver
    (collectTypedVariableOccurrences [] typedOccurrenceExpr)).get (by rfl)

example : typedResolvedOccurrences.map Prod.fst =
    collectTypedVariableOccurrences [] typedOccurrenceExpr :=
  resolveTypedVariableOccurrences_first_projection totalTypedOccurrenceResolver
    (collectTypedVariableOccurrences [] typedOccurrenceExpr)
    typedResolvedOccurrences rfl

-- The production assembler constructs the match when branch result types agree.
example :
    NLisp.MacroContractPreservation.assembleTypedOptionMatch
      (.none : NLisp.TypedExpansion.Expr [] (.option .integer))
      (some ⟨.integer, .int 0⟩)
      (some ⟨.integer, .var .zero⟩) =
      some ⟨.integer,
        .matchOption (.none : NLisp.TypedExpansion.Expr [] (.option .integer))
          (.int 0) (.var .zero)⟩ := by
  rfl

-- A branch-result type mismatch is rejected before a typed match can be built.
example :
    NLisp.MacroContractPreservation.assembleTypedOptionMatch
      (.none : NLisp.TypedExpansion.Expr [] (.option .integer))
      (some ⟨.integer, .int 0⟩)
      (some ⟨.boolean, .bool true⟩) = none := by
  rfl

def matchOptionPathExpr : NLisp.TypedExpansion.Expr [] .integer :=
  .matchOption (.none) (.int 0) (.var .zero)

def matchOptionSourceTree : NLisp.CMacroCopy.Tree := .list
  [.atom ⟨"match", none, 0⟩,
    .atom ⟨"option", some 13, 207⟩,
    .list [.list [.atom ⟨"None", none, 0⟩], .atom ⟨"0", none, 0⟩],
    .list [.list [.atom ⟨"Some", none, 0⟩, .atom ⟨"value", none, 208⟩],
      .atom ⟨"v", some 14, 209⟩]]
def matchOptionScrutineeTree : NLisp.CMacroCopy.Tree :=
  .atom ⟨"option", some 13, 207⟩
def matchOptionNoneTree : NLisp.CMacroCopy.Tree := .atom ⟨"0", none, 0⟩
def matchOptionSomeTree : NLisp.CMacroCopy.Tree := .atom ⟨"v", some 14, 209⟩

example : collectTypedVariableOccurrences [] matchOptionPathExpr =
    [⟨[.integer], .integer, [2], .zero⟩] := rfl

example : termAtPath matchOptionPathExpr.erase [2] =
    some (.var 0) := rfl

example (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [] matchOptionPathExpr) :
    (∃ suffix,
      occurrence.path = [0] ++ suffix ∧
      NLisp.CExpansion.treeAtPath matchOptionSourceTree ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath matchOptionScrutineeTree suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath matchOptionSourceTree ([2, 1] ++ suffix) =
        NLisp.CExpansion.treeAtPath matchOptionNoneTree suffix) ∨
    (∃ suffix,
      occurrence.path = [2] ++ suffix ∧
      NLisp.CExpansion.treeAtPath matchOptionSourceTree ([3, 1] ++ suffix) =
        NLisp.CExpansion.treeAtPath matchOptionSomeTree suffix) := by
  exact collectTypedMatchOption_occurrence_paths_align_source matchOptionSourceTree
    matchOptionScrutineeTree matchOptionNoneTree matchOptionSomeTree rfl rfl rfl
    .none (.int 0) (.var .zero) occurrence member

#print axioms resolveTypedVariableOccurrences_first_projection
#print axioms readTyped_eq_of_same_atom_name
#print axioms lookupTyped_nameEntries_resolves_to_identity
#print axioms lookupTyped_nameEntries_findName_identity
#print axioms lookupTyped_nameEntries_findName_index
#print axioms readTyped_atom_nameEntry_identity
#print axioms readTyped_atom_nameEntry_index
#print axioms readTyped_atom_variable_result_selects_entry
#print axioms readTyped_atom_variable_result_selects_entry_and_identity
#print axioms readTyped_atom_result_matches_accepted_site
#print axioms readTyped_identity_of_walked_atom_site
#print axioms typedNameEntryAtVar
#print axioms resolveTypedOccurrenceFromEntries_isSome
#print axioms resolveTypedOccurrenceFromEntries_selected
#print axioms collectTypedVariableOccurrences_add_two_vars
#print axioms readTyped_add_of_variable_operands
#print axioms collectTypedVariableOccurrences_ite_three_vars
#print axioms collectTypedVariableOccurrences_paths_extend_base
#print axioms collectTypedVariableOccurrences_path_length_ge_base
#print axioms collectTypedVariableOccurrences_paths_pairwise_distinct
#print axioms collectTypedVariableOccurrences_erasure_selects_variable
#print axioms NLisp.CExpansion.treeAtPath_append
#print axioms NLisp.CExpansion.treeAtPath_append_eq_of_selected
#print axioms collectTypedAddition_occurrence_paths_align_source
#print axioms collectTypedBinaryApplication_occurrence_paths_align_source
#print axioms collectTypedUnaryApplication_occurrence_paths_align_source
#print axioms collectTypedMatchOption_occurrence_paths_align_source
#print axioms collectTypedMatchOption_occurrence_paths_align_abstract
#print axioms readTyped_not_of_variable_operand
#print axioms readTyped_toFloat_of_variable_operand

example (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [4, 7]
      typedOccurrenceExpr) :
    ∃ suffix, occurrence.path = [4, 7] ++ suffix :=
  collectTypedVariableOccurrences_paths_extend_base [4, 7]
    typedOccurrenceExpr occurrence member

example (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [4, 7]
      typedOccurrenceExpr) :
    2 ≤ occurrence.path.length :=
  collectTypedVariableOccurrences_path_length_ge_base [4, 7]
    typedOccurrenceExpr occurrence member

example : collectTypedVariableOccurrences [4, 7] typedOccurrenceExpr =
    [⟨[.integer, .boolean], .boolean, [4, 7, 0], .succ .zero⟩,
     ⟨[.integer, .boolean], .integer, [4, 7, 1], .zero⟩,
     ⟨[.integer, .boolean], .integer, [4, 7, 2], .zero⟩] := rfl

example : PairwiseDistinctBy
    (fun occurrence : TypedVariableOccurrence => occurrence.path)
    (collectTypedVariableOccurrences [] typedOccurrenceExpr) :=
  collectTypedVariableOccurrences_paths_pairwise_distinct [] typedOccurrenceExpr

example : collectTypedVariableOccurrences []
    (.ite (.var (.zero : NLisp.TypedExpansion.Var
        [.boolean, .integer, .integer] .boolean))
      (.var (.succ (.zero : NLisp.TypedExpansion.Var
        [.integer, .integer] .integer)))
      (.var (.succ (.succ (.zero : NLisp.TypedExpansion.Var
        [.integer] .integer))))) =
    [⟨[.boolean, .integer, .integer], .boolean, [0], .zero⟩,
     ⟨[.boolean, .integer, .integer], .integer, [1], .succ .zero⟩,
     ⟨[.boolean, .integer, .integer], .integer, [2], .succ (.succ .zero)⟩] := by
  exact collectTypedVariableOccurrences_ite_three_vars .zero
    (.succ .zero) (.succ (.succ .zero))

def shadowedNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"x", 11, 0⟩, ⟨"x", 22, 0⟩]

example : ∃ value : NLisp.TypedExpansion.Var
    (NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        shadowedNameEntries)) NLisp.TypedExpansion.Ty.integer,
    NLisp.MacroContractPreservation.lookupTyped "x"
      (typedEnvironmentOfNameEntries
        (fun _ => NLisp.TypedExpansion.Ty.integer) shadowedNameEntries) =
        some ⟨.integer, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
          shadowedNameEntries) value = 11 := by
  exact lookupTyped_nameEntries_findName_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) shadowedNameEntries "x" ⟨"x", 11, 0⟩
    (by rfl)

example : ∃ value : NLisp.TypedExpansion.Var
    (NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        [⟨"v", 103, 0⟩])) NLisp.TypedExpansion.Ty.integer,
    NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries
        (fun _ => NLisp.TypedExpansion.Ty.integer) [⟨"v", 103, 0⟩])
      (.atom ⟨"v", some 2, 103⟩) = some ⟨.integer, .var value⟩ ∧
      NLisp.ScopedSyntax.bindingId
        (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
          [⟨"v", 103, 0⟩]) value = 103 := by
  apply readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) [⟨"v", 103, 0⟩]
    ⟨"v", some 2, 103⟩ ⟨"v", 103, 0⟩
  · rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

example : ∃ value : NLisp.TypedExpansion.Var
    (NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩])) NLisp.TypedExpansion.Ty.integer,
    NLisp.MacroContractPreservation.readTyped
      (typedEnvironmentOfNameEntries
        (fun _ => NLisp.TypedExpansion.Ty.integer)
        [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩])
      (.atom ⟨"v", some 5, 103⟩) = some ⟨.integer, .var value⟩ ∧
    resolveTypedOccurrenceFromEntries
      ⟨[.integer, .integer], .integer, [1], value⟩
      (fun _ => .integer) [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩] rfl
      (fun _ => .external 33) (fun _ => some 5) =
        some ⟨.external 33, "v", some 5,
          NLisp.CNameResolution.scope (fun _ => .integer)
            [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩], rfl⟩ := by
  obtain ⟨value, read, indexed⟩ := readTyped_atom_nameEntry_index
    (fun _ => NLisp.TypedExpansion.Ty.integer)
    [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩] ⟨"v", some 5, 103⟩ ⟨"v", 103, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  refine ⟨value, read, ?_⟩
  exact resolveTypedOccurrenceFromEntries_selected
    ⟨[.integer, .integer], .integer, [1], value⟩ (fun _ => .integer)
    [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩] rfl (fun _ => .external 33)
    (fun _ => some 5) ⟨"v", 103, 0⟩ indexed

def addOperandNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"v", 103, 0⟩, ⟨"w", 104, 0⟩]

def addOperandEnvironment := typedEnvironmentOfNameEntries
  (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries

def notOperandNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"b", 205, 0⟩]

def notOperandEnvironment := typedEnvironmentOfNameEntries
  (fun _ => NLisp.TypedExpansion.Ty.boolean) notOperandNameEntries

def toFloatOperandNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"n", 206, 0⟩]

def toFloatOperandEnvironment := typedEnvironmentOfNameEntries
  (fun _ => NLisp.TypedExpansion.Ty.integer) toFloatOperandNameEntries

def addOperandTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"+", none, 0⟩,
    .atom ⟨"v", some 8, 103⟩,
    .atom ⟨"w", some 9, 104⟩]

def readerAtomNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"v", 103, 0⟩, ⟨"v", 22, 0⟩]

def readerAtomExample : NLisp.CMacroCopy.Atom := ⟨"v", none, 501⟩

def readerAtomEnvironment := typedEnvironmentOfNameEntries
  (fun _ => NLisp.TypedExpansion.Ty.integer) readerAtomNameEntries

example : ∃ value : NLisp.TypedExpansion.Var
    (NLisp.ScopedSyntax.types
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        readerAtomNameEntries)) NLisp.TypedExpansion.Ty.integer,
    NLisp.MacroContractPreservation.readTyped readerAtomEnvironment
      (.atom readerAtomExample) = some ⟨.integer, .var value⟩ ∧
    readerAtomNameEntries.get? value.index = some ⟨"v", 103, 0⟩ := by
  refine ⟨.zero, ?_, ?_⟩
  · rfl
  · exact readTyped_atom_variable_result_selects_entry
      (fun _ => NLisp.TypedExpansion.Ty.integer) readerAtomNameEntries
      readerAtomExample ⟨"v", 103, 0⟩ .zero (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by rfl)

example : NLisp.ScopedSyntax.bindingId
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        readerAtomNameEntries) (.zero : NLisp.TypedExpansion.Var
          (NLisp.ScopedSyntax.types
            (NLisp.CNameResolution.scope
              (fun _ => NLisp.TypedExpansion.Ty.integer) readerAtomNameEntries))
          NLisp.TypedExpansion.Ty.integer) = 103 ∧
    readerAtomNameEntries.get? 0 = some ⟨"v", 103, 0⟩ := by
  exact readTyped_atom_variable_result_selects_entry_and_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) readerAtomNameEntries
    readerAtomExample ⟨"v", 103, 0⟩ .zero (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rfl)

def readerAtomSite : NLisp.CBindingWalk.Site :=
  ⟨"v", 103, readerAtomNameEntries, readerAtomNameEntries⟩

example : NLisp.ScopedSyntax.bindingId
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        readerAtomSite.environment) (.zero : NLisp.TypedExpansion.Var
          (NLisp.ScopedSyntax.types
            (NLisp.CNameResolution.scope
              (fun _ => NLisp.TypedExpansion.Ty.integer) readerAtomSite.environment))
          NLisp.TypedExpansion.Ty.integer) = readerAtomSite.selected := by
  exact readTyped_atom_result_matches_accepted_site readerAtomSite
    readerAtomExample (fun _ => NLisp.TypedExpansion.Ty.integer) .integer .zero
    rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by rfl) (by rfl)

example : NLisp.ScopedSyntax.bindingId
      (NLisp.CNameResolution.scope (fun _ => NLisp.TypedExpansion.Ty.integer)
        readerAtomSite.environment) (.zero : NLisp.TypedExpansion.Var
          (NLisp.ScopedSyntax.types
            (NLisp.CNameResolution.scope
              (fun _ => NLisp.TypedExpansion.Ty.integer) readerAtomSite.environment))
          NLisp.TypedExpansion.Ty.integer) = 103 := by
  exact readTyped_identity_of_walked_atom_site 0 [] readerAtomNameEntries
    readerAtomExample 103 readerAtomSite
    (fun _ => NLisp.TypedExpansion.Ty.integer) .integer .zero
    (by decide) (by rfl) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by rfl)

def subOperandTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"-", none, 0⟩,
    .atom ⟨"v", some 8, 103⟩,
    .atom ⟨"w", some 9, 104⟩]

def ltOperandTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"<", none, 0⟩,
    .atom ⟨"v", some 8, 103⟩,
    .atom ⟨"w", some 9, 104⟩]

def notOperandTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"not", none, 0⟩, .atom ⟨"b", some 11, 205⟩]

def toFloatOperandTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"to-float", none, 0⟩, .atom ⟨"n", some 12, 206⟩]

def nestedPathTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"root", none, 0⟩,
    .list [.atom ⟨"nested", none, 0⟩]]

example : NLisp.CExpansion.treeAtPath nestedPathTree ([1] ++ [0]) =
    some (.atom ⟨"nested", none, 0⟩) := by
  rw [NLisp.CExpansion.treeAtPath_append]
  rfl

example (leftValue rightValue : NLisp.TypedExpansion.Var
    [.integer, .integer] .integer) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app (.builtin .add) (.var leftValue)) (.var rightValue))) :
    (∃ suffix,
      occurrence.path = [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath addOperandTree ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"v", some 8, 103⟩) suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath addOperandTree ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"w", some 9, 104⟩) suffix) :=
  collectTypedAddition_occurrence_paths_align_source addOperandTree
    (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩) rfl rfl
    (.var leftValue) (.var rightValue) occurrence member

example (leftValue rightValue : NLisp.TypedExpansion.Var
    [.integer, .integer] .integer) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app (.builtin .sub) (.var leftValue)) (.var rightValue))) :
    (∃ suffix,
      occurrence.path = [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath subOperandTree ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"v", some 8, 103⟩) suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath subOperandTree ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"w", some 9, 104⟩) suffix) := by
  exact collectTypedBinaryApplication_occurrence_paths_align_source
    subOperandTree (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩)
    rfl rfl (.builtin .sub) (by simp [collectTypedVariableOccurrences])
    (.var leftValue) (.var rightValue) occurrence member

example (leftValue rightValue : NLisp.TypedExpansion.Var
    [.integer, .integer] .integer) (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.app (.builtin .lt) (.var leftValue)) (.var rightValue))) :
    (∃ suffix,
      occurrence.path = [0, 1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath ltOperandTree ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"v", some 8, 103⟩) suffix) ∨
    (∃ suffix,
      occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath ltOperandTree ([2] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"w", some 9, 104⟩) suffix) := by
  exact collectTypedBinaryApplication_occurrence_paths_align_source
    ltOperandTree (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩)
    rfl rfl (.builtin .lt) (by simp [collectTypedVariableOccurrences])
    (.var leftValue) (.var rightValue) occurrence member

example (value : NLisp.TypedExpansion.Var [.boolean] .boolean)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .not) (.var value))) :
    ∃ suffix, occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath notOperandTree ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"b", some 11, 205⟩) suffix := by
  exact collectTypedUnaryApplication_occurrence_paths_align_source notOperandTree
    (.atom ⟨"b", some 11, 205⟩) rfl (.builtin .not)
    (by simp [collectTypedVariableOccurrences]) (.var value) occurrence member

example (value : NLisp.TypedExpansion.Var [.integer] .integer)
    (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences []
      (.app (.builtin .toFloat) (.var value))) :
    ∃ suffix, occurrence.path = [1] ++ suffix ∧
      NLisp.CExpansion.treeAtPath toFloatOperandTree ([1] ++ suffix) =
        NLisp.CExpansion.treeAtPath (.atom ⟨"n", some 12, 206⟩) suffix := by
  exact collectTypedUnaryApplication_occurrence_paths_align_source toFloatOperandTree
    (.atom ⟨"n", some 12, 206⟩) rfl (.builtin .toFloat)
    (by simp [collectTypedVariableOccurrences]) (.var value) occurrence member

example : ∃ value : NLisp.TypedExpansion.Var [.boolean] .boolean,
    NLisp.MacroContractPreservation.readTyped notOperandEnvironment notOperandTree =
      some ⟨.boolean, .app (.builtin .not) (.var value)⟩ ∧
    collectTypedVariableOccurrences []
      (.app (.builtin .not) (.var value)) =
        [⟨[.boolean], .boolean, [1], value⟩] ∧
    (∀ occurrence : TypedVariableOccurrence,
      occurrence ∈ collectTypedVariableOccurrences []
        (.app (.builtin .not) (.var value)) →
      ∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath notOperandTree ([1] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"b", some 11, 205⟩) suffix) := by
  obtain ⟨value, argumentRead, _⟩ := readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.boolean) notOperandNameEntries
    ⟨"b", some 11, 205⟩ ⟨"b", 205, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨value, ?_, rfl, ?_⟩
  · exact readTyped_not_of_variable_operand notOperandEnvironment
      (.atom ⟨"b", some 11, 205⟩) value argumentRead
  · intro occurrence member
    exact collectTypedUnaryApplication_occurrence_paths_align_source notOperandTree
      (.atom ⟨"b", some 11, 205⟩) rfl (.builtin .not)
      (by simp [collectTypedVariableOccurrences]) (.var value) occurrence member

example : ∃ value : NLisp.TypedExpansion.Var [.integer] .integer,
    NLisp.MacroContractPreservation.readTyped toFloatOperandEnvironment toFloatOperandTree =
      some ⟨.floating, .app (.builtin .toFloat) (.var value)⟩ ∧
    collectTypedVariableOccurrences []
      (.app (.builtin .toFloat) (.var value)) =
        [⟨[.integer], .integer, [1], value⟩] ∧
    (∀ occurrence : TypedVariableOccurrence,
      occurrence ∈ collectTypedVariableOccurrences []
        (.app (.builtin .toFloat) (.var value)) →
      ∃ suffix, occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath toFloatOperandTree ([1] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"n", some 12, 206⟩) suffix) := by
  obtain ⟨value, argumentRead, _⟩ := readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) toFloatOperandNameEntries
    ⟨"n", some 12, 206⟩ ⟨"n", 206, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨value, ?_, rfl, ?_⟩
  · exact readTyped_toFloat_of_variable_operand toFloatOperandEnvironment
      (.atom ⟨"n", some 12, 206⟩) value argumentRead
  · intro occurrence member
    exact collectTypedUnaryApplication_occurrence_paths_align_source toFloatOperandTree
      (.atom ⟨"n", some 12, 206⟩) rfl (.builtin .toFloat)
      (by simp [collectTypedVariableOccurrences]) (.var value) occurrence member

example : ∃ leftValue rightValue,
    NLisp.MacroContractPreservation.readTyped addOperandEnvironment addOperandTree =
      some ⟨.integer,
        .app (.app (.builtin .add) (.var leftValue)) (.var rightValue)⟩ ∧
    NLisp.CExpansion.treeAtPath addOperandTree [1] =
      some (.atom ⟨"v", some 8, 103⟩) ∧
    NLisp.CExpansion.treeAtPath addOperandTree [2] =
      some (.atom ⟨"w", some 9, 104⟩) ∧
    collectTypedVariableOccurrences []
      (.app (.app (.builtin .add) (.var leftValue)) (.var rightValue)) =
        [⟨[.integer, .integer], .integer, [0, 1], leftValue⟩,
         ⟨[.integer, .integer], .integer, [1], rightValue⟩] ∧
    (∀ occurrence : TypedVariableOccurrence,
      occurrence ∈ collectTypedVariableOccurrences []
        (.app (.app (.builtin .add) (.var leftValue)) (.var rightValue)) →
      (∃ suffix,
        occurrence.path = [0, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath addOperandTree ([1] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"v", some 8, 103⟩) suffix) ∨
      (∃ suffix,
        occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath addOperandTree ([2] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"w", some 9, 104⟩) suffix)) := by
  obtain ⟨leftValue, leftRead, _leftIdentity⟩ :=
    readTyped_atom_nameEntry_identity
      (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries
      ⟨"v", some 8, 103⟩ ⟨"v", 103, 0⟩ (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  obtain ⟨rightValue, rightRead, _rightIdentity⟩ :=
    readTyped_atom_nameEntry_identity
      (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries
      ⟨"w", some 9, 104⟩ ⟨"w", 104, 0⟩ (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  refine ⟨leftValue, rightValue, ?_, ?_, ?_, ?_, ?_⟩
  · exact readTyped_add_of_variable_operands addOperandEnvironment
      (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩)
      leftValue rightValue leftRead rightRead
  · rfl
  · rfl
  · exact collectTypedVariableOccurrences_add_two_vars leftValue rightValue
  · intro occurrence member
    exact collectTypedAddition_occurrence_paths_align_source addOperandTree
      (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩) rfl rfl
      (.var leftValue) (.var rightValue) occurrence member

example : ∃ leftValue rightValue,
    NLisp.MacroContractPreservation.readTyped addOperandEnvironment subOperandTree =
      some ⟨.integer,
        .app (.app (.builtin .sub) (.var leftValue)) (.var rightValue)⟩ ∧
    collectTypedVariableOccurrences []
      (.app (.app (.builtin .sub) (.var leftValue)) (.var rightValue)) =
        [⟨[.integer, .integer], .integer, [0, 1], leftValue⟩,
         ⟨[.integer, .integer], .integer, [1], rightValue⟩] ∧
    (∀ occurrence : TypedVariableOccurrence,
      occurrence ∈ collectTypedVariableOccurrences []
        (.app (.app (.builtin .sub) (.var leftValue)) (.var rightValue)) →
      (∃ suffix,
        occurrence.path = [0, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath subOperandTree ([1] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"v", some 8, 103⟩) suffix) ∨
      (∃ suffix,
        occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath subOperandTree ([2] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"w", some 9, 104⟩) suffix)) := by
  obtain ⟨leftValue, leftRead, _⟩ := readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries
    ⟨"v", some 8, 103⟩ ⟨"v", 103, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rightValue, rightRead, _⟩ := readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries
    ⟨"w", some 9, 104⟩ ⟨"w", 104, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨leftValue, rightValue, ?_, ?_, ?_⟩
  · exact readTyped_sub_of_variable_operands addOperandEnvironment _ _
      leftValue rightValue leftRead rightRead
  · rfl
  · intro occurrence member
    exact collectTypedBinaryApplication_occurrence_paths_align_source subOperandTree
      (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩) rfl rfl
      (.builtin .sub) (by simp [collectTypedVariableOccurrences])
      (.var leftValue) (.var rightValue) occurrence member

example : ∃ leftValue rightValue,
    NLisp.MacroContractPreservation.readTyped addOperandEnvironment ltOperandTree =
      some ⟨.boolean,
        .app (.app (.builtin .lt) (.var leftValue)) (.var rightValue)⟩ ∧
    collectTypedVariableOccurrences []
      (.app (.app (.builtin .lt) (.var leftValue)) (.var rightValue)) =
        [⟨[.integer, .integer], .integer, [0, 1], leftValue⟩,
         ⟨[.integer, .integer], .integer, [1], rightValue⟩] ∧
    (∀ occurrence : TypedVariableOccurrence,
      occurrence ∈ collectTypedVariableOccurrences []
        (.app (.app (.builtin .lt) (.var leftValue)) (.var rightValue)) →
      (∃ suffix,
        occurrence.path = [0, 1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath ltOperandTree ([1] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"v", some 8, 103⟩) suffix) ∨
      (∃ suffix,
        occurrence.path = [1] ++ suffix ∧
        NLisp.CExpansion.treeAtPath ltOperandTree ([2] ++ suffix) =
          NLisp.CExpansion.treeAtPath (.atom ⟨"w", some 9, 104⟩) suffix)) := by
  obtain ⟨leftValue, leftRead, _⟩ := readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries
    ⟨"v", some 8, 103⟩ ⟨"v", 103, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨rightValue, rightRead, _⟩ := readTyped_atom_nameEntry_identity
    (fun _ => NLisp.TypedExpansion.Ty.integer) addOperandNameEntries
    ⟨"w", some 9, 104⟩ ⟨"w", 104, 0⟩ (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨leftValue, rightValue, ?_, ?_, ?_⟩
  · exact readTyped_lt_of_variable_operands addOperandEnvironment _ _
      leftValue rightValue leftRead rightRead
  · rfl
  · intro occurrence member
    exact collectTypedBinaryApplication_occurrence_paths_align_source ltOperandTree
      (.atom ⟨"v", some 8, 103⟩) (.atom ⟨"w", some 9, 104⟩) rfl rfl
      (.builtin .lt) (by simp [collectTypedVariableOccurrences])
      (.var leftValue) (.var rightValue) occurrence member

def occurrenceNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"v", 103, 0⟩, ⟨"w", 102, 1⟩]

def typedVariableOccurrenceForScope : TypedVariableOccurrence where
  context := [.integer, .boolean]
  type := .integer
  path := [1]
  value := .zero

def occurrenceInterpretType (tag : Nat) : NLisp.TypedExpansion.Ty :=
  if tag = 0 then .integer else .boolean

def resolvedTypedOccurrenceFromEntries := resolveTypedOccurrenceFromEntries
  typedVariableOccurrenceForScope occurrenceInterpretType occurrenceNameEntries
  (by simp [typedVariableOccurrenceForScope, occurrenceNameEntries,
    occurrenceInterpretType,
    NLisp.CNameResolution.scope,
    NLisp.ScopedSyntax.types, Function.comp_def])
  (fun _ => .external 33) (fun _ => some 2)

def occurrenceResolverIsSome : resolvedTypedOccurrenceFromEntries.isSome = true :=
  resolveTypedOccurrenceFromEntries_isSome
    typedVariableOccurrenceForScope occurrenceInterpretType occurrenceNameEntries
    (by simp [typedVariableOccurrenceForScope, occurrenceNameEntries,
      occurrenceInterpretType,
      NLisp.CNameResolution.scope,
      NLisp.ScopedSyntax.types, Function.comp_def])
    (fun _ => .external 33) (fun _ => some 2)

example : resolvedTypedOccurrenceFromEntries.isSome = true := occurrenceResolverIsSome

example : (resolvedTypedOccurrenceFromEntries.get occurrenceResolverIsSome).name = "v" := rfl

def resolvedOccurrenceAnnotation :=
  resolvedTypedOccurrenceFromEntries.get occurrenceResolverIsSome

def resolvedScopedBindingUse : TypedScopedBindingUse :=
  typedVariableOccurrenceForScope.toTypedScopedBindingUse
    resolvedOccurrenceAnnotation.binding resolvedOccurrenceAnnotation.name
    resolvedOccurrenceAnnotation.origin resolvedOccurrenceAnnotation.scope
    resolvedOccurrenceAnnotation.scopeTypesMatch

def interfaceFromNameEntries : BindingInterface :=
  { reuseInterfaceExample with
    externalBindings := [⟨33, "v", .integer, some 2, []⟩] }

def interfaceWitnessedOccurrence := resolveTypedOccurrenceFromInterface
  sampleInstantiation interfaceFromNameEntries typedVariableOccurrenceForScope
  occurrenceInterpretType occurrenceNameEntries
  (by simp [typedVariableOccurrenceForScope, occurrenceNameEntries,
    occurrenceInterpretType, NLisp.CNameResolution.scope,
    NLisp.ScopedSyntax.types, Function.comp_def])

example : interfaceWitnessedOccurrence.isSome = true := by decide

def interfaceWitnessedOccurrenceProof : interfaceWitnessedOccurrence.isSome = true := by
  decide

example : (interfaceWitnessedOccurrence.get interfaceWitnessedOccurrenceProof).annotation.binding =
    .external 33 := by decide

example : (interfaceWitnessedOccurrence.get interfaceWitnessedOccurrenceProof).annotation.origin =
    some 2 := by decide

example : interfaceOriginOfEntry sampleInstantiation interfaceFromNameEntries
    ⟨"v", 103, 0⟩ = some 2 := by
  rw [interfaceOriginOfEntry_eq_of_valid_binding sampleInstantiation
    interfaceFromNameEntries ⟨"v", 103, 0⟩ (.external 33)
    (by simp [interfaceBindingCandidates, interfaceFromNameEntries, reuseInterfaceExample])
    (by simp [BindingInstantiation.Valid]) (by rfl)]
  rfl

example : True := by
  obtain ⟨value, read, resolved, selectedEntry, selectedRole, selectedOrigin⟩ :=
    readTypedAtom_buildsInterfaceOccurrence sampleInstantiation interfaceFromNameEntries
      (fun _ => NLisp.TypedExpansion.Ty.integer) [⟨"v", 103, 0⟩]
      ⟨"v", some 2, 103⟩ ⟨"v", 103, 0⟩ (by rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (.external 33)
      (by simp [interfaceBindingCandidates, interfaceFromNameEntries, reuseInterfaceExample])
      (by simp [BindingInstantiation.Valid]) (by rfl)
  have identityCorrect : resolved.entry.identity = 103 := by
    simpa using congrArg NLisp.CNameResolution.Entry.identity selectedEntry
  have roleCorrect : resolved.annotation.binding = .external 33 := selectedRole
  have originCorrect : resolved.annotation.origin = some 2 := by
    simpa [interfaceOriginOfBinding, interfaceFromNameEntries, reuseInterfaceExample]
      using selectedOrigin
  have _readWasUsed := read
  have _valueWasUsed := value
  exact True.intro

example : sampleInstantiation.realize
    (interfaceWitnessedOccurrence.get interfaceWitnessedOccurrenceProof).annotation.binding =
      103 := by
  exact (interfaceWitnessedOccurrence.get interfaceWitnessedOccurrenceProof).roleRealizes

example : (classifyInterfaceBindingIdentity sampleInstantiation
    interfaceFromNameEntries 103).isSome = true :=
  classifyInterfaceBindingIdentity_complete sampleInstantiation
    interfaceFromNameEntries 103 (.external 33) (by
      simp [interfaceBindingCandidates, interfaceFromNameEntries, reuseInterfaceExample])
    (by simp [BindingInstantiation.Valid]) (by rfl)

def interfaceIdentityClassifiedProof :
    (classifyInterfaceBindingIdentity sampleInstantiation interfaceFromNameEntries 103).isSome =
      true :=
  classifyInterfaceBindingIdentity_complete sampleInstantiation
    interfaceFromNameEntries 103 (.external 33) (by
      simp [interfaceBindingCandidates, interfaceFromNameEntries, reuseInterfaceExample])
    (by simp [BindingInstantiation.Valid]) (by rfl)

def expectedInterfaceRole : ValidBindingRoleResolution sampleInstantiation 103 :=
  ⟨.external 33, by simp [BindingInstantiation.Valid], by rfl⟩

example : classifyInterfaceBindingIdentity sampleInstantiation
    interfaceFromNameEntries 103 = some expectedInterfaceRole := by rfl

example : ((classifyInterfaceBindingIdentity sampleInstantiation
    interfaceFromNameEntries 103).get interfaceIdentityClassifiedProof).binding = .external 33 :=
  classifyInterfaceBindingIdentity_unique sampleInstantiation interfaceFromNameEntries 103
    (.external 33) (by simp [BindingInstantiation.Valid]) (by rfl) expectedInterfaceRole
    (by rfl)

#print axioms classifyInterfaceBindingIdentity
#print axioms classifyInterfaceBindingIdentity_complete
#print axioms classifyInterfaceBindingIdentity_sound
#print axioms classifyInterfaceBindingIdentity_unique
#print axioms findValidBindingRoleRealizing_complete
#print axioms findValidBindingRoleRealizing_sound
#print axioms resolveTypedOccurrenceFromInterface
#print axioms interfaceOriginOfEntry_eq_of_valid_binding
#print axioms readTypedAtom_buildsInterfaceOccurrence

example : checkTypedScopedBindingUse interfaceFromNameEntries sampleInstantiation
    resolvedScopedBindingUse = true := by decide

example : checkTypedBindingUseAtScopedVar reuseInterfaceExample sampleInstantiation
    visibleExternalUse [⟨4, .integer⟩] .zero = true := by decide

def typedScopedUseExample : TypedScopedBindingUse :=
  ⟨visibleExternalUse, [⟨4, .integer⟩], .zero⟩

def typedScopedUsesExample : List TypedScopedBindingUse :=
  [typedScopedUseExample, typedScopedUseExample]

def typedScopedUseOutOfScope : TypedScopedBindingUse :=
  ⟨hiddenExternalUse, [⟨4, .integer⟩], .zero⟩

def typedOccurrenceScopedUse : TypedScopedBindingUse :=
  typedVariableOccurrenceForScope.toTypedScopedBindingUse (.external 0) "v"
    (some 2) [⟨4, .integer⟩, ⟨102, .boolean⟩] rfl

example : checkTypedScopedBindingUses reuseInterfaceExample sampleInstantiation
    typedScopedUsesExample = true := by decide

example : checkTypedScopedBindingUse nestedVisibilityInterface sampleInstantiation
    typedScopedUseOutOfScope = false := by decide

example : typedOccurrenceScopedUse.use.type = .integer := rfl

example : typedOccurrenceScopedUse.use.scopePath = [1] := rfl

example : checkTypedScopedBindingUse reuseInterfaceExample sampleInstantiation
    typedOccurrenceScopedUse = true := by decide

example (occurrence : TypedScopedBindingUse)
    (member : occurrence ∈ typedScopedUsesExample) :
    reuseInterfaceExample.AdmitsTypedBindingUse occurrence.use :=
  (checkTypedScopedBindingUses_sound reuseInterfaceExample sampleInstantiation
    typedScopedUsesExample occurrence member (by decide)).1

example : checkTypedScopedBindingUses reuseInterfaceExample
    sampleInstantiation typedScopedUsesExample = true :=
  checkTypedScopedBindingUses_complete reuseInterfaceExample
    sampleInstantiation typedScopedUsesExample (by
      intro occurrence member
      simp [typedScopedUsesExample] at member
      rcases member with rfl | rfl <;> decide)

#print axioms checkTypedScopedBindingUses_sound
#print axioms checkTypedScopedBindingUses_complete

example : reuseInterfaceExample.AdmitsTypedBindingUse visibleExternalUse ∧
    (∃ binding, sampleInstantiation.Valid binding ∧
      sampleInstantiation.realize binding = 4 ∧ binding = .external 0) :=
  checkTypedBindingUseAtIdentity_sound reuseInterfaceExample sampleInstantiation
    visibleExternalUse 4 (by decide)

#print axioms checkTypedBindingUseAtIdentity_sound
#print axioms checkTypedBindingUseAtIdentity_complete
#print axioms checkTypedBindingUseAtScopedVar_sound
#print axioms resolveScopedVariable_type
#print axioms resolveScopedVariable_identity

#print axioms checkTypedBindingUse_sound
#print axioms checkTypedBindingUse_complete
#print axioms checkTypedBindingUse_eq_true_iff

example {macros : List String} {holes : Holes} {cases outputs : List Tree}
    {fuel origin fresh final : Nat} {names : Renames}
    (checked : CheckedMatchCaseSchedule macros holes cases)
    (scrutineeType : NLisp.TypedExpansion.Ty) (scopePath : List Nat)
    (metadata : List GeneratedBindingMetadata) (result : BindingInterface)
    (extracted : extractTypedMatchMetadataFromSources scrutineeType scopePath
      checked.sources 0 = some metadata)
    (materialized : materializeCheckedMatchBindingInterface (offsetInterface [] 0)
      checked scrutineeType scopePath = some result)
    (copied : copyCasesWithMacros macros fuel origin holes names fresh cases =
      some (outputs, final)) :
    result.generated.binders.map GeneratedBinding.offset =
        checked.offsetProfile.offsets ∧
      counterPreservingCaseTokens outputs = result.generated.binders.map
        (fun binder => instantiateGeneratedToken fresh binder.offset) :=
  materializedCheckedMatch_binders_match_copied_tokens
    (offsetInterface [] 0) result checked scrutineeType scopePath metadata
    extracted materialized copied

#print axioms materializedCheckedMatch_binders_match_copied_tokens

def shiftedExternalInterface : BindingInterface :=
  { reuseInterfaceExample with
    externalBindings := [⟨0, "v", .integer, some 2, []⟩] }

def crossInstanceVariableOccurrence : TypedVariableOccurrence :=
  ⟨[.integer], .integer, [0], .zero⟩

def crossInstanceSourceResolution : TypedOccurrenceResolution
    crossInstanceVariableOccurrence :=
  ⟨.external 0, "v", some 2, [⟨4, .integer⟩], rfl⟩

def crossInstanceTargetResolution : TypedOccurrenceResolution
    crossInstanceVariableOccurrence :=
  ⟨.external 0, "v", some 2, [⟨7, .integer⟩], rfl⟩

def crossInstanceBadTargetResolution : TypedOccurrenceResolution
    crossInstanceVariableOccurrence :=
  ⟨.external 0, "v", some 2, [⟨4, .integer⟩], rfl⟩

def crossInstanceSourceEntries : List NLisp.CNameResolution.Entry :=
  [⟨"v", 4, 0⟩]

def crossInstanceSourceRoleWitness : (identity : Nat) →
    Option (ValidBindingRoleResolution sampleInstantiation identity)
  | 4 => some ⟨.external 0, trivial, by decide⟩
  | _ => none

def witnessedSourceOccurrence := resolveTypedOccurrenceFromEntriesWithWitness
  sampleInstantiation crossInstanceVariableOccurrence (fun _ => .integer)
  crossInstanceSourceEntries (by rfl) (fun _ => some 2) crossInstanceSourceRoleWitness

example : witnessedSourceOccurrence.isSome = true := by decide

def witnessedSourceOccurrenceValue := witnessedSourceOccurrence.get (by decide)

example : witnessedSourceOccurrenceValue.entry.identity = 4 := by decide
example : witnessedSourceOccurrenceValue.annotation.binding = .external 0 := by decide
example : sampleInstantiation.Valid witnessedSourceOccurrenceValue.annotation.binding :=
  witnessedSourceOccurrenceValue.roleValid
example : sampleInstantiation.realize witnessedSourceOccurrenceValue.annotation.binding =
    witnessedSourceOccurrenceValue.entry.identity :=
  witnessedSourceOccurrenceValue.roleRealizes

def crossInstanceExternalUse : CrossInstanceTypedScopedBindingUse :=
  crossInstanceVariableOccurrence.toCrossInstanceTypedScopedBindingUse
    crossInstanceSourceResolution crossInstanceTargetResolution
    (by simp [crossInstanceSourceResolution, crossInstanceTargetResolution])

def mismatchedCrossInstanceExternalUse : CrossInstanceTypedScopedBindingUse :=
  crossInstanceVariableOccurrence.toCrossInstanceTypedScopedBindingUse
    crossInstanceSourceResolution crossInstanceBadTargetResolution
    (by simp [crossInstanceSourceResolution, crossInstanceBadTargetResolution])

def crossInstanceSourceResolver : (occurrence : TypedVariableOccurrence) →
    Option (TypedOccurrenceResolution occurrence)
  | ⟨[.integer], .integer, [0], .zero⟩ => some crossInstanceSourceResolution
  | _ => none

def crossInstanceTargetResolver : (occurrence : TypedVariableOccurrence) →
    Option (TypedOccurrenceResolution occurrence)
  | ⟨[.integer], .integer, [0], .zero⟩ => some crossInstanceTargetResolution
  | _ => none

example : resolveCrossInstanceTypedVariableOccurrences crossInstanceSourceResolver
    crossInstanceTargetResolver [crossInstanceVariableOccurrence] =
      some [crossInstanceExternalUse] := by rfl

example : [crossInstanceExternalUse].length =
    [crossInstanceVariableOccurrence].length :=
  resolveCrossInstanceTypedVariableOccurrences_length crossInstanceSourceResolver
    crossInstanceTargetResolver [crossInstanceVariableOccurrence]
    [crossInstanceExternalUse] rfl

example : checkTypedScopedBindingUses shiftedExternalInterface sampleInstantiation
    (crossInstanceSourceUses [crossInstanceExternalUse]) = true := by decide

example : checkTypedScopedBindingUses shiftedExternalInterface
    sampleInstantiationShiftedExternal
    (crossInstanceTargetUses [crossInstanceExternalUse]) = true := by
  apply checkTypedScopedBindingUses_crossInstantiation_sound
    shiftedExternalInterface sampleInstantiation sampleInstantiationShiftedExternal
    [crossInstanceExternalUse]
  · decide
  · intro occurrence member valid
    trivial
  · intro occurrence member
    have same : occurrence = crossInstanceExternalUse := by simpa using member
    subst occurrence
    rfl

example : checkTypedScopedBindingUses shiftedExternalInterface sampleInstantiation
      (crossInstanceSourceUses [crossInstanceExternalUse]) =
    checkTypedScopedBindingUses shiftedExternalInterface sampleInstantiationShiftedExternal
      (crossInstanceTargetUses [crossInstanceExternalUse]) := by
  apply checkTypedScopedBindingUses_crossInstantiation_iff
  · intro occurrence member
    have same : occurrence = crossInstanceExternalUse := by simpa using member
    subst occurrence
    change sampleInstantiation.Valid (.external 0) ↔
      sampleInstantiationShiftedExternal.Valid (.external 0)
    trivial
  · intro occurrence member
    have same : occurrence = crossInstanceExternalUse := by simpa using member
    subst occurrence
    rfl
  · intro occurrence member
    have same : occurrence = crossInstanceExternalUse := by simpa using member
    subst occurrence
    rfl

example : checkTypedScopedBindingUses shiftedExternalInterface
    sampleInstantiationShiftedExternal
    (crossInstanceTargetUses [mismatchedCrossInstanceExternalUse]) = false := by decide

def erasedPathAtom : NLisp.CMacroCopy.Atom := ⟨"v", none, 501⟩
def erasedPathNode : NLisp.CBindingWalk.Node := .list
  [.list [.atom erasedPathAtom 103]]

private theorem erasedPathSiteOrigin :
    NLisp.CBindingWalk.SiteOriginatesFromNode erasedPathNode
      ⟨"v", 103, [], []⟩ := by
  have atomOrigin : NLisp.CBindingWalk.ContainsAtomSelection
      (.list [.atom erasedPathAtom 103]) "v" 103 := by
    refine @NLisp.CBindingWalk.ContainsAtomSelection.child
      [.atom erasedPathAtom 103] (.atom erasedPathAtom 103) "v" 103 ?_ ?_
    · simp
    · exact .atom erasedPathAtom 103
  have nodeOrigin : NLisp.CBindingWalk.ContainsAtomSelection erasedPathNode
      "v" 103 := by
    change NLisp.CBindingWalk.ContainsAtomSelection
      (.list [.list [.atom erasedPathAtom 103]]) "v" 103
    refine @NLisp.CBindingWalk.ContainsAtomSelection.child
      [.list [.atom erasedPathAtom 103]] (.list [.atom erasedPathAtom 103])
      "v" 103 ?_ atomOrigin
    simp
  exact ⟨"v", 103, nodeOrigin, rfl, rfl⟩

example : ∃ path atom,
    NLisp.CExpansion.treeAtPath erasedPathNode.erase path = some (.atom atom) ∧
      atom.name = "v" :=
  cBindingWalk_siteOriginates_erased_path erasedPathSiteOrigin

private def identityMacroSubstitution :
    NLisp.TypedExpansion.Sub [.integer, .boolean] [.integer, .boolean] :=
  fun {type} value => .var value

example : (collectTypedSubstitutionInputOccurrences 0
    [.integer, .boolean] identityMacroSubstitution).map (fun occurrence =>
      occurrence.path) = [[0], [1]] := by
  decide

example (occurrence : TypedVariableOccurrence)
    (member : occurrence ∈ collectTypedVariableOccurrences [1]
      (.var (.succ (.zero : NLisp.TypedExpansion.Var
        [.boolean] .boolean)) : NLisp.TypedExpansion.Expr
          [.integer, .boolean] .boolean)) :
    occurrence ∈ collectTypedSubstitutionInputOccurrences 0
      [.integer, .boolean] identityMacroSubstitution := by
  exact collectTypedSubstitutionInputOccurrences_complete 0
    [.integer, .boolean] identityMacroSubstitution
    (.succ (.zero : NLisp.TypedExpansion.Var [.boolean] .boolean))
    occurrence (by simpa using member)

example {ruleSet : List (Nat × Tree)}
    {corresponds : Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty} {result : NLisp.TypedExpansion.Ty}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (resolvedOk : resolveCTypedStepInputOutputOccurrences step resolve =
      some resolved) :
    ∀ occurrence, occurrence ∈ collectCTypedStepInputOccurrences step →
      occurrence ∈ resolved.map Prod.fst :=
  resolveCTypedStepInputOutputOccurrences_covers_input step resolve resolved resolvedOk

example {ruleSet : List (Nat × Tree)}
    {corresponds : Tree → NLisp.TypedExpansion.Term → Prop}
    {source target : NLisp.ScopedSyntax.Scope}
    {arguments : List NLisp.TypedExpansion.Ty} {result : NLisp.TypedExpansion.Ty}
    (step : NLisp.MacroContractPreservation.CTypedStep ruleSet corresponds
      source target arguments result)
    (resolve : (occurrence : TypedVariableOccurrence) →
      Option (TypedOccurrenceResolution occurrence))
    (resolved : List (TypedVariableOccurrence × TypedScopedBindingUse))
    (resolvedOk : resolveCTypedStepInputOutputOccurrences step resolve =
      some resolved) :
    ∀ occurrence, occurrence ∈ collectCTypedStepOutputOccurrences step →
      occurrence ∈ resolved.map Prod.fst :=
  resolveCTypedStepInputOutputOccurrences_covers_output step resolve resolved resolvedOk

#print axioms checkTypedScopedBindingUses_crossInstantiation_sound
#print axioms checkTypedScopedBindingUses_crossInstantiation_iff
#print axioms resolveCrossInstanceTypedVariableOccurrences_length
#print axioms resolveCTypedStepOutputOccurrences_covers_checked
#print axioms resolveCTypedStepInputOutputOccurrences_covers_input
#print axioms resolveCTypedStepInputOutputOccurrences_covers_output
#print axioms collectTypedSubstitutionInputOccurrences_complete
#print axioms collectCTypedStepInputOccurrences_complete
#print axioms treeAtPath_abstractTree
#print axioms abstractTreeAtPath_append_eq_of_selected
#print axioms collectTypedBinaryApplication_occurrence_paths_align_abstract
#print axioms abstractAtom_binding_eq_of_realizes
#print axioms checkedTypedUse_matchesAbstractAtom
#print axioms checkedBinaryOperandOccurrence_hasAbstractRole
#print axioms checkedUnaryOperandOccurrence_hasAbstractRole
#print axioms checkedMatchOptionOccurrence_hasAbstractRole
#print axioms cBindingWalk_nodeAtPath_erases
#print axioms cBindingWalk_siteOriginates_erased_path
