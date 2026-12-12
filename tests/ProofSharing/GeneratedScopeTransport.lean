import NLisp.ProofSharing.GeneratedScopeTransport

open NLisp.CMacroCopy NLisp.ProofSharing

private def scopeTestInstantiation : BindingInstantiation where
  freshBase := 4
  externalIdentity := fun slot => 3 * slot + 1
  rigidIdentities := []
  external_injective := by
    intro left right equal
    change 3 * left + 1 = 3 * right + 1 at equal
    omega
  external_source_class := by
    intro slot
    change (3 * slot + 1) % 3 = 1
    omega
  rigid_source_class := by
    intro identity member
    simp at member
  external_rigid_disjoint := by
    intro slot identity member
    simp at member

private def scopeTestInterface : BindingInterface :=
  { ruleDependencies := []
    holeContracts := []
    externalBindings := []
    rigidBindings := []
    generated := ⟨1, [⟨0, "x", .integer, []⟩]⟩
    inputTypes := []
    outputType := .integer }

private def scopeTestSource : Atom := ⟨"x", none, 1⟩
private def scopeTestBinder : Atom := ⟨"#%nlisp5", none, 17⟩
private def scopeTestReference : Atom := ⟨"x", some 9, 999⟩
private def scopeTestMetadata : List GeneratedBindingMetadata :=
  [⟨"x", .integer, []⟩]
private def scopeTestTypedOccurrence : TypedVariableOccurrence :=
  ⟨[.integer], .integer, [1], (.zero : NLisp.TypedExpansion.Var [.integer] .integer)⟩
private def scopeTestNameEntries : List NLisp.CNameResolution.Entry :=
  [⟨"x", 17, 0⟩]
private def scopeTestOrigin (_ : NLisp.CNameResolution.Entry) : Option Nat := none
private def scopeTestWitnessedResolution :
    WitnessedTypedOccurrenceResolution scopeTestInstantiation
      scopeTestTypedOccurrence scopeTestNameEntries scopeTestOrigin := by
  refine ⟨⟨"x", 17, 0⟩,
    ⟨.generated 0, "x", none,
      NLisp.CNameResolution.scope (fun _ => .integer) scopeTestNameEntries, rfl⟩,
    rfl, rfl, rfl, ?_, ?_⟩
  · simp [BindingInstantiation.Valid]
  · rfl

example : (fun _ => .integer) scopeTestWitnessedResolution.entry.typeTag =
    scopeTestTypedOccurrence.type :=
  scopeTestWitnessedResolution.entry_type (fun _ => .integer) rfl

example : ∃ entry item,
    scopeTestNameEntries.get? scopeTestTypedOccurrence.value.index = some entry ∧
    scopeTestMetadata.get? scopeTestTypedOccurrence.value.index = some item ∧
    item.type = scopeTestTypedOccurrence.type ∧
    ScopePathPrefix item.scopePath scopeTestTypedOccurrence.path := by
  apply typedNameEntryMetadataAtVar scopeTestTypedOccurrence
    (fun _ => .integer) scopeTestNameEntries scopeTestMetadata
  · rfl
  · intro index entry entryAt
    cases index with
    | zero =>
        simp [scopeTestNameEntries] at entryAt
        have entryEq : entry = ⟨"x", 17, 0⟩ := entryAt.symm
        subst entry
        exact ⟨⟨"x", .integer, []⟩, by simp [scopeTestMetadata], rfl,
          ScopePathPrefix.nil [1]⟩
    | succ index => simp [scopeTestNameEntries] at entryAt

private def scopeTestLetBindings : List Tree :=
  [.list [.list [.atom scopeTestSource, .atom ⟨"Integer", none, 2⟩],
    .atom ⟨"0", none, 3⟩]]
private def scopeTestLetCopies : List Tree :=
  [.list [.list [.atom scopeTestBinder, .atom ⟨"Integer", none, 2⟩],
    .atom ⟨"0", some 9, 3⟩]]
private def scopeTestTail : NLisp.ScopedSyntax.Scope :=
  [⟨42, .boolean⟩]
private def scopeTestBoundedTail : NLisp.ScopedSyntax.Scope :=
  [⟨12, .boolean⟩]

example : (scopeTestInterface.generated.binders.map GeneratedBinding.offset) =
      relativeBindingOffsets
        ((deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide)).schedule ∧
    scopeTestInterface.generated.binders.map (fun binder =>
      GeneratedBindingMetadata.mk binder.name binder.type binder.scopePath) =
        scopeTestMetadata := by
  let checked : CheckedBindingSchedule [] [] scopeTestLetBindings :=
    (deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide)
  have extracted : extractLetBindingMetadata [] scopeTestLetBindings =
      some scopeTestMetadata := by rfl
  have materialized : materializeCheckedLetBindingInterface scopeTestInterface checked [] =
      some scopeTestInterface := by rfl
  exact materializedCheckedLet_columns_match scopeTestInterface scopeTestInterface
    checked [] scopeTestMetadata extracted materialized

private def scopeTestCState : NLisp.MacroReferenceModel.ExpansionState :=
  ⟨0, 4, .atom scopeTestSource⟩

private def scopeTestMachine : NLisp.MacroStepSimulation.TypedMachineState
    (NLisp.ScopedSyntax.types scopeTestBoundedTail) :=
  ⟨.atom scopeTestSource, 4, .int 0, .integer, .int⟩

private theorem scopeTestCounterRelation :
    NLisp.MacroStepSimulation.ScopeCounterStateRelation scopeTestBoundedTail
      scopeTestCState scopeTestMachine := by
  constructor
  · rfl
  · intro binding member
    have bindingEq : binding = ⟨12, .boolean⟩ := by
      simpa [scopeTestBoundedTail] using member
    rw [bindingEq]
    decide

example : ∀ (binder : Atom) (offset : Nat),
    lookup "x" [("x", scopeTestBinder)] = some binder →
    binder.token = instantiateGeneratedToken 4 offset →
    ∃ entry, entry ∈ scopeTestInterface.generated.binders ∧ entry.offset = offset ∧
      entry.name = "x" ∧ entry.type = .integer ∧
      ScopePathPrefix entry.scopePath [] := by
  let checked : CheckedBindingSchedule [] [] scopeTestLetBindings :=
    (deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide)
  have accepted : copyBindingsWithMacros [] 3 9 [] [] [] 4 scopeTestLetBindings =
      some (scopeTestLetCopies, [("x", scopeTestBinder)], 5) := by decide
  have rows : AtomBindingRows scopeTestLetBindings [scopeTestSource] := by
    exact .cons scopeTestSource _ _ [] [] .nil
  have extracted : extractLetBindingMetadata [] scopeTestLetBindings =
      some scopeTestMetadata := by rfl
  have materialized : materializeCheckedLetBindingInterface scopeTestInterface checked [] =
      some scopeTestInterface := by rfl
  have metadataAtSelectedIndex : ∀ (index offset : Nat),
      (relativeBindingOffsets checked.schedule).get? index = some offset →
      ∃ item, scopeTestMetadata.get? index = some item ∧ item.name = "x" ∧
        item.type = .integer ∧ ScopePathPrefix item.scopePath [] := by
    intro index offset offsetAt
    have columns := materializedCheckedLet_columns_match scopeTestInterface
      scopeTestInterface checked [] scopeTestMetadata extracted materialized
    rw [← columns.1] at offsetAt
    simp [scopeTestInterface] at offsetAt
    cases index with
    | zero =>
        simp only [List.get?_cons_zero] at offsetAt
        have offsetEq := Option.some.inj offsetAt
        subst offset
        exact ⟨⟨"x", .integer, []⟩, by simp [scopeTestMetadata], rfl, rfl,
          ScopePathPrefix.nil []⟩
    | succ index => simp at offsetAt
  exact copyBindingsWithMacros_materialized_typed_profile
    scopeTestInterface scopeTestInterface [] 3 9 4 5 [] [] []
    [("x", scopeTestBinder)]
    scopeTestLetBindings scopeTestLetCopies [scopeTestSource]
    checked rows (by decide) accepted scopeTestMetadata [] []
    extracted materialized scopeTestReference .integer (by decide)
    metadataAtSelectedIndex

example : ∃ binder offset,
    lookup "x" [("x", scopeTestBinder)] = some binder ∧
    offset ∈ relativeBindingOffsets
      ((deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide)).schedule ∧
    checkTypedBindingUseAtScopedVar scopeTestInterface scopeTestInstantiation
      ⟨.generated offset, "x", .integer, scopeTestReference.origin, []⟩
      (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) .zero = true ∧
    NLisp.ScopedSyntax.Valid (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) := by
  let checked : CheckedBindingSchedule [] [] scopeTestLetBindings :=
    (deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide)
  have accepted : copyBindingsWithMacros [] 3 9 [] [] [] 4 scopeTestLetBindings =
      some (scopeTestLetCopies, [("x", scopeTestBinder)], 5) := by decide
  have rows : AtomBindingRows scopeTestLetBindings [scopeTestSource] := by
    exact .cons scopeTestSource _ _ [] [] .nil
  have extracted : extractLetBindingMetadata [] scopeTestLetBindings =
      some scopeTestMetadata := by rfl
  have materialized : materializeCheckedLetBindingInterface scopeTestInterface checked [] =
      some scopeTestInterface := by rfl
  have metadataAtSelectedIndex : ∀ (index offset : Nat),
      (relativeBindingOffsets checked.schedule).get? index = some offset →
      ∃ item, scopeTestMetadata.get? index = some item ∧ item.name = "x" ∧
        item.type = .integer ∧ ScopePathPrefix item.scopePath [] := by
    intro index offset offsetAt
    have columns := materializedCheckedLet_columns_match scopeTestInterface
      scopeTestInterface checked [] scopeTestMetadata extracted materialized
    rw [← columns.1] at offsetAt
    simp [scopeTestInterface] at offsetAt
    cases index with
    | zero =>
        simp only [List.get?_cons_zero] at offsetAt
        have offsetEq := Option.some.inj offsetAt
        subst offset
        exact ⟨⟨"x", .integer, []⟩, by simp [scopeTestMetadata], rfl, rfl,
          ScopePathPrefix.nil []⟩
    | succ index => simp at offsetAt
  obtain ⟨binder, offset, lookupFound, offsetMember, _offsetBound, _tokenEq,
      _referenceCopy, typedCheck, scopeValid⟩ :=
    copyBindingsWithMacros_materialized_typed_scope_reference_state_valid
      scopeTestBoundedTail 4 9 scopeTestCounterRelation rfl (by decide)
      scopeTestInstantiation scopeTestInterface scopeTestInterface [] 3 2 [] [] []
      [("x", scopeTestBinder)] scopeTestLetBindings scopeTestLetCopies
      [scopeTestSource] 5 checked rows (by decide) rfl accepted scopeTestMetadata []
      extracted materialized scopeTestReference .integer [] (by decide)
      metadataAtSelectedIndex
  exact ⟨binder, offset, lookupFound, offsetMember, typedCheck, scopeValid⟩

example : NLisp.ScopedSyntax.Valid
    ({ identity := instantiateGeneratedToken 4 0, type := .integer } ::
      scopeTestTail) := by
  apply generatedHeadScope_valid scopeTestInstantiation 4 0 .integer
    scopeTestTail rfl (by decide)
  intro binding member
  simp [scopeTestTail] at member
  subst binding
  decide

example : NLisp.ScopedSyntax.Valid
    ({ identity := instantiateGeneratedToken 4 0, type := .integer } ::
      scopeTestBoundedTail) := by
  apply generatedHeadScope_valid_of_encoded_counter_bound scopeTestInstantiation
    4 0 .integer scopeTestBoundedTail rfl (by decide)
  intro binding member
  have bindingEq : binding = ⟨12, .boolean⟩ := by
    simpa [scopeTestBoundedTail] using member
  rw [bindingEq]
  decide

example : ∃ binder offset,
    lookup "x" [("x", scopeTestBinder)] = some binder ∧
    offset < 1 ∧ binder.token = instantiateGeneratedToken 4 offset ∧
    5 = 4 + 1 ∧
    copyWithMacros [] 3 9 [] [("x", scopeTestBinder)] 5
        (.atom scopeTestReference) =
      some (.atom (realizeAtom scopeTestInstantiation
        ⟨binder.name, scopeTestReference.origin, .generated offset⟩), 5) ∧
    checkTypedBindingUseAtScopedVar scopeTestInterface scopeTestInstantiation
      ⟨.generated offset, "x", .integer, scopeTestReference.origin, []⟩
      (⟨binder.token, .integer⟩ :: scopeTestTail) .zero = true := by
  apply copyPatternWithMacros_atom_environment_typed_scope_reference
    scopeTestInstantiation scopeTestInterface [] 2 2 [] [] 4 9
    [scopeTestSource] [.atom scopeTestBinder] [("x", scopeTestBinder)] 5
    scopeTestReference .integer [] scopeTestTail rfl (by decide) (by decide) (by decide)
  intro binder offset lookupFound tokenEq
  have binderEq : binder = scopeTestBinder := by
    simpa [scopeTestReference, scopeTestBinder, lookup] using lookupFound.symm
  subst binder
  have offsetEq : offset = 0 := by
    simp [scopeTestBinder, instantiateGeneratedToken, freshToken] at tokenEq
    omega
  subst offset
  exact ⟨⟨0, "x", .integer, []⟩, by simp [scopeTestInterface], rfl, rfl, rfl,
    ScopePathPrefix.nil []⟩

example (code : BindingCode)
    (generatedRealization : ∀ offset,
      offset < ((deriveLetBindingSchedule [] [] scopeTestLetBindings).get
        (by decide)).totalAdvance →
      code.realize (.generated offset) =
        scopeTestInstantiation.realize (.generated offset)) :
    ∃ binder offset,
    lookup "x" [("x", scopeTestBinder)] = some binder ∧
    offset ∈ relativeBindingOffsets
      (CheckedBindingSchedule.schedule
        ((deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide))) ∧
    offset < (((deriveLetBindingSchedule [] [] scopeTestLetBindings).get
      (by decide)).totalAdvance) ∧
    binder.token = instantiateGeneratedToken 4 offset ∧
    copyWithMacros [] 3 9 [] [("x", scopeTestBinder)] 5
      (.atom scopeTestReference) =
      some (.atom (realizeAtom scopeTestInstantiation
        ⟨binder.name, scopeTestReference.origin, .generated offset⟩), 5) ∧
    (abstractAtom code (realizeAtom scopeTestInstantiation
      ⟨binder.name, scopeTestReference.origin, .generated offset⟩)).binding =
        .generated offset ∧
    checkTypedBindingUseAtScopedVar scopeTestInterface scopeTestInstantiation
      ⟨.generated offset, "x", .integer, scopeTestReference.origin, []⟩
      (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) .zero = true ∧
    NLisp.ScopedSyntax.Valid (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) := by
  let checked : CheckedBindingSchedule [] [] scopeTestLetBindings :=
    (deriveLetBindingSchedule [] [] scopeTestLetBindings).get (by decide)
  have accepted : copyBindingsWithMacros [] 3 9 [] [] [] 4 scopeTestLetBindings =
      some (scopeTestLetCopies, [("x", scopeTestBinder)], 5) := by
    decide
  have rows : AtomBindingRows scopeTestLetBindings [scopeTestSource] := by
    exact .cons scopeTestSource _ _ [] [] .nil
  apply copyBindingsWithMacros_typed_scope_reference_abstracted
    scopeTestBoundedTail 4 9 scopeTestCounterRelation rfl (by decide)
    code scopeTestInstantiation scopeTestInterface [] 3 2 [] [] []
    scopeTestLetBindings scopeTestLetCopies [scopeTestSource]
    [("x", scopeTestBinder)] 5 checked rows (by decide) rfl accepted
    scopeTestReference .integer [] (by simp [scopeTestReference, scopeTestSource])
    _ generatedRealization
  intro binder offset lookupFound tokenEq
  have binderEq : binder = scopeTestBinder := by
    simpa [scopeTestReference, lookup] using lookupFound.symm
  subst binder
  have offsetEq : offset = 0 := by
    simp [scopeTestBinder, instantiateGeneratedToken, freshToken] at tokenEq
    omega
  subst offset
  exact ⟨⟨0, "x", .integer, []⟩, by simp [scopeTestInterface], rfl, rfl, rfl,
    ScopePathPrefix.nil []⟩

#print axioms copyPatternWithMacros_atom_environment_typed_scope_reference
#print axioms copyPatternWithMacros_materialized_typed_scope_reference
#print axioms copyPatternWithMacros_atom_environment_reference_realizes_generated
#print axioms copyBindingsWithMacros_typed_scope_reference_state_valid
#print axioms copyBindingsWithMacros_typed_scope_reference_abstracted
#print axioms copyBindingsWithMacros_materialized_typed_profile
#print axioms copyBindingsWithMacros_materialized_typed_scope_reference_state_valid
#print axioms typedNameEntryMetadataAtVar
#print axioms WitnessedTypedOccurrenceResolution.entry_type
#print axioms checkTypedGeneratedBindingAtHead_complete
#print axioms patternBinderStackLookup_token_offset
#print axioms NLisp.ScopedSyntax.valid_cons_of_identity_not_mem
#print axioms generatedHeadScope_valid
#print axioms instantiateGeneratedToken_gt_baseFresh
#print axioms generatedHeadScope_valid_of_bounded_tail
#print axioms generatedHeadScope_valid_of_encoded_counter_bound
#print axioms generatedHeadScope_valid_of_scopeCounterStateRelation
#print axioms copyPatternWithMacros_typed_scope_reference_state_valid
#print axioms copyPatternWithMacros_typed_scope_reference_abstracted

example : ∃ binder offset,
    lookup "x" [ ("x", scopeTestBinder) ] = some binder ∧
    offset < 1 ∧ binder.token = instantiateGeneratedToken 4 offset ∧
    5 = 4 + 1 ∧
    copyWithMacros [] 3 9 [] [("x", scopeTestBinder)] 5
        (.atom scopeTestReference) =
      some (.atom (realizeAtom scopeTestInstantiation
        ⟨binder.name, scopeTestReference.origin, .generated offset⟩), 5) ∧
    checkTypedBindingUseAtScopedVar scopeTestInterface scopeTestInstantiation
      ⟨.generated offset, "x", .integer, scopeTestReference.origin, []⟩
      (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) .zero = true ∧
    NLisp.ScopedSyntax.Valid (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) := by
  apply copyPatternWithMacros_typed_scope_reference_state_valid
    scopeTestBoundedTail scopeTestInstantiation scopeTestInterface [] 2 2 [] []
    4 9 [scopeTestSource] [.atom scopeTestBinder] [ ("x", scopeTestBinder) ] 5
    scopeTestReference .integer [] scopeTestCounterRelation rfl (by decide) rfl
    (by decide) (by decide) (by decide)
  intro binder offset lookupFound tokenEq
  have binderEq : binder = scopeTestBinder := by
    simpa [scopeTestReference, scopeTestBinder, lookup] using lookupFound.symm
  subst binder
  have offsetEq : offset = 0 := by
    simp [scopeTestBinder, instantiateGeneratedToken, freshToken] at tokenEq
    omega
  subst offset
  exact ⟨⟨0, "x", .integer, []⟩, by simp [scopeTestInterface], rfl, rfl, rfl,
    ScopePathPrefix.nil []⟩

example : ∃ binder offset,
    lookup "x" [("x", scopeTestBinder)] = some binder ∧
    offset < 1 ∧ binder.token = instantiateGeneratedToken 4 offset ∧
    5 = 4 + 1 ∧
    copyWithMacros [] 3 9 [] [("x", scopeTestBinder)] 5
        (.atom scopeTestReference) =
      some (.atom (realizeAtom scopeTestInstantiation
        ⟨binder.name, scopeTestReference.origin, .generated offset⟩), 5) ∧
    checkTypedBindingUseAtScopedVar scopeTestInterface scopeTestInstantiation
      ⟨.generated offset, "x", .integer, scopeTestReference.origin, []⟩
      (⟨binder.token, .integer⟩ :: scopeTestTail) .zero = true := by
  apply copyPatternWithMacros_materialized_typed_scope_reference
    scopeTestInstantiation scopeTestInterface [] 2 2 [] [] 4 9
    [scopeTestSource] [.atom scopeTestBinder] [("x", scopeTestBinder)] 5
    scopeTestReference .integer [] scopeTestTail scopeTestMetadata rfl (by rfl)
    (by decide) (by decide) (by decide)
  intro copies copiedBinder selectedOffset copiedLength selected
  have copiesLength : copies.length = 1 := by simpa [scopeTestSource] using copiedLength
  cases copies with
  | nil => simp at copiesLength
  | cons head tail =>
      have tailNil : tail = [] := by
        have tailLength : tail.length = 0 := by simpa [scopeTestSource] using copiedLength
        exact List.length_eq_zero.mp tailLength
      subst tail
      simp [patternBinderStackLookup, scopeTestReference, scopeTestSource] at selected
      rcases selected with ⟨rfl, rfl⟩
      exact ⟨⟨"x", .integer, []⟩, by simp [scopeTestMetadata], rfl,
        ScopePathPrefix.nil []⟩

example (code : BindingCode)
    (generatedRealization : ∀ offset, offset < 1 →
      code.realize (.generated offset) =
        scopeTestInstantiation.realize (.generated offset)) :
    ∃ binder offset,
      lookup "x" [("x", scopeTestBinder)] = some binder ∧
      offset < 1 ∧ binder.token = instantiateGeneratedToken 4 offset ∧
      5 = 4 + 1 ∧
      copyWithMacros [] 3 9 [] [("x", scopeTestBinder)] 5
          (.atom scopeTestReference) =
        some (.atom (realizeAtom scopeTestInstantiation
          ⟨binder.name, scopeTestReference.origin, .generated offset⟩), 5) ∧
      (abstractAtom code (realizeAtom scopeTestInstantiation
        ⟨binder.name, scopeTestReference.origin, .generated offset⟩)).binding =
          .generated offset ∧
      checkTypedBindingUseAtScopedVar scopeTestInterface scopeTestInstantiation
        ⟨.generated offset, "x", .integer, scopeTestReference.origin, []⟩
        (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) .zero = true ∧
      NLisp.ScopedSyntax.Valid (⟨binder.token, .integer⟩ :: scopeTestBoundedTail) := by
  apply copyPatternWithMacros_typed_scope_reference_abstracted
    scopeTestBoundedTail code scopeTestInstantiation scopeTestInterface [] 2 2 [] []
    4 9 [scopeTestSource] [.atom scopeTestBinder] [("x", scopeTestBinder)] 5
    scopeTestReference .integer [] scopeTestCounterRelation rfl (by decide) rfl
    generatedRealization (by decide) (by decide) (by decide)
  intro binder offset lookupFound tokenEq
  have binderEq : binder = scopeTestBinder := by
    simpa [scopeTestReference, scopeTestBinder, lookup] using lookupFound.symm
  subst binder
  have offsetEq : offset = 0 := by
    simp [scopeTestBinder, instantiateGeneratedToken, freshToken] at tokenEq
    omega
  subst offset
  exact ⟨⟨0, "x", .integer, []⟩, by simp [scopeTestInterface], rfl, rfl, rfl,
    ScopePathPrefix.nil []⟩
