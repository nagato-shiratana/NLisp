import NLisp.ProofSharing.RuleTransport
import NLisp.MacroStepSimulation

/-! # Generated pattern binders and typed scoped-use checking

This module composes the production atom-pattern copier with the typed
interface checker. `typedProfile` is the explicit interface-extraction
boundary: it associates the generated offset emitted for a name lookup with
the corresponding visible, typed interface descriptor.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion

/-- Every zero-based generated offset is strictly above the token allocated
at the scope's initial fresh counter. -/
theorem instantiateGeneratedToken_gt_baseFresh (fresh offset : Nat) :
    freshToken fresh < instantiateGeneratedToken fresh offset := by
  simp [freshToken, instantiateGeneratedToken]
  omega

/-- A generated identity that avoids every identity in a valid outer scope
forms a valid extended lexical scope. This is the scope-level side condition
needed when a generated reference theorem is used inside a typed context. -/
theorem generatedHeadScope_valid (instantiation : BindingInstantiation)
    (fresh offset : Nat) (type : NLisp.TypedExpansion.Ty)
    (scopeTail : NLisp.ScopedSyntax.Scope)
    (baseMatches : instantiation.freshBase = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (freshFromTail : ∀ binding, binding ∈ scopeTail →
      instantiateGeneratedToken fresh offset ≠ binding.identity) :
    NLisp.ScopedSyntax.Valid
      ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
         type := type } :: scopeTail) := by
  apply NLisp.ScopedSyntax.valid_cons_of_identity_not_mem
  · exact scopeTailValid
  · intro binding member
    rw [baseMatches]
    exact freshFromTail binding member

/-- If all identities already present in a valid outer scope are bounded by
the initial fresh token, then any binder from the generated interval extends
it to a valid scope without a caller-supplied per-offset collision proof. -/
theorem generatedHeadScope_valid_of_bounded_tail
    (instantiation : BindingInstantiation) (fresh offset : Nat)
    (type : NLisp.TypedExpansion.Ty) (scopeTail : NLisp.ScopedSyntax.Scope)
    (baseMatches : instantiation.freshBase = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (tailBound : ∀ binding, binding ∈ scopeTail →
      binding.identity ≤ freshToken fresh) :
    NLisp.ScopedSyntax.Valid
      ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
         type := type } :: scopeTail) := by
  apply generatedHeadScope_valid instantiation fresh offset type scopeTail
    baseMatches scopeTailValid
  intro binding member
  have generatedAbove := instantiateGeneratedToken_gt_baseFresh fresh offset
  have bounded := tailBound binding member
  omega

/-- Adapter from the scope/counter invariant used by checker-driven macro
steps. It lets callers discharge generated-scope non-collision directly from
`ScopeCounterStateRelation`'s scope-bound component. -/
theorem generatedHeadScope_valid_of_encoded_counter_bound
    (instantiation : BindingInstantiation) (fresh offset : Nat)
    (type : NLisp.TypedExpansion.Ty) (scopeTail : NLisp.ScopedSyntax.Scope)
    (baseMatches : instantiation.freshBase = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (scopeBelow : NLisp.MacroContractPreservation.ScopeIdentitiesBelowEncodedCounter
      scopeTail fresh) :
    NLisp.ScopedSyntax.Valid
      ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
         type := type } :: scopeTail) := by
  apply generatedHeadScope_valid_of_bounded_tail instantiation fresh offset type
    scopeTail baseMatches scopeTailValid
  intro binding member
  have encodedBound := scopeBelow binding member
  simpa [freshToken] using encodedBound

/-- State-relation form of generated scope validity. The initial C/typed
counter agreement converts `ScopeCounterStateRelation`'s existing scope bound
directly into the bound required above. -/
theorem generatedHeadScope_valid_of_scopeCounterStateRelation
    (instantiation : BindingInstantiation) (fresh offset : Nat)
    (type : NLisp.TypedExpansion.Ty) (scopeTail : NLisp.ScopedSyntax.Scope)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {machine : NLisp.MacroStepSimulation.TypedMachineState
      (NLisp.ScopedSyntax.types scopeTail)}
    (counterState : NLisp.MacroStepSimulation.ScopeCounterStateRelation
      scopeTail c machine)
    (counterMatches : c.fresh = fresh)
    (baseMatches : instantiation.freshBase = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail) :
    NLisp.ScopedSyntax.Valid
      ({ identity := instantiateGeneratedToken instantiation.freshBase offset,
         type := type } :: scopeTail) := by
  apply generatedHeadScope_valid_of_encoded_counter_bound instantiation fresh
    offset type scopeTail baseMatches scopeTailValid
  intro binding member
  have stateBound := counterState.2 binding member
  simpa [NLisp.MacroContractPreservation.ScopeIdentitiesBelowEncodedCounter,
    counterMatches] using stateBound

/-- A successful production atom-pattern copy creates a generated rename
target for each source name. If the typed interface profile identifies that
target's offset, then copying a body reference and checking the corresponding
typed scoped use agree on the same generated identity. -/
theorem copyPatternWithMacros_atom_environment_typed_scope_reference
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (macros : List String) (patternFuel bodyFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (copied : List Tree) (finalRenames : Renames) (final : Nat)
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat) (scopeTail : NLisp.ScopedSyntax.Scope)
    (baseMatches : instantiation.freshBase = fresh)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map Atom.name)
    (typedProfile : ∀ (binder : Atom) (offset : Nat),
      lookup reference.name finalRenames = some binder →
      binder.token = instantiateGeneratedToken fresh offset →
      ∃ entry, entry ∈ interface.generated.binders ∧ entry.offset = offset ∧
        entry.name = reference.name ∧ entry.type = useType ∧
        ScopePathPrefix entry.scopePath useScopePath) :
    ∃ binder offset,
      lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalRenames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true := by
  obtain ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq,
      referenceCopy⟩ :=
    copyPatternWithMacros_atom_environment_reference_realizes_generated
      instantiation macros patternFuel bodyFuel holes renames fresh origin sources
      copied finalRenames final reference baseMatches distinct accepted nameMember
  obtain ⟨entry, entryMember, entryOffset, entryName, entryType, visible⟩ :=
    typedProfile binder offset lookupFound tokenEq
  have scopedCheck := checkTypedGeneratedBindingAtHead_complete interface
    instantiation
    ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
    offset scopeTail entry entryMember entryOffset entryName entryType visible rfl
  refine ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq,
    referenceCopy, ?_⟩
  have realizedToken : binder.token =
      instantiateGeneratedToken instantiation.freshBase offset := by
    rw [baseMatches]
    exact tokenEq
  rw [← realizedToken] at scopedCheck
  exact scopedCheck

/-- Compose an actual copied pattern reference with the C/typed scope-counter
invariant. The result carries the copied identity, successful typed-use check,
and validity of the concrete generated-head scope together. -/
theorem copyPatternWithMacros_typed_scope_reference_state_valid
    (scopeTail : NLisp.ScopedSyntax.Scope)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {machine : NLisp.MacroStepSimulation.TypedMachineState
      (NLisp.ScopedSyntax.types scopeTail)}
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (macros : List String) (patternFuel bodyFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (copied : List Tree) (finalRenames : Renames) (final : Nat)
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat)
    (counterState : NLisp.MacroStepSimulation.ScopeCounterStateRelation
      scopeTail c machine)
    (counterMatches : c.fresh = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (baseMatches : instantiation.freshBase = fresh)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map Atom.name)
    (typedProfile : ∀ (binder : Atom) (offset : Nat),
      lookup reference.name finalRenames = some binder →
      binder.token = instantiateGeneratedToken fresh offset →
      ∃ entry, entry ∈ interface.generated.binders ∧ entry.offset = offset ∧
        entry.name = reference.name ∧ entry.type = useType ∧
        ScopePathPrefix entry.scopePath useScopePath) :
    ∃ binder offset,
      lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalRenames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true ∧
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
  obtain ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq,
      referenceCopy, typedCheck⟩ :=
    copyPatternWithMacros_atom_environment_typed_scope_reference
      instantiation interface macros patternFuel bodyFuel holes renames fresh
      origin sources copied finalRenames final reference useType useScopePath
      scopeTail baseMatches distinct accepted nameMember typedProfile
  have scopeValid := generatedHeadScope_valid_of_scopeCounterStateRelation
    instantiation fresh offset useType scopeTail counterState counterMatches
    baseMatches scopeTailValid
  have scopeValidAtCopiedToken :
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
    rw [baseMatches] at scopeValid
    rw [tokenEq]
    exact scopeValid
  exact ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq,
    referenceCopy, typedCheck, scopeValidAtCopiedToken⟩

/-- Let-binding analogue of the pattern theorem: a successful checked binding
schedule identifies the generated token for a source name, and a matching
typed interface descriptor admits the copied body reference in the actual
outer scope. The offset may include allocations performed by initializers. -/
theorem copyBindingsWithMacros_typed_scope_reference_state_valid
    (scopeTail : NLisp.ScopedSyntax.Scope)
    (fresh origin : Nat)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {machine : NLisp.MacroStepSimulation.TypedMachineState
      (NLisp.ScopedSyntax.types scopeTail)}
    (counterState : NLisp.MacroStepSimulation.ScopeCounterStateRelation
      scopeTail c machine)
    (counterMatches : c.fresh = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (macros : List String) (fuel bodyFuel : Nat) (holes : Holes)
    (outside names : Renames)
    (bindings outputs : List Tree) (sources : List Atom)
    (finalNames : Renames) (final : Nat)
    (checked : CheckedBindingSchedule macros holes bindings)
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (baseMatches : instantiation.freshBase = fresh)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh
      bindings = some (outputs, finalNames, final))
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat)
    (nameMember : reference.name ∈ sources.map Atom.name)
    (typedProfile : ∀ (binder : Atom) (offset : Nat),
      lookup reference.name finalNames = some binder →
      binder.token = instantiateGeneratedToken fresh offset →
      ∃ entry, entry ∈ interface.generated.binders ∧ entry.offset = offset ∧
        entry.name = reference.name ∧ entry.type = useType ∧
        ScopePathPrefix entry.scopePath useScopePath) :
    ∃ binder offset,
      lookup reference.name finalNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      offset < checked.totalAdvance ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalNames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true ∧
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
  obtain ⟨binder, offset, lookupFound, offsetMember, tokenEq, offsetBound⟩ :=
    copyBindingsWithMacros_atom_environment_generated_lookup macros fuel origin
      holes outside names fresh bindings outputs sources finalNames final checked
      rows distinct accepted reference.name nameMember
  have generatedRealized :
      instantiation.realize (.generated offset) = binder.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenEq.symm
  have referenceCopy := copyWithMacros_renamed_reference_realizes_binding
    instantiation macros bodyFuel origin final holes finalNames reference binder
      (.generated offset) generatedRealized lookupFound
  obtain ⟨entry, entryMember, entryOffset, entryName, entryType, visible⟩ :=
    typedProfile binder offset lookupFound tokenEq
  have typedCheck := checkTypedGeneratedBindingAtHead_complete interface
    instantiation
    ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
    offset scopeTail entry entryMember entryOffset entryName entryType visible rfl
  have typedCheckAtCopiedToken :
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true := by
    rw [baseMatches] at typedCheck
    rw [tokenEq]
    exact typedCheck
  have scopeValid := generatedHeadScope_valid_of_scopeCounterStateRelation
    instantiation fresh offset useType scopeTail counterState counterMatches
    baseMatches scopeTailValid
  have scopeValidAtCopiedToken :
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
    rw [baseMatches] at scopeValid
    rw [tokenEq]
    exact scopeValid
  exact ⟨binder, offset, lookupFound, offsetMember, offsetBound, tokenEq,
    referenceCopy, typedCheckAtCopiedToken, scopeValidAtCopiedToken⟩

/-- The materialized checked-let interface can supply the generated descriptor
profile for a copied reference. The only occurrence-specific premise is that
the extracted metadata at the selected source index has the reference's type
and is visible at its typed lexical path. -/
theorem copyBindingsWithMacros_materialized_typed_profile
    (interface result : BindingInterface)
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (outside names finalNames : Renames)
    (bindings outputs : List Tree) (sources : List Atom)
    (checked : CheckedBindingSchedule macros holes bindings)
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh
      bindings = some (outputs, finalNames, final))
    (metadata : List GeneratedBindingMetadata) (scopePath useScopePath : List Nat)
    (extracted : extractLetBindingMetadata scopePath bindings = some metadata)
    (materialized : materializeCheckedLetBindingInterface interface checked scopePath =
      some result)
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (nameMember : reference.name ∈ sources.map Atom.name)
    (metadataAtSelectedIndex : ∀ (index offset : Nat),
      (relativeBindingOffsets checked.schedule).get? index = some offset →
      ∃ item, metadata.get? index = some item ∧ item.name = reference.name ∧
        item.type = useType ∧ ScopePathPrefix item.scopePath useScopePath) :
    ∀ (binder : Atom) (offset : Nat),
      lookup reference.name finalNames = some binder →
      binder.token = instantiateGeneratedToken fresh offset →
      ∃ entry, entry ∈ result.generated.binders ∧ entry.offset = offset ∧
        entry.name = reference.name ∧ entry.type = useType ∧
        ScopePathPrefix entry.scopePath useScopePath := by
  obtain ⟨selectedBinder, index, selectedOffset, selectedLookup, _selectedOffsetMember,
      offsetAtIndex, selectedToken, _selectedBound⟩ :=
    copyBindingsWithMacros_atom_environment_generated_lookup_index macros fuel origin
      holes outside names fresh bindings outputs sources finalNames final checked rows
      distinct accepted reference.name nameMember
  intro binder offset lookupFound tokenAtOffset
  have binderEq : binder = selectedBinder := Option.some.inj (lookupFound.symm.trans selectedLookup)
  subst binder
  have offsetEq : offset = selectedOffset :=
    NLisp.ProofSharing.instantiateGeneratedToken_injective fresh
      (tokenAtOffset.symm.trans selectedToken)
  subst offset
  obtain ⟨item, itemAtIndex, itemName, itemType, itemVisible⟩ :=
    metadataAtSelectedIndex index selectedOffset offsetAtIndex
  obtain ⟨descriptorOffsetAt, descriptorMetadataAt⟩ :=
    materializedCheckedLet_descriptor_at_index interface result checked scopePath metadata
      extracted materialized index
  cases descriptorAt : result.generated.binders.get? index with
  | none => simp [descriptorAt, offsetAtIndex] at descriptorOffsetAt
  | some entry =>
      rw [descriptorAt] at descriptorOffsetAt descriptorMetadataAt
      change some entry.offset = (relativeBindingOffsets checked.schedule).get? index
        at descriptorOffsetAt
      change some (GeneratedBindingMetadata.mk entry.name entry.type entry.scopePath) =
        metadata.get? index at descriptorMetadataAt
      have descriptorMember : entry ∈ result.generated.binders := by
        obtain ⟨inBounds, descriptorEq⟩ := List.get?_eq_some.mp descriptorAt
        rw [← descriptorEq]
        exact List.get_mem result.generated.binders index inBounds
      have offsetEq : entry.offset = selectedOffset := by
        have h := descriptorOffsetAt.trans offsetAtIndex
        exact Option.some.inj h
      have metadataEq : GeneratedBindingMetadata.mk entry.name entry.type entry.scopePath =
          item := Option.some.inj (descriptorMetadataAt.trans itemAtIndex)
      refine ⟨entry, descriptorMember, offsetEq, ?_, ?_, ?_⟩
      · have h := congrArg GeneratedBindingMetadata.name metadataEq
        exact h.trans itemName
      · have h := congrArg GeneratedBindingMetadata.type metadataEq
        exact h.trans itemType
      · have h := congrArg GeneratedBindingMetadata.scopePath metadataEq
        have scopeEq : entry.scopePath = item.scopePath := by simpa using h
        simpa [scopeEq] using itemVisible

/-- Materialized-let specialization of the typed scoped-reference theorem.
The binder's interface descriptor is constructed from the selected source
position and checked offset schedule; callers provide only the extracted
metadata fact that the particular typed occurrence has the declared type and
is inside that binder's lexical visibility path. -/
theorem copyBindingsWithMacros_materialized_typed_scope_reference_state_valid
    (scopeTail : NLisp.ScopedSyntax.Scope) (fresh origin : Nat)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {machine : NLisp.MacroStepSimulation.TypedMachineState
      (NLisp.ScopedSyntax.types scopeTail)}
    (counterState : NLisp.MacroStepSimulation.ScopeCounterStateRelation
      scopeTail c machine)
    (counterMatches : c.fresh = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (instantiation : BindingInstantiation) (interface result : BindingInterface)
    (macros : List String) (fuel bodyFuel : Nat) (holes : Holes)
    (outside names finalNames : Renames)
    (bindings outputs : List Tree) (sources : List Atom)
    (final : Nat) (checked : CheckedBindingSchedule macros holes bindings)
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (baseMatches : instantiation.freshBase = fresh)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh
      bindings = some (outputs, finalNames, final))
    (metadata : List GeneratedBindingMetadata) (scopePath : List Nat)
    (extracted : extractLetBindingMetadata scopePath bindings = some metadata)
    (materialized : materializeCheckedLetBindingInterface interface checked scopePath =
      some result)
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat)
    (nameMember : reference.name ∈ sources.map Atom.name)
    (metadataAtSelectedIndex : ∀ (index offset : Nat),
      (relativeBindingOffsets checked.schedule).get? index = some offset →
      ∃ item, metadata.get? index = some item ∧ item.name = reference.name ∧
        item.type = useType ∧ ScopePathPrefix item.scopePath useScopePath) :
    ∃ binder offset,
      lookup reference.name finalNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      offset < checked.totalAdvance ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalNames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      checkTypedBindingUseAtScopedVar result instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true ∧
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
  have typedProfile := copyBindingsWithMacros_materialized_typed_profile
    interface result macros fuel origin fresh final holes outside names finalNames
    bindings outputs sources checked rows distinct accepted metadata scopePath
    useScopePath extracted materialized reference useType nameMember
    metadataAtSelectedIndex
  exact copyBindingsWithMacros_typed_scope_reference_state_valid scopeTail fresh origin
    counterState counterMatches scopeTailValid instantiation result macros fuel bodyFuel
    holes outside names bindings outputs sources finalNames final checked rows distinct
    baseMatches accepted reference useType useScopePath nameMember typedProfile

/-- The checked-schedule let bridge also identifies the abstract binding role
after copying, provided the abstract code realizes every generated offset in
the allocated interval as the invocation does. -/
theorem copyBindingsWithMacros_typed_scope_reference_abstracted
    (scopeTail : NLisp.ScopedSyntax.Scope)
    (fresh origin : Nat)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {machine : NLisp.MacroStepSimulation.TypedMachineState
      (NLisp.ScopedSyntax.types scopeTail)}
    (counterState : NLisp.MacroStepSimulation.ScopeCounterStateRelation
      scopeTail c machine)
    (counterMatches : c.fresh = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (code : BindingCode) (instantiation : BindingInstantiation)
    (interface : BindingInterface)
    (macros : List String) (fuel bodyFuel : Nat) (holes : Holes)
    (outside names : Renames)
    (bindings outputs : List Tree) (sources : List Atom)
    (finalNames : Renames) (final : Nat)
    (checked : CheckedBindingSchedule macros holes bindings)
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (baseMatches : instantiation.freshBase = fresh)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh
      bindings = some (outputs, finalNames, final))
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat)
    (nameMember : reference.name ∈ sources.map Atom.name)
    (typedProfile : ∀ (binder : Atom) (offset : Nat),
      lookup reference.name finalNames = some binder →
      binder.token = instantiateGeneratedToken fresh offset →
      ∃ entry, entry ∈ interface.generated.binders ∧ entry.offset = offset ∧
        entry.name = reference.name ∧ entry.type = useType ∧
        ScopePathPrefix entry.scopePath useScopePath)
    (generatedRealization : ∀ offset, offset < checked.totalAdvance →
      code.realize (.generated offset) = instantiation.realize (.generated offset)) :
    ∃ binder offset,
      lookup reference.name finalNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      offset < checked.totalAdvance ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalNames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      (abstractAtom code (realizeAtom instantiation
        ⟨binder.name, reference.origin, .generated offset⟩)).binding =
          .generated offset ∧
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true ∧
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
  obtain ⟨binder, offset, lookupFound, offsetMember, offsetBound, tokenEq,
      referenceCopy, typedCheck, scopeValid⟩ :=
    copyBindingsWithMacros_typed_scope_reference_state_valid scopeTail fresh origin
      counterState counterMatches scopeTailValid instantiation interface macros fuel
      bodyFuel holes outside names bindings outputs sources finalNames final checked
      rows distinct baseMatches accepted reference useType useScopePath nameMember
      typedProfile
  have abstractRole :
      (abstractAtom code
        (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩)).binding =
        .generated offset := by
    apply abstractAtom_binding_eq_of_realizes code _ (.generated offset)
    simpa [realizeAtom] using generatedRealization offset offsetBound
  exact ⟨binder, offset, lookupFound, offsetMember, offsetBound, tokenEq,
    referenceCopy, abstractRole, typedCheck, scopeValid⟩

/-- If the abstraction code agrees with the invocation on generated roles,
the state-valid copied reference also retains exactly its `.generated offset`
identity after abstraction. -/
theorem copyPatternWithMacros_typed_scope_reference_abstracted
    (scopeTail : NLisp.ScopedSyntax.Scope)
    {c : NLisp.MacroReferenceModel.ExpansionState}
    {machine : NLisp.MacroStepSimulation.TypedMachineState
      (NLisp.ScopedSyntax.types scopeTail)}
    (code : BindingCode) (instantiation : BindingInstantiation)
    (interface : BindingInterface)
    (macros : List String) (patternFuel bodyFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (copied : List Tree) (finalRenames : Renames) (final : Nat)
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat)
    (counterState : NLisp.MacroStepSimulation.ScopeCounterStateRelation
      scopeTail c machine)
    (counterMatches : c.fresh = fresh)
    (scopeTailValid : NLisp.ScopedSyntax.Valid scopeTail)
    (baseMatches : instantiation.freshBase = fresh)
    (generatedRealization : ∀ offset, offset < sources.length →
      code.realize (.generated offset) = instantiation.realize (.generated offset))
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map Atom.name)
    (typedProfile : ∀ (binder : Atom) (offset : Nat),
      lookup reference.name finalRenames = some binder →
      binder.token = instantiateGeneratedToken fresh offset →
      ∃ entry, entry ∈ interface.generated.binders ∧ entry.offset = offset ∧
        entry.name = reference.name ∧ entry.type = useType ∧
        ScopePathPrefix entry.scopePath useScopePath) :
    ∃ binder offset,
      lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalRenames final
        (.atom reference) = some (.atom
          (realizeAtom instantiation
            ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      (abstractAtom code
        (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩)).binding =
            .generated offset ∧
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true ∧
      NLisp.ScopedSyntax.Valid (⟨binder.token, useType⟩ :: scopeTail) := by
  obtain ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq,
      referenceCopy, typedCheck, scopeValid⟩ :=
    copyPatternWithMacros_typed_scope_reference_state_valid scopeTail
      instantiation interface macros patternFuel bodyFuel holes renames fresh
      origin sources copied finalRenames final reference useType useScopePath
      counterState counterMatches scopeTailValid baseMatches distinct accepted
      nameMember typedProfile
  have abstractRole :
      (abstractAtom code
        (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩)).binding =
        .generated offset := by
    apply abstractAtom_binding_eq_of_realizes code _ (.generated offset)
    simpa [realizeAtom] using generatedRealization offset offsetBound
  exact ⟨binder, offset, lookupFound, offsetBound, tokenEq, finalEq,
    referenceCopy, abstractRole, typedCheck, scopeValid⟩

/-- Materialized generated descriptors provide the binder/offset agreement
automatically. The only typed premise left is that metadata at the
shadowing-selected source position has the occurrence's type and is visible
at its scope path. -/
theorem copyPatternWithMacros_materialized_typed_scope_reference
    (instantiation : BindingInstantiation) (interface : BindingInterface)
    (macros : List String) (patternFuel bodyFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (copied : List Tree) (finalRenames : Renames) (final : Nat)
    (reference : Atom) (useType : NLisp.TypedExpansion.Ty)
    (useScopePath : List Nat) (scopeTail : NLisp.ScopedSyntax.Scope)
    (metadata : List GeneratedBindingMetadata)
    (baseMatches : instantiation.freshBase = fresh)
    (metadataNames : metadata.map GeneratedBindingMetadata.name =
      sources.map Atom.name)
    (materialized : materializeGeneratedBindings
      (sequentialBinderOffsets sources.length) metadata =
        some interface.generated.binders)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) = some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map Atom.name)
    (typedAtSelectedPosition : ∀ (copies : List Atom) (binder : Atom)
      (offset : Nat), copies.length = sources.length →
      patternBinderStackLookup reference.name sources copies =
        some (binder, offset) →
      ∃ item, metadata.get? offset = some item ∧ item.type = useType ∧
        ScopePathPrefix item.scopePath useScopePath) :
    ∃ binder offset,
      lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      copyWithMacros macros (bodyFuel + 1) origin holes finalRenames final
        (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) ∧
      checkTypedBindingUseAtScopedVar interface instantiation
        ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
        (⟨binder.token, useType⟩ :: scopeTail) .zero = true := by
  obtain ⟨copiedAtoms, copiedShape, renameShape, copiedLength, finalShape⟩ :=
    copyPatternWithMacros_atom_environment macros patternFuel holes renames fresh
      sources copied finalRenames final accepted
  have tokenProfile : copiedAtoms.map Atom.token =
      counterTokens fresh copiedAtoms.length := by
    calc
      copiedAtoms.map Atom.token =
          NLisp.CMacroCopy.patternTokens (copiedAtoms.map Tree.atom) :=
        (patternTokens_atom_map copiedAtoms).symm
      _ = NLisp.CMacroCopy.patternTokens copied := by rw [copiedShape]
      _ = (sequentialBinderOffsets sources.length).map
            (instantiateGeneratedToken fresh) :=
        by
          simpa [List.length_map] using
            (copyPatternWithMacros_profile_offsets macros patternFuel holes renames fresh
              (sources.map Tree.atom) copied finalRenames final accepted)
      _ = counterTokens fresh copiedAtoms.length := by
        simpa [copiedLength] using
          (counterTokens_eq_relativeOffsets fresh sources.length).symm
  obtain ⟨binder, offset, selected, offsetBound, tokenEq⟩ :=
    patternBinderStackLookup_token_offset reference.name sources copiedAtoms fresh
      copiedLength tokenProfile nameMember
  have concreteLookup : lookup reference.name finalRenames = some binder := by
    rw [renameShape, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq_stack]
    rw [selected]
    simp
  obtain ⟨descriptor, item, descriptorAt, itemAt, descriptorOffset,
      descriptorName, descriptorType, descriptorScope⟩ :=
    patternBinderStackLookup_materialized_typed_descriptor sources copiedAtoms
      reference.name binder offset metadata interface.generated.binders
      metadataNames materialized selected
  obtain ⟨selectedItem, selectedItemAt, itemType, visible⟩ :=
    typedAtSelectedPosition copiedAtoms binder offset copiedLength selected
  have sameItem : item = selectedItem := Option.some.inj (itemAt.symm.trans selectedItemAt)
  subst selectedItem
  have generatedRealized :
      instantiation.realize (.generated offset) = binder.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenEq.symm
  have referenceCopy := copyWithMacros_renamed_reference_realizes_binding
    instantiation macros bodyFuel origin final holes finalRenames reference binder
      (.generated offset) generatedRealized concreteLookup
  have descriptorMember : descriptor ∈ interface.generated.binders := by
    rcases List.get?_eq_some.mp descriptorAt with ⟨inBounds, descriptorEq⟩
    have indexedMember := List.get_mem interface.generated.binders offset inBounds
    rw [descriptorEq] at indexedMember
    exact indexedMember
  have typedCheck := checkTypedGeneratedBindingAtHead_complete interface
    instantiation
    ⟨.generated offset, reference.name, useType, reference.origin, useScopePath⟩
    offset scopeTail descriptor descriptorMember descriptorOffset descriptorName
    (descriptorType.trans itemType) (by
      rw [descriptorScope]
      exact visible) rfl
  refine ⟨binder, offset, concreteLookup, offsetBound, tokenEq, finalShape,
    referenceCopy, ?_⟩
  have realizedToken : binder.token =
      instantiateGeneratedToken instantiation.freshBase offset := by
    rw [baseMatches]
    exact tokenEq
  rw [← realizedToken] at typedCheck
  exact typedCheck

end NLisp.ProofSharing
