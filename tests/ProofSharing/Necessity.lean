import NLisp.ProofSharing.InterfaceNecessity

open NLisp.ProofSharing

example {Request Observation : Type} (observe : Request → Observation)
    (valid : Request → Prop) :
    (∃ checker : Observation → Bool,
      ∀ request, (checker (observe request) = true ↔ valid request)) ↔
        ObservationConsistent observe valid :=
  observation_checker_exists_iff_consistent observe valid

#print axioms observation_checker_exists_iff_consistent
#print axioms indistinguishable_valid_invalid_implies_not_consistent

example : AtomIdentityRequest.Valid identityPreservedAtom := by
  exact ⟨rfl, rfl, rfl⟩

example : ¬ AtomIdentityRequest.Valid identityChangedAtom := by
  intro valid
  exact (by decide : ¬ (11 : Nat) = 12) valid.2.2

example : observeAtomWithoutIdentity identityPreservedAtom =
    observeAtomWithoutIdentity identityChangedAtom := rfl

example : AtomIdentityRequest.Valid originPreservedAtom := by
  exact ⟨rfl, rfl, rfl⟩

example : ¬ AtomIdentityRequest.Valid originChangedAtom := by
  intro valid
  exact (by decide : ¬ (some 4 : Option Nat) = some 5) valid.2.1

example : observeAtomWithoutOrigin originPreservedAtom =
    observeAtomWithoutOrigin originChangedAtom := rfl

example : TypedContractRequest.Valid integerContractRequest := .int

example : ¬ TypedContractRequest.Valid falseBooleanContractRequest := by
  intro invalid
  cases invalid

example : observeTypedContractWithoutType integerContractRequest =
    observeTypedContractWithoutType falseBooleanContractRequest := rfl

example : HoleAssignmentRequest.Valid correctlyAssignedHoleRequest :=
  correctlyAssignedHoleRequest_valid

example : ¬ HoleAssignmentRequest.Valid incorrectlyAssignedHoleRequest :=
  incorrectlyAssignedHoleRequest_invalid

example : observeHoleAssignmentWithoutHoles correctlyAssignedHoleRequest =
    observeHoleAssignmentWithoutHoles incorrectlyAssignedHoleRequest :=
  holeAssignment_observations_equal

example : GeneratedFreshnessRequest.Valid freshGeneratedRequest := by
  constructor
  · rfl
  · intro binding member
    have bindingEq : binding = ⟨16, NLisp.TypedExpansion.Ty.integer⟩ :=
      by simpa [freshGeneratedRequest] using member
    subst binding
    decide

example : ¬ GeneratedFreshnessRequest.Valid collidingGeneratedRequest := by
  intro valid
  have member : (⟨17, NLisp.TypedExpansion.Ty.integer⟩ : NLisp.ScopedSyntax.Binding) ∈
      collidingGeneratedRequest.destinationScope := by
    simp [collidingGeneratedRequest]
  have notEqual := valid.2 _ member
  exact notEqual rfl

example : NLisp.ScopedSyntax.Valid freshGeneratedRequest.destinationScope := rfl
example : NLisp.ScopedSyntax.Valid collidingGeneratedRequest.destinationScope := rfl

example : freshGeneratedRequest.generatedToken = 3 * 5 + 2 := by
  rfl

example := freshGeneratedRequest_matches_binder_output

example : observeFreshTokenWithoutScope freshGeneratedRequest =
    observeFreshTokenWithoutScope collidingGeneratedRequest := rfl

example : BindingVisibilityRequest.Valid visibleBindingRequest :=
  visibleBindingRequest_valid

example : ¬ BindingVisibilityRequest.Valid invisibleBindingRequest :=
  invisibleBindingRequest_invalid

example : observeBindingVisibilityWithoutScope visibleBindingRequest =
    observeBindingVisibilityWithoutScope invisibleBindingRequest :=
  visibility_observations_equal

example : RuleSelectionRequest.Valid selectedRuleRequest := by
  change (0 == 0) = true ∧
    ∃ holes template,
      NLisp.CExpansion.matchRule selectionRule selectionInput = some (holes, template)
  constructor
  · decide
  · exact ⟨[], .atom ⟨"body", none, 21⟩, rfl⟩

example : ¬ RuleSelectionRequest.Valid wrongOriginRuleRequest := by
  intro valid
  have member := valid.1
  change (1 == 0) = true at member
  have impossible : ¬ ((1 == 0) = true) := by decide
  exact impossible member

example : observeRuleSelectionWithoutOrigin selectedRuleRequest =
    observeRuleSelectionWithoutOrigin wrongOriginRuleRequest := rfl

example : RuleSelectionRequest.Valid concreteSelectedRuleRequest :=
  concreteSelectedRuleRequest_valid

example : ¬ RuleSelectionRequest.Valid concreteWrongOriginRuleRequest :=
  concreteWrongOriginRuleRequest_invalid

example : observeRuleSelectionWithoutOrigin concreteSelectedRuleRequest =
    observeRuleSelectionWithoutOrigin concreteWrongOriginRuleRequest := rfl

example : CheckedRuleSelectionRequest.Valid checkedSelectedRuleRequest :=
  checkedSelectedRuleRequest_valid

example : ¬ CheckedRuleSelectionRequest.Valid checkedWrongOriginRuleRequest :=
  checkedWrongOriginRuleRequest_invalid

example : observeCheckedRuleSelectionWithoutOrigin checkedSelectedRuleRequest =
    observeCheckedRuleSelectionWithoutOrigin checkedWrongOriginRuleRequest := rfl

example : CheckedBindingIdentityRequest.Valid checkedBindingIdentityGood :=
  checkedBindingIdentityGood_valid

example : ¬ CheckedBindingIdentityRequest.Valid checkedBindingIdentityBad :=
  checkedBindingIdentityBad_invalid

example : observeCheckedBindingIdentityWithoutTokens checkedBindingIdentityGood =
    observeCheckedBindingIdentityWithoutTokens checkedBindingIdentityBad :=
  checkedBindingIdentity_observations_equal

example : CheckedOriginRequest.Valid checkedOriginGood := checkedOriginGood_valid

example : ¬ CheckedOriginRequest.Valid checkedOriginBad := checkedOriginBad_invalid

example : observeCheckedOriginWithoutOutputOrigins checkedOriginGood =
    observeCheckedOriginWithoutOutputOrigins checkedOriginBad :=
  checkedOrigin_observations_equal

example : CheckedOriginRequest.Valid checkedNestedOriginGood :=
  checkedNestedOriginGood_valid

example : ¬ CheckedOriginRequest.Valid checkedNestedOriginBad :=
  checkedNestedOriginBad_invalid

example : observeCheckedOriginWithoutOutputOrigins checkedNestedOriginGood =
    observeCheckedOriginWithoutOutputOrigins checkedNestedOriginBad :=
  checkedNestedOrigin_observations_equal

example : CheckedFinalCounterRequest.Valid checkedFinalCounterGood :=
  checkedFinalCounterGood_valid

example : ¬ CheckedFinalCounterRequest.Valid checkedFinalCounterBad :=
  checkedFinalCounterBad_invalid

example : observeCheckedFinalCounterWithoutFinal checkedFinalCounterGood =
    observeCheckedFinalCounterWithoutFinal checkedFinalCounterBad :=
  checkedFinalCounter_observations_equal

example : pathVisibilityInterface.AdmitsTypedBindingUse visiblePathUse :=
  visiblePathUse_admitted

example : ¬ pathVisibilityInterface.AdmitsTypedBindingUse siblingPathUse :=
  siblingPathUse_rejected

example : observeUseWithoutPath visiblePathUse = observeUseWithoutPath siblingPathUse := rfl

example : TypedReaderIdentityRequest.Valid typedReaderIdentityPreserved :=
  ⟨rfl, rfl, rfl⟩

example : ¬ TypedReaderIdentityRequest.Valid typedReaderIdentityChanged := by
  intro valid
  exact (by decide : ¬ (11 : Nat) = 12) (by
    simpa [typedReaderIdentityChanged] using valid.2.2)

example : observeTypedReaderIdentity typedReaderIdentityPreserved =
    observeTypedReaderIdentity typedReaderIdentityChanged :=
  typedReader_identity_observations_equal

example : CompositionBoundaryRequest.Valid compositionBoundaryGood :=
  compositionBoundaryGood_valid

example : ¬ CompositionBoundaryRequest.Valid compositionBoundaryBad :=
  compositionBoundaryBad_invalid

example :
    NLisp.ExpansionCertificate.check [] compositionBoundaryGood.first = true ∧
      NLisp.ExpansionCertificate.check [] compositionBoundaryGood.second = true := by
  decide

example :
    NLisp.ExpansionCertificate.check [] compositionBoundaryBad.first = true ∧
      NLisp.ExpansionCertificate.check [] compositionBoundaryBad.second = true := by
  decide

example : observeCompositionWithoutBoundaryIdentity compositionBoundaryGood =
    observeCompositionWithoutBoundaryIdentity compositionBoundaryBad :=
  compositionBoundary_observations_equal

example : ¬ ObservationConsistent observeCompositionWithoutBoundaryIdentity
    CompositionBoundaryRequest.Valid :=
  trans_boundary_not_observation_consistent

example : ¬ (∃ checker :
    (NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × Bool × Bool) → Bool,
    ∀ request : CompositionBoundaryRequest,
      (checker (observeCompositionWithoutBoundaryIdentity request) = true ↔
        CompositionBoundaryRequest.Valid request)) :=
  trans_boundary_checker_criterion_false

#print axioms indistinguishable_implies_no_checker
#print axioms binding_identity_necessary_for_atom_observation
#print axioms typedReader_identity_information_necessary
#print axioms macro_origin_necessary_for_atom_observation
#print axioms type_contract_necessary_for_term_observation
#print axioms hole_substitution_necessary_for_match_observation
#print axioms freshness_scope_necessary_for_token_observation
#print axioms binding_visibility_necessary_for_scope_observation
#print axioms freshGeneratedRequest_matches_binder_output
#print axioms rule_origin_necessary_for_selection_observation
#print axioms NLisp.CExpansion.matchRule
#print axioms NLisp.CExpansion.holeEntries
#print axioms RuleSelectionRequest.Valid
#print axioms ruleOriginProjection_spec
#print axioms ruleOriginProjection
#print axioms concreteSelectedRuleRequest_valid
#print axioms concreteWrongOriginRuleRequest_invalid
#print axioms concrete_rule_origin_necessary_for_selection_observation
#print axioms checkStep_rule_origin_necessary
#print axioms checkStep_binding_identity_necessary
#print axioms checkedBindingIdentityGood_valid
#print axioms checkedBindingIdentityBad_invalid
#print axioms checkStep_copied_origin_necessary
#print axioms eraseTreeOrigins_nested_example
#print axioms checkedOriginGood_valid
#print axioms checkedOriginBad_invalid
#print axioms checkStep_nested_copied_origin_necessary
#print axioms checkedNestedOriginGood_valid
#print axioms checkedNestedOriginBad_invalid
#print axioms checkStep_final_fresh_counter_necessary
#print axioms trans_boundary_binding_identity_necessary
#print axioms trans_boundary_not_observation_consistent
#print axioms trans_boundary_checker_criterion_false
#print axioms binding_occurrence_path_necessary_for_interface_reuse
#print axioms checkedFinalCounterGood_valid
#print axioms checkedFinalCounterBad_invalid
#print axioms checkedSelectedRuleRequest_valid
#print axioms selectedRuleRequest_valid
#print axioms wrongOriginRuleRequest_invalid
#print axioms ruleSelectionObservations_equal
