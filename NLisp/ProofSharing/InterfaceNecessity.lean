import NLisp.ProofSharing.Instantiation

/-! # Indistinguishability and one binding-identity witness

The generic impossibility result is independent of any particular checker:
if an observation identifies a valid request with an invalid one, no
observation-only decision procedure can be both sound and complete. The
concrete witness below fixes an atom-level observation that retains spelling
and origin but omits the C copier's numeric binding identity. It establishes
necessity only for this explicitly stated atom-preservation judgment; it does
not claim that other interface fields are necessary.
-/

namespace NLisp.ProofSharing

theorem indistinguishable_implies_no_checker
    {Request Observation : Type}
    (observe : Request → Observation)
    (valid : Request → Prop)
    (good bad : Request)
    (sameObservation : observe good = observe bad)
    (goodValid : valid good)
    (badInvalid : ¬ valid bad) :
    ¬ ∃ checker : Observation → Bool,
      ∀ request, (checker (observe request) = true ↔ valid request) := by
  rintro ⟨checker, correct⟩
  have acceptsGood : checker (observe good) = true := (correct good).2 goodValid
  have acceptsBad : checker (observe bad) = true := by
    rw [← sameObservation]
    exact acceptsGood
  exact badInvalid ((correct bad).1 acceptsBad)

/-- An observation is sufficient for a validity judgment precisely when
validity is constant on every fiber of that observation. This is the exact
abstract criterion underlying the field-omission witnesses below. -/
def ObservationConsistent
    {Request Observation : Type} (observe : Request → Observation)
    (valid : Request → Prop) : Prop :=
  ∀ left right, observe left = observe right → (valid left ↔ valid right)

/-- A noncomputable decision procedure obtained by choosing one request from
each nonempty observation fiber. It is used only for the extensional
characterization theorem; production checkers must still provide executable
procedures. -/
noncomputable def observationOnlyChecker
    {Request Observation : Type} (observe : Request → Observation)
    (valid : Request → Prop) (observation : Observation) : Bool := by
  letI : ∀ proposition : Prop, Decidable proposition := Classical.propDecidable
  exact if fiber : ∃ request, observe request = observation then
    decide (valid (Classical.choose fiber))
  else false

/-- Exact characterization of observation-only decision procedures. Thus a
single valid/invalid pair with equal observation refutes sufficiency; if no
such pair exists, classical choice supplies a mathematical checker. -/
theorem observation_checker_exists_iff_consistent
    {Request Observation : Type} (observe : Request → Observation)
    (valid : Request → Prop) :
    (∃ checker : Observation → Bool,
      ∀ request, (checker (observe request) = true ↔ valid request)) ↔
        ObservationConsistent observe valid := by
  letI : ∀ proposition : Prop, Decidable proposition := Classical.propDecidable
  constructor
  · rintro ⟨checker, correct⟩ left right same
    constructor
    · intro leftValid
      have leftAccepted := (correct left).2 leftValid
      have rightAccepted : checker (observe right) = true := by
        rw [← same]
        exact leftAccepted
      exact (correct right).1 rightAccepted
    · intro rightValid
      have rightAccepted := (correct right).2 rightValid
      have leftAccepted : checker (observe left) = true := by
        rw [same]
        exact rightAccepted
      exact (correct left).1 leftAccepted
  · intro consistent
    refine ⟨observationOnlyChecker observe valid, ?_⟩
    intro request
    have fiber : ∃ candidate, observe candidate = observe request :=
      ⟨request, rfl⟩
    simp only [observationOnlyChecker, dif_pos fiber]
    have same : observe (Classical.choose fiber) = observe request :=
      Classical.choose_spec fiber
    have validEquivalent := consistent (Classical.choose fiber) request same
    constructor
    · intro accepted
      exact validEquivalent.mp (of_decide_eq_true accepted)
    · intro requestValid
      exact decide_eq_true (validEquivalent.mpr requestValid)

/-- A concrete valid/invalid pair in one observation fiber is exactly a
counterexample to observation consistency. This converts each omission
witness into a local refutation of the full criterion. -/
theorem indistinguishable_valid_invalid_implies_not_consistent
    {Request Observation : Type} (observe : Request → Observation)
    (valid : Request → Prop) (good bad : Request)
    (sameObservation : observe good = observe bad)
    (goodValid : valid good) (badInvalid : ¬ valid bad) :
    ¬ ObservationConsistent observe valid := by
  intro consistent
  exact badInvalid ((consistent good bad sameObservation).mp goodValid)

/-- A typed-contract request for the independent `TypedExpansion.HasType`
judgment. Its observation omits the promised result type while retaining the
erased term. -/
structure TypedContractRequest where
  term : NLisp.TypedExpansion.Term
  expected : NLisp.TypedExpansion.Ty

def TypedContractRequest.Valid (request : TypedContractRequest) : Prop :=
  NLisp.TypedExpansion.HasType [] request.term request.expected

def observeTypedContractWithoutType (request : TypedContractRequest) :=
  request.term

def integerContractRequest : TypedContractRequest :=
  ⟨.int 3, .integer⟩

def falseBooleanContractRequest : TypedContractRequest :=
  ⟨.int 3, .boolean⟩

/-- In the actual typed calculus, hiding the contract type makes a valid
integer result indistinguishable from an invalid boolean contract. -/
theorem type_contract_necessary_for_term_observation :
    ¬ ∃ checker : NLisp.TypedExpansion.Term → Bool,
      ∀ request,
        (checker (observeTypedContractWithoutType request) = true ↔
          TypedContractRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeTypedContractWithoutType TypedContractRequest.Valid
    integerContractRequest falseBooleanContractRequest
  · rfl
  · exact .int
  · intro invalid
    cases invalid

/-- A concrete hole-assignment request for the production rule matcher. -/
structure HoleAssignmentRequest where
  rule : NLisp.CMacroCopy.Tree
  input : NLisp.CMacroCopy.Tree
  holes : NLisp.CMacroCopy.Holes
  template : NLisp.CMacroCopy.Tree

def HoleAssignmentRequest.Valid (request : HoleAssignmentRequest) : Prop :=
  NLisp.CExpansion.matchRule request.rule request.input =
    some (request.holes, request.template)

/-- The request's observation omits the claimed hole substitution, but retains
the source rule, call, and template. -/
def observeHoleAssignmentWithoutHoles (request : HoleAssignmentRequest) :=
  (request.rule, request.input, request.template)

private def holeReuseHead : NLisp.CMacroCopy.Atom := ⟨"choose", none, 30⟩
private def holeReuseParameter : NLisp.CMacroCopy.Atom := ⟨"x", none, 31⟩
private def holeReuseArgument : NLisp.CMacroCopy.Tree :=
  .atom ⟨"left", none, 32⟩
private def wrongHoleReuseArgument : NLisp.CMacroCopy.Tree :=
  .atom ⟨"right", none, 33⟩

private def holeReuseRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom holeReuseHead, .atom holeReuseParameter],
    .atom holeReuseHead, .atom holeReuseHead, .atom holeReuseParameter]

private def holeReuseInput : NLisp.CMacroCopy.Tree :=
  .list [.atom holeReuseHead, holeReuseArgument]

def correctlyAssignedHoleRequest : HoleAssignmentRequest :=
  ⟨holeReuseRule, holeReuseInput, [("x", holeReuseArgument)],
    .atom holeReuseParameter⟩

def incorrectlyAssignedHoleRequest : HoleAssignmentRequest :=
  ⟨holeReuseRule, holeReuseInput, [("x", wrongHoleReuseArgument)],
    .atom holeReuseParameter⟩

theorem correctlyAssignedHoleRequest_valid :
    HoleAssignmentRequest.Valid correctlyAssignedHoleRequest := by
  rfl

theorem incorrectlyAssignedHoleRequest_invalid :
    ¬ HoleAssignmentRequest.Valid incorrectlyAssignedHoleRequest := by
  simp [HoleAssignmentRequest.Valid, incorrectlyAssignedHoleRequest,
    holeReuseRule, holeReuseInput, holeReuseHead, holeReuseParameter,
    holeReuseArgument, wrongHoleReuseArgument,
    NLisp.CExpansion.matchRule, NLisp.CExpansion.holeEntries]

theorem holeAssignment_observations_equal :
    observeHoleAssignmentWithoutHoles correctlyAssignedHoleRequest =
      observeHoleAssignmentWithoutHoles incorrectlyAssignedHoleRequest := rfl

/-- Hole-substitution information is necessary for the stated concrete
`matchRule` observation: the same rule, input, and template admit one correct
assignment and one incorrect assignment. -/
theorem hole_substitution_necessary_for_match_observation :
    ¬ ∃ checker :
        (NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree ×
          NLisp.CMacroCopy.Tree) → Bool,
      ∀ request,
        (checker (observeHoleAssignmentWithoutHoles request) = true ↔
          HoleAssignmentRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeHoleAssignmentWithoutHoles HoleAssignmentRequest.Valid
    correctlyAssignedHoleRequest incorrectlyAssignedHoleRequest
  · exact holeAssignment_observations_equal
  · exact correctlyAssignedHoleRequest_valid
  · exact incorrectlyAssignedHoleRequest_invalid

/-- Atom-level reuse request. The judgment requires exact identity
preservation in addition to preserving printed name and origin. -/
structure AtomIdentityRequest where
  source : NLisp.CMacroCopy.Atom
  target : NLisp.CMacroCopy.Atom
  deriving DecidableEq, Repr

def AtomIdentityRequest.Valid (request : AtomIdentityRequest) : Prop :=
  request.source.name = request.target.name ∧
  request.source.origin = request.target.origin ∧
  request.source.token = request.target.token

/-- This observation deliberately records all atom fields except the binding
identity. -/
def observeAtomWithoutIdentity (request : AtomIdentityRequest) :
    String × Option Nat × String × Option Nat :=
  (request.source.name, request.source.origin,
    request.target.name, request.target.origin)

def identityPreservedAtom : AtomIdentityRequest :=
  ⟨⟨"x", some 4, 11⟩, ⟨"x", some 4, 11⟩⟩

def identityChangedAtom : AtomIdentityRequest :=
  ⟨⟨"x", some 4, 11⟩, ⟨"x", some 4, 12⟩⟩

theorem binding_identity_necessary_for_atom_observation :
    ¬ ∃ checker : (String × Option Nat × String × Option Nat) → Bool,
      ∀ request,
        (checker (observeAtomWithoutIdentity request) = true ↔
          AtomIdentityRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeAtomWithoutIdentity AtomIdentityRequest.Valid
    identityPreservedAtom identityChangedAtom
  · rfl
  · exact ⟨rfl, rfl, rfl⟩
  · intro validRequest
    exact (by decide : ¬ (11 : Nat) = 12) validRequest.2.2

/-- A concrete identity-recovery request for the production typed atom reader.
The typed environment is built from the C name-entry list, so reading an atom
with spelling `x` yields the same variable independently of its concrete token.
The validity judgment asks whether the source-to-target atom copy preserves
the complete atom identity. -/
structure TypedReaderIdentityRequest where
  source : NLisp.CMacroCopy.Atom
  target : NLisp.CMacroCopy.Atom
  deriving DecidableEq, Repr

def typedReaderIdentityEnvironment :
    NLisp.MacroContractPreservation.TypedHoleEnvironment [.integer] :=
  typedEnvironmentOfNameEntries (fun _ => NLisp.TypedExpansion.Ty.integer)
    [⟨"x", 11, 0⟩]

def TypedReaderIdentityRequest.Valid (request : TypedReaderIdentityRequest) : Prop :=
  request.source.name = request.target.name ∧
  request.source.origin = request.target.origin ∧
  request.source.token = request.target.token

/-- The observation is exactly the typed reader output. Neither source token
nor origin is retained in the decoded expression. -/
def observeTypedReaderIdentity (request : TypedReaderIdentityRequest) :=
  NLisp.MacroContractPreservation.readTyped typedReaderIdentityEnvironment
    (.atom request.source)

def typedReaderIdentityPreserved : TypedReaderIdentityRequest :=
  ⟨⟨"x", some 4, 11⟩, ⟨"x", some 4, 11⟩⟩

def typedReaderIdentityChanged : TypedReaderIdentityRequest :=
  ⟨⟨"x", some 4, 12⟩, ⟨"x", some 4, 11⟩⟩

theorem typedReader_identity_observations_equal :
    observeTypedReaderIdentity typedReaderIdentityPreserved =
      observeTypedReaderIdentity typedReaderIdentityChanged := by
  exact readTyped_eq_of_same_atom_name typedReaderIdentityEnvironment
    typedReaderIdentityPreserved.source typedReaderIdentityChanged.source rfl

theorem typedReader_identity_information_necessary :
    ¬ ∃ checker : Option
        (Σ type, NLisp.MacroContractPreservation.MacroExpr [.integer] type) → Bool,
      ∀ request,
        (checker (observeTypedReaderIdentity request) = true ↔
          request.Valid) := by
  apply indistinguishable_implies_no_checker
    observeTypedReaderIdentity TypedReaderIdentityRequest.Valid
    typedReaderIdentityPreserved typedReaderIdentityChanged
  · exact typedReader_identity_observations_equal
  · exact ⟨rfl, rfl, rfl⟩
  · intro valid
    exact (by decide : ¬ (11 : Nat) = 12) (by
      simpa [typedReaderIdentityChanged] using valid.2.2)

/-- An observation that preserves both binding identities and spellings, but
omits the definition-site origin metadata. -/
def observeAtomWithoutOrigin (request : AtomIdentityRequest) :
    String × Nat × String × Nat :=
  (request.source.name, request.source.token,
    request.target.name, request.target.token)

def originPreservedAtom : AtomIdentityRequest :=
  ⟨⟨"x", some 4, 11⟩, ⟨"x", some 4, 11⟩⟩

def originChangedAtom : AtomIdentityRequest :=
  ⟨⟨"x", some 4, 11⟩, ⟨"x", some 5, 11⟩⟩

theorem macro_origin_necessary_for_atom_observation :
    ¬ ∃ checker : (String × Nat × String × Nat) → Bool,
      ∀ request,
        (checker (observeAtomWithoutOrigin request) = true ↔
          AtomIdentityRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeAtomWithoutOrigin AtomIdentityRequest.Valid
    originPreservedAtom originChangedAtom
  · rfl
  · exact ⟨rfl, rfl, rfl⟩
  · intro validRequest
    exact (by decide : ¬ (some 4 : Option Nat) = some 5) validRequest.2.1

/-- A generated binding identity together with the identities already in the
destination scope. -/
structure GeneratedFreshnessRequest where
  counter : Nat
  destinationScope : NLisp.ScopedSyntax.Scope

def GeneratedFreshnessRequest.generatedToken (request : GeneratedFreshnessRequest) : Nat :=
  freshToken request.counter

def GeneratedFreshnessRequest.Valid (request : GeneratedFreshnessRequest) : Prop :=
  NLisp.ScopedSyntax.Valid request.destinationScope ∧
    ∀ binding, binding ∈ request.destinationScope →
      request.generatedToken ≠ binding.identity

/-- The candidate token is visible, but the destination scope is omitted. -/
def observeFreshTokenWithoutScope (request : GeneratedFreshnessRequest) : Nat :=
  request.generatedToken

def freshGeneratedRequest : GeneratedFreshnessRequest :=
  ⟨5, [⟨16, .integer⟩]⟩

def collidingGeneratedRequest : GeneratedFreshnessRequest :=
  ⟨5, [⟨17, .integer⟩]⟩

/-- Concrete successful invocation of `CMacroCopy.binder`: starting at counter
4, copying the identifier binder `x` allocates counter 5 and token 17. The
freshness witness above uses this exact generated token. -/
theorem freshGeneratedRequest_matches_binder_output :
    ∃ names,
      NLisp.CMacroCopy.binder [] [] 4
        (.atom ⟨"x", none, 11⟩) =
          some (.atom ⟨"#%nlisp5", none, 17⟩, names, 5) ∧
      freshGeneratedRequest.generatedToken = 17 := by
  refine ⟨[("x", ⟨"#%nlisp5", none, 17⟩)], ?_, ?_⟩
  · decide
  · rfl

theorem freshness_scope_necessary_for_token_observation :
    ¬ ∃ checker : Nat → Bool,
      ∀ request,
        (checker (observeFreshTokenWithoutScope request) = true ↔
          GeneratedFreshnessRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeFreshTokenWithoutScope GeneratedFreshnessRequest.Valid
    freshGeneratedRequest collidingGeneratedRequest
  · rfl
  · constructor
    · rfl
    · intro binding member
      have bindingEq : binding = ⟨16, NLisp.TypedExpansion.Ty.integer⟩ :=
        by simpa [freshGeneratedRequest] using member
      subst binding
      decide
  · intro validRequest
    have member : (⟨17, NLisp.TypedExpansion.Ty.integer⟩ : NLisp.ScopedSyntax.Binding) ∈
        collidingGeneratedRequest.destinationScope := by
      simp [collidingGeneratedRequest]
    have notEqual := validRequest.2 _ member
    exact notEqual rfl

/-- A request to reuse a reference to a binding in a destination lexical
scope. Visibility is represented by membership in the scoped typed-calculus
environment, independently of the binding's printed spelling. -/
structure BindingVisibilityRequest where
  scope : NLisp.ScopedSyntax.Scope
  identity : Nat

def BindingVisibilityRequest.Valid (request : BindingVisibilityRequest) : Prop :=
  NLisp.ScopedSyntax.Valid request.scope ∧
    request.identity ∈ request.scope.map NLisp.ScopedSyntax.Binding.identity

/-- The binding's identity is observed, but the destination scope is omitted. -/
def observeBindingVisibilityWithoutScope (request : BindingVisibilityRequest) :=
  request.identity

def visibleBindingRequest : BindingVisibilityRequest :=
  ⟨[⟨70, .integer⟩], 70⟩

def invisibleBindingRequest : BindingVisibilityRequest :=
  ⟨[⟨71, .integer⟩], 70⟩

theorem visibleBindingRequest_valid :
    BindingVisibilityRequest.Valid visibleBindingRequest := by
  constructor
  · rfl
  · simp [visibleBindingRequest]

theorem invisibleBindingRequest_invalid :
    ¬ BindingVisibilityRequest.Valid invisibleBindingRequest := by
  intro valid
  have absent : (70 : Nat) ∉
      invisibleBindingRequest.scope.map NLisp.ScopedSyntax.Binding.identity := by
    simp [invisibleBindingRequest]
  exact absent valid.2

theorem visibility_observations_equal :
    observeBindingVisibilityWithoutScope visibleBindingRequest =
      observeBindingVisibilityWithoutScope invisibleBindingRequest := rfl

theorem binding_visibility_necessary_for_scope_observation :
    ¬ ∃ checker : Nat → Bool,
      ∀ request,
        (checker (observeBindingVisibilityWithoutScope request) = true ↔
          BindingVisibilityRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeBindingVisibilityWithoutScope BindingVisibilityRequest.Valid
    visibleBindingRequest invisibleBindingRequest
  · exact visibility_observations_equal
  · exact visibleBindingRequest_valid
  · exact invisibleBindingRequest_invalid

/-- A concrete interface with one external binding visible below syntax path
`[0]`. -/
def pathVisibilityInterface : BindingInterface :=
  ⟨[], [], [⟨0, "x", .integer, some 9, [0]⟩], [], ⟨0, []⟩, [], .integer⟩

def visiblePathUse : TypedBindingUse :=
  ⟨.external 0, "x", .integer, some 9, [0, 1]⟩

def siblingPathUse : TypedBindingUse :=
  ⟨.external 0, "x", .integer, some 9, [1, 1]⟩

/-- Erase only the occurrence path while preserving binding role, spelling,
type, and origin. -/
def observeUseWithoutPath (use : TypedBindingUse) :=
  (use.binding, use.name, use.type, use.origin)

theorem visiblePathUse_admitted :
    pathVisibilityInterface.AdmitsTypedBindingUse visiblePathUse := by
  refine ⟨⟨0, "x", .integer, some 9, [0]⟩, by simp [pathVisibilityInterface],
    rfl, rfl, rfl, rfl, ?_⟩
  exact .cons (.nil _)

theorem siblingPathUse_rejected :
    ¬ pathVisibilityInterface.AdmitsTypedBindingUse siblingPathUse := by
  intro admitted
  rcases admitted with ⟨entry, member, slot, name, type, origin, pathPrefix⟩
  simp [pathVisibilityInterface] at member
  subst entry
  change ScopePathPrefix [0] [1, 1] at pathPrefix
  cases pathPrefix

theorem binding_occurrence_path_necessary_for_interface_reuse :
    ¬ ∃ checker :
        (AbstractBinding × String × NLisp.TypedExpansion.Ty × Option Nat) → Bool,
      ∀ use : TypedBindingUse,
        (checker (observeUseWithoutPath use) = true ↔
          pathVisibilityInterface.AdmitsTypedBindingUse use) := by
  apply indistinguishable_implies_no_checker
    observeUseWithoutPath pathVisibilityInterface.AdmitsTypedBindingUse
    visiblePathUse siblingPathUse
  · rfl
  · exact visiblePathUse_admitted
  · exact siblingPathUse_rejected

/-- A request to justify selecting a concrete macro rule at an origin. `activeOrigin`
is an abstract predicate for the rule environment's origin projection. -/
structure RuleSelectionRequest where
  /-- Abstract origin-eligibility projection of the active rule environment. -/
  activeOrigin : Nat → Bool
  origin : Nat
  rule : NLisp.CMacroCopy.Tree
  input : NLisp.CMacroCopy.Tree

def RuleSelectionRequest.Valid (request : RuleSelectionRequest) : Prop :=
  request.activeOrigin request.origin = true ∧
    ∃ holes template,
      NLisp.CExpansion.matchRule request.rule request.input = some (holes, template)

/-- Concrete origin-eligibility projection used by the existing certificate
checker for a fixed rule payload. -/
noncomputable def ruleOriginProjection
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (rule : NLisp.CMacroCopy.Tree) : Nat → Bool :=
  fun origin => decide ((origin, rule) ∈ rules)

theorem ruleOriginProjection_spec
    (rules : List (Nat × NLisp.CMacroCopy.Tree))
    (rule : NLisp.CMacroCopy.Tree) (origin : Nat) :
    ruleOriginProjection rules rule origin = true ↔ (origin, rule) ∈ rules := by
  simp [ruleOriginProjection]

/-- The active-origin projection and actual matching payload remain observable;
only the origin selected for that payload is omitted. -/
def observeRuleSelectionWithoutOrigin (request : RuleSelectionRequest) :=
  (request.activeOrigin, request.rule, request.input)

private def selectionMacroAtom : NLisp.CMacroCopy.Atom := ⟨"m", none, 20⟩

private def selectionBodyAtom : NLisp.CMacroCopy.Atom := ⟨"body", none, 21⟩

def selectionRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom selectionMacroAtom], .atom selectionMacroAtom,
    .atom selectionMacroAtom, .atom selectionBodyAtom]

def selectionInput : NLisp.CMacroCopy.Tree := .list [.atom selectionMacroAtom]

def selectedRuleRequest : RuleSelectionRequest :=
  ⟨fun origin => origin == 0, 0, selectionRule, selectionInput⟩

def wrongOriginRuleRequest : RuleSelectionRequest :=
  ⟨fun origin => origin == 0, 1, selectionRule, selectionInput⟩

theorem selectedRuleRequest_valid : RuleSelectionRequest.Valid selectedRuleRequest := by
  constructor
  · change (0 == 0) = true
    decide
  · exact ⟨[], .atom ⟨"body", none, 21⟩, rfl⟩

theorem wrongOriginRuleRequest_invalid : ¬ RuleSelectionRequest.Valid wrongOriginRuleRequest := by
  intro validRequest
  have member := validRequest.1
  change (1 == 0) = true at member
  have impossible : ¬ ((1 == 0) = true) := by decide
  exact impossible member

theorem ruleSelectionObservations_equal :
    observeRuleSelectionWithoutOrigin selectedRuleRequest =
      observeRuleSelectionWithoutOrigin wrongOriginRuleRequest := rfl

theorem rule_origin_necessary_for_selection_observation :
    ¬ ∃ checker :
        ((Nat → Bool) × NLisp.CMacroCopy.Tree ×
          NLisp.CMacroCopy.Tree) → Bool, ∀ request,
      (checker (observeRuleSelectionWithoutOrigin request) = true ↔
        RuleSelectionRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeRuleSelectionWithoutOrigin RuleSelectionRequest.Valid
    selectedRuleRequest wrongOriginRuleRequest
  · exact ruleSelectionObservations_equal
  · exact selectedRuleRequest_valid
  · exact wrongOriginRuleRequest_invalid

noncomputable def concreteSelectedRuleRequest : RuleSelectionRequest :=
  ⟨ruleOriginProjection [(0, selectionRule)] selectionRule,
    0, selectionRule, selectionInput⟩

noncomputable def concreteWrongOriginRuleRequest : RuleSelectionRequest :=
  ⟨ruleOriginProjection [(0, selectionRule)] selectionRule,
    1, selectionRule, selectionInput⟩

theorem concreteSelectedRuleRequest_valid :
    RuleSelectionRequest.Valid concreteSelectedRuleRequest := by
  constructor
  · change ruleOriginProjection [(0, selectionRule)] selectionRule 0 = true
    rw [ruleOriginProjection_spec]
    exact List.Mem.head _
  · exact ⟨[], .atom ⟨"body", none, 21⟩, rfl⟩

theorem concreteWrongOriginRuleRequest_invalid :
    ¬ RuleSelectionRequest.Valid concreteWrongOriginRuleRequest := by
  intro validRequest
  have active := validRequest.1
  change ruleOriginProjection [(0, selectionRule)] selectionRule 1 = true at active
  have impossible :
      ruleOriginProjection [(0, selectionRule)] selectionRule 1 = false := by
    rfl
  rw [active] at impossible
  contradiction

theorem concreteRuleSelectionObservations_equal :
    observeRuleSelectionWithoutOrigin concreteSelectedRuleRequest =
      observeRuleSelectionWithoutOrigin concreteWrongOriginRuleRequest := rfl

theorem concrete_rule_origin_necessary_for_selection_observation :
    ¬ ∃ checker :
        ((Nat → Bool) × NLisp.CMacroCopy.Tree ×
          NLisp.CMacroCopy.Tree) → Bool, ∀ request,
      (checker (observeRuleSelectionWithoutOrigin request) = true ↔
        RuleSelectionRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeRuleSelectionWithoutOrigin RuleSelectionRequest.Valid
    concreteSelectedRuleRequest concreteWrongOriginRuleRequest
  · exact concreteRuleSelectionObservations_equal
  · exact concreteSelectedRuleRequest_valid
  · exact concreteWrongOriginRuleRequest_invalid

/-- The same omission witness stated directly against the production
`ExpansionCertificate.checkStep`, including its concrete rule list, fuel,
fresh counter, input, and output. Only the selected origin is hidden. -/
structure CheckedRuleSelectionRequest where
  origin : Nat
  fuel : Nat
  fresh : Nat
  final : Nat
  rules : List (Nat × NLisp.CMacroCopy.Tree)
  rule : NLisp.CMacroCopy.Tree
  input : NLisp.CMacroCopy.Tree
  output : NLisp.CMacroCopy.Tree

def CheckedRuleSelectionRequest.Valid (request : CheckedRuleSelectionRequest) : Prop :=
  NLisp.ExpansionCertificate.checkStep request.rules request.origin
    request.fuel request.fresh request.final request.rule request.input
    request.output = true

def observeCheckedRuleSelectionWithoutOrigin
    (request : CheckedRuleSelectionRequest) :=
  (request.fuel, request.fresh, request.final, request.rules,
    request.rule, request.input, request.output)

private def checkedLoopHead : NLisp.CMacroCopy.Atom := ⟨"loop", none, 41⟩

private def checkedLoopInput : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"loop", some 0, 41⟩]

private def checkedLoopRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom checkedLoopHead], .atom checkedLoopHead,
    .atom checkedLoopHead, .list [.atom checkedLoopHead]]

def checkedSelectedRuleRequest : CheckedRuleSelectionRequest :=
  ⟨0, 2, 41, 41, [(0, checkedLoopRule)], checkedLoopRule,
    checkedLoopInput, checkedLoopInput⟩

def checkedWrongOriginRuleRequest : CheckedRuleSelectionRequest :=
  ⟨1, 2, 41, 41, [(0, checkedLoopRule)], checkedLoopRule,
    checkedLoopInput, checkedLoopInput⟩

theorem checkedSelectedRuleRequest_valid :
    CheckedRuleSelectionRequest.Valid checkedSelectedRuleRequest := by
  change NLisp.ExpansionCertificate.checkStep [(0, checkedLoopRule)] 0 2 41 41
    checkedLoopRule checkedLoopInput checkedLoopInput = true
  decide

theorem checkedWrongOriginRuleRequest_invalid :
    ¬ CheckedRuleSelectionRequest.Valid checkedWrongOriginRuleRequest := by
  change ¬ (NLisp.ExpansionCertificate.checkStep [(0, checkedLoopRule)] 1 2 41 41
    checkedLoopRule checkedLoopInput checkedLoopInput = true)
  decide

theorem checkedRuleSelectionObservations_equal :
    observeCheckedRuleSelectionWithoutOrigin checkedSelectedRuleRequest =
      observeCheckedRuleSelectionWithoutOrigin checkedWrongOriginRuleRequest := rfl

theorem checkStep_rule_origin_necessary :
    ¬ ∃ checker :
        (Nat × Nat × Nat × List (Nat × NLisp.CMacroCopy.Tree) ×
          NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree) → Bool,
      ∀ request : CheckedRuleSelectionRequest,
        (checker (observeCheckedRuleSelectionWithoutOrigin request) = true ↔
          CheckedRuleSelectionRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeCheckedRuleSelectionWithoutOrigin CheckedRuleSelectionRequest.Valid
    checkedSelectedRuleRequest checkedWrongOriginRuleRequest
  · exact checkedRuleSelectionObservations_equal
  · exact checkedSelectedRuleRequest_valid
  · exact checkedWrongOriginRuleRequest_invalid

/-- Erase only numeric binding identities from concrete syntax, retaining
names, origins, tree shape, rules, inputs, counters, and the claimed output. -/
private def eraseTreeTokens : NLisp.CMacroCopy.Tree → NLisp.CMacroCopy.Tree
  | .list [.atom letHead,
      .list [.list [.list [.atom name, .atom ty], .atom value]], .atom reference] =>
      .list [.atom {letHead with token := 0},
        .list [.list [.list [.atom {name with token := 0}, .atom {ty with token := 0}],
          .atom {value with token := 0}]],
        .atom {reference with token := 0}]
  | tree => tree

/-- Erase only origin metadata from a tree, preserving spelling, binding
identity tokens, shape, and all data outside the tree. -/
private noncomputable def eraseTreeOrigins : NLisp.CMacroCopy.Tree → NLisp.CMacroCopy.Tree :=
  NLisp.CMacroCopy.Tree.rec
    (motive_1 := fun _ => NLisp.CMacroCopy.Tree)
    (motive_2 := fun _ => List NLisp.CMacroCopy.Tree)
    (fun atom => NLisp.CMacroCopy.Tree.atom { atom with origin := none })
    (fun _ children => NLisp.CMacroCopy.Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

theorem eraseTreeOrigins_nested_example :
    eraseTreeOrigins (.list [
      .atom ⟨"outer", some 4, 10⟩,
      .list [.atom ⟨"inner", some 8, 11⟩]]) =
      .list [
        .atom ⟨"outer", none, 10⟩,
        .list [.atom ⟨"inner", none, 11⟩]] := by
  rfl

structure CheckedBindingIdentityRequest where
  rules : List (Nat × NLisp.CMacroCopy.Tree)
  (origin fuel fresh final : Nat)
  (rule input output : NLisp.CMacroCopy.Tree)

def CheckedBindingIdentityRequest.Valid (request : CheckedBindingIdentityRequest) : Prop :=
  NLisp.ExpansionCertificate.checkStep request.rules request.origin request.fuel
    request.fresh request.final request.rule request.input request.output = true

def observeCheckedBindingIdentityWithoutTokens
    (request : CheckedBindingIdentityRequest) :=
  (request.rules, request.origin, request.fuel, request.fresh, request.final,
    request.rule, request.input, eraseTreeTokens request.output)

private def identityMacroHead : NLisp.CMacroCopy.Atom := ⟨"bind", none, 51⟩
private def identityMacroCall : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"bind", some 0, 51⟩]
private def identityBinder : NLisp.CMacroCopy.Atom := ⟨"x", none, 52⟩
private def identityLetHead : NLisp.CMacroCopy.Atom := ⟨"let", none, 53⟩
private def identityValue : NLisp.CMacroCopy.Atom := ⟨"7", none, 54⟩
private def identityLetTemplate : NLisp.CMacroCopy.Tree :=
  .list [.atom identityLetHead,
    .list [.list [.list [.atom identityBinder, .atom ⟨"Integer", none, 55⟩],
      .atom identityValue]], .atom identityBinder]
private def identityMacroRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom identityMacroHead], .atom identityMacroHead,
    .atom identityMacroHead, identityLetTemplate]
private def identityMacroRules : List (Nat × NLisp.CMacroCopy.Tree) :=
  [(0, identityMacroRule)]
private def identityCopiedToken : Nat := 3 * 31 + 2
private def identityCorrectOutput : NLisp.CMacroCopy.Tree :=
  .list [.atom identityLetHead,
    .list [.list [.list [.atom ⟨"#%nlisp31", none, identityCopiedToken⟩,
      .atom ⟨"Integer", none, 55⟩], .atom ⟨"7", some 0, 54⟩]],
    .atom ⟨"#%nlisp31", none, identityCopiedToken⟩]
private def identityWrongOutput : NLisp.CMacroCopy.Tree :=
  .list [.atom identityLetHead,
    .list [.list [.list [.atom ⟨"#%nlisp31", none, identityCopiedToken + 1⟩,
      .atom ⟨"Integer", none, 55⟩], .atom ⟨"7", some 0, 54⟩]],
    .atom ⟨"#%nlisp31", none, identityCopiedToken + 1⟩]

def checkedBindingIdentityGood : CheckedBindingIdentityRequest :=
  ⟨identityMacroRules, 0, 20, 30, 31, identityMacroRule, identityMacroCall,
    identityCorrectOutput⟩

def checkedBindingIdentityBad : CheckedBindingIdentityRequest :=
  ⟨identityMacroRules, 0, 20, 30, 31, identityMacroRule, identityMacroCall,
    identityWrongOutput⟩

theorem checkedBindingIdentityGood_valid :
    CheckedBindingIdentityRequest.Valid checkedBindingIdentityGood := by
  change NLisp.ExpansionCertificate.checkStep identityMacroRules 0 20 30 31
    identityMacroRule identityMacroCall identityCorrectOutput = true
  decide

theorem checkedBindingIdentityBad_invalid :
    ¬ CheckedBindingIdentityRequest.Valid checkedBindingIdentityBad := by
  change ¬ (NLisp.ExpansionCertificate.checkStep identityMacroRules 0 20 30 31
    identityMacroRule identityMacroCall identityWrongOutput = true)
  decide

theorem checkedBindingIdentity_observations_equal :
    observeCheckedBindingIdentityWithoutTokens checkedBindingIdentityGood =
      observeCheckedBindingIdentityWithoutTokens checkedBindingIdentityBad := rfl

/-- The production tree checker distinguishes a correct generated binding
identity from a changed one, while the stated observation erases every token.
This is a concrete `checkStep` necessity result for the binding-token field. -/
theorem checkStep_binding_identity_necessary :
    ¬ ∃ checker :
        (List (Nat × NLisp.CMacroCopy.Tree) × Nat × Nat × Nat × Nat ×
          NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree) → Bool,
      ∀ request : CheckedBindingIdentityRequest,
        (checker (observeCheckedBindingIdentityWithoutTokens request) = true ↔
          CheckedBindingIdentityRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeCheckedBindingIdentityWithoutTokens CheckedBindingIdentityRequest.Valid
    checkedBindingIdentityGood checkedBindingIdentityBad
  · exact checkedBindingIdentity_observations_equal
  · exact checkedBindingIdentityGood_valid
  · exact checkedBindingIdentityBad_invalid

/-- A production `checkStep` request whose copied literal identifier receives
the active definition-site origin from `CMacroCopy.copy`. -/
structure CheckedOriginRequest where
  rules : List (Nat × NLisp.CMacroCopy.Tree)
  (origin fuel fresh final : Nat)
  (rule input output : NLisp.CMacroCopy.Tree)

def CheckedOriginRequest.Valid (request : CheckedOriginRequest) : Prop :=
  NLisp.ExpansionCertificate.checkStep request.rules request.origin request.fuel
    request.fresh request.final request.rule request.input request.output = true

/-- The origin-erased observation keeps the selected rule, input and output
structure, all token identities and counters, and the rule environment. -/
noncomputable def observeCheckedOriginWithoutOutputOrigins (request : CheckedOriginRequest) :=
  (request.rules, request.origin, request.fuel, request.fresh, request.final,
    request.rule, request.input, eraseTreeOrigins request.output)

private def originMacroHead : NLisp.CMacroCopy.Atom := ⟨"origin-copy", none, 61⟩
private def originLiteral : NLisp.CMacroCopy.Atom := ⟨"external", none, 62⟩
private def originMacroRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom originMacroHead], .atom originMacroHead,
    .atom originMacroHead, .atom originLiteral]
private def originMacroRules : List (Nat × NLisp.CMacroCopy.Tree) :=
  [(0, originMacroRule)]
private def originMacroInput : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"origin-copy", some 0, 61⟩]
private def originMacroGoodOutput : NLisp.CMacroCopy.Tree :=
  .atom ⟨"external", some 0, 62⟩
private def originMacroBadOutput : NLisp.CMacroCopy.Tree :=
  .atom ⟨"external", some 1, 62⟩

def checkedOriginGood : CheckedOriginRequest :=
  ⟨originMacroRules, 0, 3, 7, 7, originMacroRule, originMacroInput,
    originMacroGoodOutput⟩

def checkedOriginBad : CheckedOriginRequest :=
  ⟨originMacroRules, 0, 3, 7, 7, originMacroRule, originMacroInput,
    originMacroBadOutput⟩

theorem checkedOriginGood_valid : CheckedOriginRequest.Valid checkedOriginGood := by
  change NLisp.ExpansionCertificate.checkStep originMacroRules 0 3 7 7
    originMacroRule originMacroInput originMacroGoodOutput = true
  decide

theorem checkedOriginBad_invalid : ¬ CheckedOriginRequest.Valid checkedOriginBad := by
  change ¬ (NLisp.ExpansionCertificate.checkStep originMacroRules 0 3 7 7
    originMacroRule originMacroInput originMacroBadOutput = true)
  decide

theorem checkedOrigin_observations_equal :
    observeCheckedOriginWithoutOutputOrigins checkedOriginGood =
      observeCheckedOriginWithoutOutputOrigins checkedOriginBad := rfl

/-- Even with rule/input/token/counter data retained, erasing the copied
identifier's origin makes the valid and invalid production `checkStep`
requests indistinguishable. -/
theorem checkStep_copied_origin_necessary :
    ¬ ∃ checker :
        (List (Nat × NLisp.CMacroCopy.Tree) × Nat × Nat × Nat × Nat ×
          NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree) → Bool,
      ∀ request : CheckedOriginRequest,
        (checker (observeCheckedOriginWithoutOutputOrigins request) = true ↔
          CheckedOriginRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeCheckedOriginWithoutOutputOrigins CheckedOriginRequest.Valid
    checkedOriginGood checkedOriginBad
  · exact checkedOrigin_observations_equal
  · exact checkedOriginGood_valid
  · exact checkedOriginBad_invalid

/-- A nested-list output demonstrates that the same origin-erased observation
works beyond atomic outputs and can hide an origin change at an interior leaf. -/
private def nestedOriginLiteral : NLisp.CMacroCopy.Atom := ⟨"nested", none, 63⟩
private def nestedOriginRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom originMacroHead], .atom originMacroHead,
    .atom originMacroHead,
    .list [.atom originLiteral, .list [.atom nestedOriginLiteral]]]
private def nestedOriginRules : List (Nat × NLisp.CMacroCopy.Tree) :=
  [(0, nestedOriginRule)]
private def nestedOriginGoodOutput : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"external", some 0, 62⟩,
    .list [.atom ⟨"nested", some 0, 63⟩]]
private def nestedOriginBadOutput : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"external", some 0, 62⟩,
    .list [.atom ⟨"nested", some 1, 63⟩]]

def checkedNestedOriginGood : CheckedOriginRequest :=
  ⟨nestedOriginRules, 0, 10, 7, 7, nestedOriginRule, originMacroInput,
    nestedOriginGoodOutput⟩

def checkedNestedOriginBad : CheckedOriginRequest :=
  ⟨nestedOriginRules, 0, 10, 7, 7, nestedOriginRule, originMacroInput,
    nestedOriginBadOutput⟩

theorem checkedNestedOriginGood_valid :
    CheckedOriginRequest.Valid checkedNestedOriginGood := by
  change NLisp.ExpansionCertificate.checkStep nestedOriginRules 0 10 7 7
    nestedOriginRule originMacroInput nestedOriginGoodOutput = true
  decide

theorem checkedNestedOriginBad_invalid :
    ¬ CheckedOriginRequest.Valid checkedNestedOriginBad := by
  change ¬ (NLisp.ExpansionCertificate.checkStep nestedOriginRules 0 10 7 7
    nestedOriginRule originMacroInput nestedOriginBadOutput = true)
  decide

theorem checkedNestedOrigin_observations_equal :
    observeCheckedOriginWithoutOutputOrigins checkedNestedOriginGood =
      observeCheckedOriginWithoutOutputOrigins checkedNestedOriginBad := by
  rfl

theorem checkStep_nested_copied_origin_necessary :
    ¬ ∃ checker :
        (List (Nat × NLisp.CMacroCopy.Tree) × Nat × Nat × Nat × Nat ×
          NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree) → Bool,
      ∀ request : CheckedOriginRequest,
        (checker (observeCheckedOriginWithoutOutputOrigins request) = true ↔
          CheckedOriginRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeCheckedOriginWithoutOutputOrigins CheckedOriginRequest.Valid
    checkedNestedOriginGood checkedNestedOriginBad
  · exact checkedNestedOrigin_observations_equal
  · exact checkedNestedOriginGood_valid
  · exact checkedNestedOriginBad_invalid

/-- A production `checkStep` request for the generated `let` binder. The copy
consumes one fresh counter and therefore must report final counter 31. -/
structure CheckedFinalCounterRequest where
  rules : List (Nat × NLisp.CMacroCopy.Tree)
  (origin fuel fresh final : Nat)
  (rule input output : NLisp.CMacroCopy.Tree)

def CheckedFinalCounterRequest.Valid (request : CheckedFinalCounterRequest) : Prop :=
  NLisp.ExpansionCertificate.checkStep request.rules request.origin request.fuel
    request.fresh request.final request.rule request.input request.output = true

/-- Preserve all rule, input, output, token, origin and starting-counter
information, but omit the claimed final fresh counter. -/
def observeCheckedFinalCounterWithoutFinal (request : CheckedFinalCounterRequest) :=
  (request.rules, request.origin, request.fuel, request.fresh,
    request.rule, request.input, request.output)

def checkedFinalCounterGood : CheckedFinalCounterRequest :=
  ⟨identityMacroRules, 0, 20, 30, 31, identityMacroRule, identityMacroCall,
    identityCorrectOutput⟩

def checkedFinalCounterBad : CheckedFinalCounterRequest :=
  ⟨identityMacroRules, 0, 20, 30, 32, identityMacroRule, identityMacroCall,
    identityCorrectOutput⟩

theorem checkedFinalCounterGood_valid :
    CheckedFinalCounterRequest.Valid checkedFinalCounterGood := by
  change NLisp.ExpansionCertificate.checkStep identityMacroRules 0 20 30 31
    identityMacroRule identityMacroCall identityCorrectOutput = true
  decide

theorem checkedFinalCounterBad_invalid :
    ¬ CheckedFinalCounterRequest.Valid checkedFinalCounterBad := by
  change ¬ (NLisp.ExpansionCertificate.checkStep identityMacroRules 0 20 30 32
    identityMacroRule identityMacroCall identityCorrectOutput = true)
  decide

theorem checkedFinalCounter_observations_equal :
    observeCheckedFinalCounterWithoutFinal checkedFinalCounterGood =
      observeCheckedFinalCounterWithoutFinal checkedFinalCounterBad := rfl

/-- The production checker requires the fresh-counter consumption result:
the same generated binder/output with a wrong reported final counter is
rejected, and erasing that counter makes the request indistinguishable. -/
theorem checkStep_final_fresh_counter_necessary :
    ¬ ∃ checker :
        (List (Nat × NLisp.CMacroCopy.Tree) × Nat × Nat × Nat ×
          NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree) → Bool,
      ∀ request : CheckedFinalCounterRequest,
        (checker (observeCheckedFinalCounterWithoutFinal request) = true ↔
          CheckedFinalCounterRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeCheckedFinalCounterWithoutFinal CheckedFinalCounterRequest.Valid
    checkedFinalCounterGood checkedFinalCounterBad
  · exact checkedFinalCounter_observations_equal
  · exact checkedFinalCounterGood_valid
  · exact checkedFinalCounterBad_invalid

/-- A composition request retains two independently checked child
certificates. Validity additionally requires the first target and second
source to be the same concrete tree. -/
structure CompositionBoundaryRequest where
  first : NLisp.ExpansionCertificate.Certificate
  second : NLisp.ExpansionCertificate.Certificate

def CompositionBoundaryRequest.Valid (request : CompositionBoundaryRequest) : Prop :=
  NLisp.ExpansionCertificate.check []
    (.trans request.first request.second) = true

private noncomputable def eraseBoundaryTokens : NLisp.CMacroCopy.Tree →
    NLisp.CMacroCopy.Tree :=
  NLisp.CMacroCopy.Tree.rec
    (motive_1 := fun _ => NLisp.CMacroCopy.Tree)
    (motive_2 := fun _ => List NLisp.CMacroCopy.Tree)
    (fun atom => NLisp.CMacroCopy.Tree.atom { atom with token := 0 })
    (fun _ children => NLisp.CMacroCopy.Tree.list children)
    []
    (fun _ _ head tail => head :: tail)

/-- The observation keeps both boundary trees up to printed spelling and
origin, and retains each child's local checker result. It omits numeric
binding identity, which is required to decide exact endpoint equality. -/
noncomputable def observeCompositionWithoutBoundaryIdentity
    (request : CompositionBoundaryRequest) :=
  (eraseBoundaryTokens (NLisp.ExpansionCertificate.target request.first),
    eraseBoundaryTokens (NLisp.ExpansionCertificate.source request.second),
    NLisp.ExpansionCertificate.check [] request.first,
    NLisp.ExpansionCertificate.check [] request.second)

private def compositionBoundaryFirst : NLisp.ExpansionCertificate.Certificate :=
  .refl (.atom ⟨"x", none, 71⟩)

private def compositionBoundarySecondGood : NLisp.ExpansionCertificate.Certificate :=
  .refl (.atom ⟨"x", none, 71⟩)

private def compositionBoundarySecondBad : NLisp.ExpansionCertificate.Certificate :=
  .refl (.atom ⟨"x", none, 72⟩)

def compositionBoundaryGood : CompositionBoundaryRequest :=
  ⟨compositionBoundaryFirst, compositionBoundarySecondGood⟩

def compositionBoundaryBad : CompositionBoundaryRequest :=
  ⟨compositionBoundaryFirst, compositionBoundarySecondBad⟩

theorem compositionBoundaryGood_valid :
    CompositionBoundaryRequest.Valid compositionBoundaryGood := by
  simp [CompositionBoundaryRequest.Valid, NLisp.ExpansionCertificate.check,
    NLisp.ExpansionCertificate.source, NLisp.ExpansionCertificate.target,
    compositionBoundaryGood, compositionBoundaryFirst,
    compositionBoundarySecondGood]

theorem compositionBoundaryBad_invalid :
    ¬ CompositionBoundaryRequest.Valid compositionBoundaryBad := by
  simp [CompositionBoundaryRequest.Valid, NLisp.ExpansionCertificate.check,
    NLisp.ExpansionCertificate.source, NLisp.ExpansionCertificate.target,
    compositionBoundaryBad, compositionBoundaryFirst,
    compositionBoundarySecondBad]

theorem compositionBoundary_observations_equal :
    observeCompositionWithoutBoundaryIdentity compositionBoundaryGood =
      observeCompositionWithoutBoundaryIdentity compositionBoundaryBad := by
  simp [observeCompositionWithoutBoundaryIdentity, compositionBoundaryGood,
    compositionBoundaryBad, compositionBoundaryFirst,
    compositionBoundarySecondGood, compositionBoundarySecondBad,
    NLisp.ExpansionCertificate.source, NLisp.ExpansionCertificate.target,
    NLisp.ExpansionCertificate.check,
    eraseBoundaryTokens]

/-- Even when both child proofs pass independently and their boundary trees
have the same spelling/origin, composition fails if their binding identities
differ. An observation that omits that boundary identity cannot be both sound
and complete for certificate composition. -/
theorem trans_boundary_binding_identity_necessary :
    ¬ ∃ checker : (NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × Bool × Bool) → Bool,
      ∀ request : CompositionBoundaryRequest,
        (checker (observeCompositionWithoutBoundaryIdentity request) = true ↔
          CompositionBoundaryRequest.Valid request) := by
  apply indistinguishable_implies_no_checker
    observeCompositionWithoutBoundaryIdentity CompositionBoundaryRequest.Valid
    compositionBoundaryGood compositionBoundaryBad
  · exact compositionBoundary_observations_equal
  · exact compositionBoundaryGood_valid
  · exact compositionBoundaryBad_invalid

/-- The composition-boundary witness is an explicit counterexample to the
observation-consistency criterion: dropping boundary token identities merges
a valid trans composition with an invalid one. -/
theorem trans_boundary_not_observation_consistent :
    ¬ ObservationConsistent observeCompositionWithoutBoundaryIdentity
      CompositionBoundaryRequest.Valid :=
  indistinguishable_valid_invalid_implies_not_consistent
    observeCompositionWithoutBoundaryIdentity CompositionBoundaryRequest.Valid
    compositionBoundaryGood compositionBoundaryBad
    compositionBoundary_observations_equal compositionBoundaryGood_valid
    compositionBoundaryBad_invalid

/-- Restate the concrete composition witness as failure of the generic
existence criterion. This makes clear that the omitted boundary identity is
necessary for any sound-and-complete checker over this fixed observation. -/
theorem trans_boundary_checker_criterion_false :
    ¬ (∃ checker : (NLisp.CMacroCopy.Tree × NLisp.CMacroCopy.Tree × Bool × Bool) → Bool,
      ∀ request : CompositionBoundaryRequest,
        (checker (observeCompositionWithoutBoundaryIdentity request) = true ↔
          CompositionBoundaryRequest.Valid request)) := by
  intro existsChecker
  have consistent :=
    (observation_checker_exists_iff_consistent
      observeCompositionWithoutBoundaryIdentity CompositionBoundaryRequest.Valid).mp
      existsChecker
  exact trans_boundary_not_observation_consistent consistent

end NLisp.ProofSharing
