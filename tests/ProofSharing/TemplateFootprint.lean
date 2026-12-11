import NLisp.ProofSharing.TemplateFootprint

open NLisp.ProofSharing

def footprintExample : DerivationTemplate :=
  .refl (.list [
    .atom ⟨"x", none, .external 3⟩,
    .list [.atom ⟨"y", some 2, .generated 0⟩,
          .atom ⟨"z", none, .rigid 8⟩]])

def generatedFootprintInterface : BindingInterface where
  ruleDependencies := []
  holeContracts := []
  externalBindings := []
  rigidBindings := []
  generated := ⟨1, [⟨0, "x", .integer, []⟩]⟩
  inputTypes := []
  outputType := .integer

def generatedFootprintInstantiation : BindingInstantiation where
  freshBase := 0
  externalIdentity := fun slot => 3 * slot + 1
  rigidIdentities := []
  external_injective := by
    intro left right equal
    have productEqual : 3 * left = 3 * right := Nat.add_right_cancel equal
    exact Nat.mul_left_cancel (by decide : 0 < 3) productEqual
  external_source_class := by
    intro slot
    simp [Nat.add_mod, Nat.mul_mod]
  rigid_source_class := by intro identity member; simp at member
  external_rigid_disjoint := by intro slot identity member; simp at member

def generatedFootprintUse : TypedScopedBindingUse where
  use := ⟨.generated 0, "x", .integer, none, []⟩
  scope := [⟨instantiateGeneratedToken 0 0, .integer⟩]
  value := .zero

def generatedReferenceTemplate : DerivationTemplate :=
  .refl (.atom ⟨"x", none, .generated 0⟩)

example : BindingOccursTree
    (.list [.atom ⟨"x", none, .external 3⟩,
      .list [.atom ⟨"y", some 2, .generated 0⟩]]) (.generated 0) := by
  apply BindingOccursTree.of_abstractTreeAtPath_atom
    (.list [.atom ⟨"x", none, .external 3⟩,
      .list [.atom ⟨"y", some 2, .generated 0⟩]]) [1, 0]
    ⟨"y", some 2, .generated 0⟩
  rfl

example (extractFuel origin ruleFuel fresh final : Nat) (rule input output : AbstractTree)
    (bindings : List AbstractBinding)
    (accepted : bindingsInTemplateFuel extractFuel
      (.macroStep origin ruleFuel fresh final rule input output) = some bindings)
    (atom : AbstractAtom)
    (selected : abstractTreeAtPath input [1, 0] = some (.atom atom)) :
    atom.binding ∈ bindings := by
  apply (bindingsInTemplateFuel_mem_iff_occurs extractFuel
    (.macroStep origin ruleFuel fresh final rule input output) bindings accepted
    atom.binding).2
  exact BindingOccursTemplate.macroInput_of_abstractTreeAtPath origin ruleFuel
    fresh final rule input output [1, 0] atom selected

def generatedReferenceFootprint : CheckedTypedTemplateFootprint
    generatedFootprintInterface generatedFootprintInstantiation
      generatedReferenceTemplate where
  fuel := 2
  bindings := [.generated 0]
  extracted := rfl
  uses := [generatedFootprintUse]
  coverageAccepted := by
    apply (checkTemplateBindingCoverage_eq_true_iff
      [.generated 0] [generatedFootprintUse]).2
    intro binding member
    simp at member
    subst binding
    exact ⟨generatedFootprintUse, by simp, rfl⟩
  accepted := by decide

example : ∃ occurrence, occurrence ∈ generatedReferenceFootprint.uses ∧
    occurrence.use.binding = .generated 0 ∧
    generatedFootprintInterface.AdmitsTypedBindingUse occurrence.use ∧
    (∃ role, generatedFootprintInstantiation.Valid role ∧
      generatedFootprintInstantiation.realize role =
        NLisp.ScopedSyntax.bindingId occurrence.scope occurrence.value ∧
      role = occurrence.use.binding) ∧
    (resolveScopedVariable occurrence.scope occurrence.value).type = occurrence.use.type :=
  BindingOccursTemplate.covered_by_checked_typed_occurrence
    generatedFootprintInterface generatedFootprintInstantiation
    generatedReferenceTemplate generatedReferenceFootprint (.generated 0)
    (.refl (.atom ⟨"x", none, .generated 0⟩))

/-- Negative coverage regression: the footprint intentionally includes a role
used only by a macro input, while output-only typed-use collection can be
empty (for example, when the output is a literal). This prevents treating
output occurrences as a complete extractor for all derivation dependencies. -/
def inputOnlyDependencyTemplate : DerivationTemplate :=
  .macroStep 0 1 0 0
    (.atom ⟨"rule-constant", none, .rigid 9⟩)
    (.atom ⟨"input", none, .external 0⟩)
    (.atom ⟨"true", none, .builtin 0⟩)

example : BindingOccursTemplate inputOnlyDependencyTemplate (.external 0) :=
  BindingOccursTemplate.macroInput
    (BindingOccursTree.atom ⟨"input", none, .external 0⟩)

example : bindingsInTemplateFuel 2 inputOnlyDependencyTemplate =
    some [.rigid 9, .external 0, .builtin 0] := rfl

example : checkTemplateBindingCoverage [.external 0] [] = false := by
  decide

example : checkTemplateBindingCoverage
    [.rigid 9, .external 0, .builtin 0] [] = false := by
  decide

/-- info: some [3] -/
#guard_msgs in #eval externalSlotsInTemplate 40 footprintExample
/-- info: some [0] -/
#guard_msgs in #eval generatedOffsetsInTemplate 40 footprintExample
/-- info: some [8] -/
#guard_msgs in #eval rigidIdentitiesInTemplate 40 footprintExample
/-- info: some [] -/
#guard_msgs in #eval builtinIdentitiesInTemplate 40 footprintExample
/-- info: none -/
#guard_msgs in #eval externalSlotsInTemplate 1 footprintExample

example (fuel : Nat) (tree : AbstractTree) (bindings : List AbstractBinding)
    (accepted : bindingsInAbstractTreeFuel fuel tree = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursTree tree binding :=
  bindingsInAbstractTreeFuel_complete fuel tree bindings accepted binding member

example (fuel : Nat) (trees : List AbstractTree) (bindings : List AbstractBinding)
    (accepted : bindingsInAbstractTreesFuel fuel trees = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursTrees trees binding :=
  bindingsInAbstractTreesFuel_complete fuel trees bindings accepted binding member

example (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (accepted : bindingsInTemplateFuel fuel template = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursTemplate template binding :=
  bindingsInTemplateFuel_complete fuel template bindings accepted binding member

example (fuel : Nat) (rules : List (Nat × AbstractTree))
    (bindings : List AbstractBinding)
    (accepted : bindingsInRuleEnvironmentFuel fuel rules = some bindings)
    (binding : AbstractBinding) (member : binding ∈ bindings) :
    BindingOccursRuleEnvironment rules binding :=
  bindingsInRuleEnvironmentFuel_complete fuel rules bindings accepted binding member

example (first second : BindingCode) (fuel : Nat)
    (rules : List (Nat × AbstractTree)) (bindings : List AbstractBinding)
    (extracted : bindingsInRuleEnvironmentFuel fuel rules = some bindings) :
    instantiateRuleEnvironment first rules = instantiateRuleEnvironment second rules ↔
      ∀ binding, binding ∈ bindings →
        first.realize binding = second.realize binding :=
  instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement
    first second fuel rules bindings extracted

example (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (fuel : Nat) (template : DerivationTemplate)
    (bindings : List AbstractBinding)
    (rulesAgree : instantiateRuleEnvironment first rules =
      instantiateRuleEnvironment second rules)
    (extracted : bindingsInTemplateFuel fuel template = some bindings)
    (same : ∀ binding, binding ∈ bindings →
      first.realize binding = second.realize binding)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) :=
  checkTemplate_transport_of_extractedFootprint rules first second fuel
    template bindings rulesAgree extracted same accepted

example (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (ruleFuel templateFuel : Nat) (template : DerivationTemplate)
    (ruleBindings templateBindings : List AbstractBinding)
    (rulesExtracted :
      bindingsInRuleEnvironmentFuel ruleFuel rules = some ruleBindings)
    (templateExtracted :
      bindingsInTemplateFuel templateFuel template = some templateBindings)
    (sameRules : ∀ binding, binding ∈ ruleBindings →
      first.realize binding = second.realize binding)
    (sameTemplate : ∀ binding, binding ∈ templateBindings →
      first.realize binding = second.realize binding)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) :=
  checkTemplate_transport_of_extractedRuleAndTemplateFootprints rules first second
    ruleFuel templateFuel template ruleBindings templateBindings
    rulesExtracted templateExtracted sameRules sameTemplate accepted

example (first second : BindingCode) (template : DerivationTemplate)
    (binding : AbstractBinding) (occurs : BindingOccursTemplate template binding)
    (agreement : DerivationRealizationAgreement first second template) :
    first.realize binding = second.realize binding :=
  BindingOccursTemplate.realization_eq_of_derivationAgreement
    first second template binding occurs agreement

/-- A relevant abstract identity cannot be omitted from an exact reusable
template interface when its two concrete realizations differ. -/
example (first second : BindingCode) (template : DerivationTemplate)
    (binding : AbstractBinding) (occurs : BindingOccursTemplate template binding)
    (different : first.realize binding ≠ second.realize binding) :
    ¬ DerivationRealizationAgreement first second template := by
  intro agreement
  exact different
    (BindingOccursTemplate.realization_eq_of_derivationAgreement
      first second template binding occurs agreement)

example (first second : BindingCode) (template : DerivationTemplate) :
    DerivationRealizationAgreement first second template ↔
      ∀ binding, BindingOccursTemplate template binding →
        first.realize binding = second.realize binding :=
  derivationRealizationAgreement_iff_footprintAgreement first second template

#print axioms bindingsInAbstractTreeFuel
#print axioms bindingsInAbstractTreesFuel
#print axioms bindingsInTemplateFuel
#print axioms externalSlotsInTemplate
#print axioms bindingsInAbstractTreeFuel_sound
#print axioms bindingsInAbstractTreeFuel_complete
#print axioms bindingsInAbstractTreesFuel_complete
#print axioms BindingOccursTree.of_abstractTreeAtPath_atom
#print axioms BindingOccursTemplate.macroInput_of_abstractTreeAtPath
#print axioms BindingOccursTemplate.macroOutput_of_abstractTreeAtPath
#print axioms bindingsInTemplateFuel_sound
#print axioms bindingsInTemplateFuel_complete
#print axioms bindingsInTemplateFuel_mem_iff_occurs
#print axioms external_slot_occurrence_extracted
#print axioms BindingOccursTemplate.covered_by_checked_typed_occurrence
#print axioms checkedTypedTemplateFootprintOfResolvedCTypedStep
#print axioms checkTemplateBindingCoverage_eq_true_iff
#print axioms ResolvedCTypedTemplateFootprint.accepts_interface_boundary
#print axioms derivationRealizationAgreement_of_extractedFootprint
#print axioms checkTemplate_transport_of_extractedFootprint
#print axioms bindingsInRuleEnvironmentFuel_sound
#print axioms bindingsInRuleEnvironmentFuel_complete
#print axioms bindingsInRuleEnvironmentFuel_mem_iff_occurs
#print axioms instantiateRuleEnvironment_eq_of_extractedFootprint
#print axioms BindingOccursRuleEnvironment.realization_eq_of_instantiateRuleEnvironment_eq
#print axioms instantiateRuleEnvironment_eq_iff_extractedFootprintAgreement
#print axioms BindingOccursTree.realization_eq_of_instantiateTree_eq
#print axioms BindingOccursTrees.realization_eq_of_instantiateAbstractTreeList_eq
#print axioms BindingOccursTemplate.realization_eq_of_derivationAgreement
#print axioms derivationRealizationAgreement_iff_footprintAgreement
#print axioms derivationRealizationAgreement_iff_extractedFootprintAgreement
#print axioms checkTemplate_transport_of_extractedRuleAndTemplateFootprints

example (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (ruleFuel templateFuel : Nat) (template : DerivationTemplate)
    (ruleBindings templateBindings : List AbstractBinding)
    (rulesExtracted :
      bindingsInRuleEnvironmentFuel ruleFuel rules = some ruleBindings)
    (templateExtracted :
      bindingsInTemplateFuel templateFuel template = some templateBindings)
    (same : ∀ binding, binding ∈ ruleBindings ++ templateBindings →
      first.realize binding = second.realize binding)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) :=
  checkTemplate_transport_of_combinedExtractedFootprint rules first second
    ruleFuel templateFuel template ruleBindings templateBindings rulesExtracted
    templateExtracted same accepted

#print axioms checkTemplate_transport_of_combinedExtractedFootprint

example (first second : BindingCode) (rules : List (Nat × AbstractTree))
    (ruleFuel templateFuel : Nat) (template : DerivationTemplate)
    (ruleBindings templateBindings : List AbstractBinding)
    (rulesExtracted :
      bindingsInRuleEnvironmentFuel ruleFuel rules = some ruleBindings)
    (templateExtracted :
      bindingsInTemplateFuel templateFuel template = some templateBindings) :
    (instantiateRuleEnvironment first rules = instantiateRuleEnvironment second rules ∧
      DerivationRealizationAgreement first second template) ↔
      ∀ binding, binding ∈ ruleBindings ++ templateBindings →
        first.realize binding = second.realize binding :=
  realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement
    first second rules ruleFuel templateFuel template ruleBindings templateBindings
    rulesExtracted templateExtracted

#print axioms realizedRuleAndTemplate_eq_iff_combinedExtractedFootprintAgreement
