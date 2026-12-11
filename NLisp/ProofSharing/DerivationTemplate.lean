import NLisp.ProofSharing.AbstractSyntax
import NLisp.ExpansionCertificate

/-! # Abstracted finite expansion-certificate templates

This first template mirrors every constructor of the existing tree
certificate. All syntax payloads and all rule bodies are abstracted by the
same `BindingCode`, so a template and its rule environment move together.
This establishes representation correspondence for an exact round trip, not
yet arbitrary compatible environment transport or once-only template
verification.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ExpansionCertificate

inductive DerivationTemplate where
  | refl (tree : AbstractTree)
  | congList (pre suffix : List AbstractTree) (child : DerivationTemplate)
  | macroStep (origin fuel fresh final : Nat)
      (rule input output : AbstractTree)
  | trans (first second : DerivationTemplate)
  deriving Repr

noncomputable def abstractTreeList (code : BindingCode) (trees : List Tree) : List AbstractTree :=
  trees.map (abstractTree code)

noncomputable def instantiateAbstractTreeList (code : BindingCode)
    (trees : List AbstractTree) : List Tree :=
  AbstractTree.rec_1
    (motive_1 := fun _ => Tree)
    (motive_2 := fun _ => List Tree)
    (fun atom => Tree.atom (instantiateAtom code atom))
    (fun _ children => Tree.list children)
    []
    (fun _ _ head tail => head :: tail)
    trees

theorem instantiateAbstractTreeList_eq_map (code : BindingCode)
    (trees : List AbstractTree) :
    instantiateAbstractTreeList code trees = trees.map (instantiateTree code) := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      change instantiateTree code head :: instantiateAbstractTreeList code tail =
        instantiateTree code head :: List.map (instantiateTree code) tail
      rw [ih]

theorem instantiateTree_list (code : BindingCode) (trees : List AbstractTree) :
    instantiateTree code (.list trees) = .list (instantiateAbstractTreeList code trees) := by
  rfl

theorem instantiateAbstractTreeList_abstractTreeList
    (code : BindingCode) (trees : List Tree) :
    instantiateAbstractTreeList code (abstractTreeList code trees) = trees := by
  induction trees with
  | nil => rfl
  | cons head tail ih =>
      simp [abstractTreeList, instantiateAbstractTreeList_eq_map,
        Function.comp_def, instantiateTree_abstractTree, ih]

noncomputable def abstractRuleEnvironment (code : BindingCode)
    (rules : List (Nat × Tree)) : List (Nat × AbstractTree) :=
  rules.map (fun (origin, rule) => (origin, abstractTree code rule))

noncomputable def instantiateRuleEnvironment (code : BindingCode)
    (rules : List (Nat × AbstractTree)) : List (Nat × Tree) :=
  rules.map (fun (origin, rule) => (origin, instantiateTree code rule))

theorem instantiateRuleEnvironment_abstractRuleEnvironment
    (code : BindingCode) (rules : List (Nat × Tree)) :
    instantiateRuleEnvironment code (abstractRuleEnvironment code rules) = rules := by
  induction rules with
  | nil => rfl
  | cons head tail ih =>
      cases head with
      | mk origin rule =>
          simp [abstractRuleEnvironment, instantiateRuleEnvironment,
            Function.comp_def, instantiateTree_abstractTree, ih]

noncomputable def abstractDerivation (code : BindingCode) : Certificate → DerivationTemplate
  | .refl tree => .refl (abstractTree code tree)
  | .congList pre suffix child =>
      .congList (abstractTreeList code pre) (abstractTreeList code suffix)
        (abstractDerivation code child)
  | .macroStep origin fuel fresh final rule input output =>
      .macroStep origin fuel fresh final
        (abstractTree code rule) (abstractTree code input) (abstractTree code output)
  | .trans first second =>
      .trans (abstractDerivation code first) (abstractDerivation code second)

noncomputable def instantiateDerivation (code : BindingCode) : DerivationTemplate → Certificate
  | .refl tree => .refl (instantiateTree code tree)
  | .congList pre suffix child =>
      .congList (instantiateAbstractTreeList code pre)
        (instantiateAbstractTreeList code suffix) (instantiateDerivation code child)
  | .macroStep origin fuel fresh final rule input output =>
      .macroStep origin fuel fresh final (instantiateTree code rule)
        (instantiateTree code input) (instantiateTree code output)
  | .trans first second =>
      .trans (instantiateDerivation code first) (instantiateDerivation code second)

/-- The two binding codes realize the same concrete payloads wherever a
derivation template observes them. This is the explicit compatibility
condition for reusing one abstract derivation; it permits codes to differ on
bindings absent from the template. -/
inductive DerivationRealizationAgreement (first second : BindingCode) :
    DerivationTemplate → Prop where
  | refl (tree : AbstractTree)
      (treeAgree : instantiateTree first tree = instantiateTree second tree) :
      DerivationRealizationAgreement first second (.refl tree)
  | congList (pre suffix : List AbstractTree) (child : DerivationTemplate)
      (preAgree : instantiateAbstractTreeList first pre =
        instantiateAbstractTreeList second pre)
      (suffixAgree : instantiateAbstractTreeList first suffix =
        instantiateAbstractTreeList second suffix)
      (childAgree : DerivationRealizationAgreement first second child) :
      DerivationRealizationAgreement first second (.congList pre suffix child)
  | macroStep (origin fuel fresh final : Nat) (rule input output : AbstractTree)
      (ruleAgree : instantiateTree first rule = instantiateTree second rule)
      (inputAgree : instantiateTree first input = instantiateTree second input)
      (outputAgree : instantiateTree first output = instantiateTree second output) :
      DerivationRealizationAgreement first second
        (.macroStep origin fuel fresh final rule input output)
  | trans (left right : DerivationTemplate)
      (leftAgree : DerivationRealizationAgreement first second left)
      (rightAgree : DerivationRealizationAgreement first second right) :
      DerivationRealizationAgreement first second (.trans left right)

theorem instantiateDerivation_agrees
    (first second : BindingCode) (template : DerivationTemplate)
    (agreement : DerivationRealizationAgreement first second template) :
    instantiateDerivation first template = instantiateDerivation second template := by
  induction agreement with
  | refl tree treeAgree => simp [instantiateDerivation, treeAgree]
  | congList pre suffix child preAgree suffixAgree childAgree ih =>
      simp [instantiateDerivation, preAgree, suffixAgree, ih]
  | macroStep origin fuel fresh final rule input output ruleAgree inputAgree outputAgree =>
      simp [instantiateDerivation, ruleAgree, inputAgree, outputAgree]
  | trans left right leftAgree rightAgree ihLeft ihRight =>
      simp [instantiateDerivation, ihLeft, ihRight]

def abstractTemplateSource : DerivationTemplate → AbstractTree
  | .refl tree => tree
  | .congList pre suffix child =>
      .list (pre ++ abstractTemplateSource child :: suffix)
  | .macroStep _ _ _ _ _ input _ => input
  | .trans first _ => abstractTemplateSource first

def abstractTemplateTarget : DerivationTemplate → AbstractTree
  | .refl tree => tree
  | .congList pre suffix child =>
      .list (pre ++ abstractTemplateTarget child :: suffix)
  | .macroStep _ _ _ _ _ _ output => output
  | .trans _ second => abstractTemplateTarget second

theorem instantiateDerivation_abstractDerivation (code : BindingCode)
    (certificate : Certificate) :
    instantiateDerivation code (abstractDerivation code certificate) = certificate := by
  induction certificate with
  | refl tree => simp [abstractDerivation, instantiateDerivation,
      instantiateTree_abstractTree]
  | congList pre suffix child ih =>
      simp [abstractDerivation, instantiateDerivation,
        instantiateAbstractTreeList_abstractTreeList, ih]
  | macroStep origin fuel fresh final rule input output =>
      simp [abstractDerivation, instantiateDerivation, instantiateTree_abstractTree]
  | trans first second ihFirst ihSecond =>
      simp [abstractDerivation, instantiateDerivation, ihFirst, ihSecond]

noncomputable def templateSource (code : BindingCode) : DerivationTemplate → Tree
  | .refl tree => instantiateTree code tree
  | .congList pre suffix child =>
      .list (instantiateAbstractTreeList code pre ++ templateSource code child ::
        instantiateAbstractTreeList code suffix)
  | .macroStep _ _ _ _ _ input _ => instantiateTree code input
  | .trans first _ => templateSource code first

noncomputable def templateTarget (code : BindingCode) : DerivationTemplate → Tree
  | .refl tree => instantiateTree code tree
  | .congList pre suffix child =>
      .list (instantiateAbstractTreeList code pre ++ templateTarget code child ::
        instantiateAbstractTreeList code suffix)
  | .macroStep _ _ _ _ _ _ output => instantiateTree code output
  | .trans _ second => templateTarget code second

theorem templateSource_eq_certificateSource (code : BindingCode)
    (template : DerivationTemplate) :
    templateSource code template =
      ExpansionCertificate.source (instantiateDerivation code template) := by
  induction template with
  | refl tree => rfl
  | congList pre suffix child ih =>
      simp [templateSource, instantiateDerivation, ExpansionCertificate.source, ih]
  | macroStep origin fuel fresh final rule input output => rfl
  | trans first second ihFirst ihSecond => exact ihFirst

theorem templateTarget_eq_certificateTarget (code : BindingCode)
    (template : DerivationTemplate) :
    templateTarget code template =
      ExpansionCertificate.target (instantiateDerivation code template) := by
  induction template with
  | refl tree => rfl
  | congList pre suffix child ih =>
      simp [templateTarget, instantiateDerivation, ExpansionCertificate.target, ih]
  | macroStep origin fuel fresh final rule input output => rfl
  | trans first second ihFirst ihSecond => exact ihSecond

theorem templateSource_eq_realizedAbstractEndpoint (code : BindingCode)
    (template : DerivationTemplate) :
    templateSource code template = instantiateTree code (abstractTemplateSource template) := by
  induction template with
  | refl tree => rfl
  | congList pre suffix child ih =>
      simp [templateSource, abstractTemplateSource, ih, instantiateTree_list,
        instantiateAbstractTreeList_eq_map, List.map_append]
  | macroStep origin fuel fresh final rule input output => rfl
  | trans first second ihFirst ihSecond => exact ihFirst

theorem templateTarget_eq_realizedAbstractEndpoint (code : BindingCode)
    (template : DerivationTemplate) :
    templateTarget code template = instantiateTree code (abstractTemplateTarget template) := by
  induction template with
  | refl tree => rfl
  | congList pre suffix child ih =>
      simp [templateTarget, abstractTemplateTarget, ih, instantiateTree_list,
        instantiateAbstractTreeList_eq_map, List.map_append]
  | macroStep origin fuel fresh final rule input output => rfl
  | trans first second ihFirst ihSecond => exact ihSecond

/-- Macro-free structural derivations are reusable under any `BindingCode`
provided every composition point agrees in abstract syntax. -/
inductive MacroFreeWellFormed : DerivationTemplate → Prop where
  | refl (tree : AbstractTree) : MacroFreeWellFormed (.refl tree)
  | congList (pre suffix : List AbstractTree) (child : DerivationTemplate)
      (childValid : MacroFreeWellFormed child) :
      MacroFreeWellFormed (.congList pre suffix child)
  | trans (first second : DerivationTemplate)
      (firstValid : MacroFreeWellFormed first)
      (secondValid : MacroFreeWellFormed second)
      (joined : abstractTemplateTarget first = abstractTemplateSource second) :
      MacroFreeWellFormed (.trans first second)

/-- This class contains only reflexive derivations: it has no macro-step
constructor, and endpoint agreement composes through contexts and `trans`. -/
theorem macroFreeWellFormed_endpoints_eq (template : DerivationTemplate)
    (valid : MacroFreeWellFormed template) :
    abstractTemplateSource template = abstractTemplateTarget template := by
  induction valid with
  | refl tree => rfl
  | congList pre suffix child childValid ih =>
      simp [abstractTemplateSource, abstractTemplateTarget, ih]
  | trans first second firstValid secondValid joined ihFirst ihSecond =>
      simp [abstractTemplateSource, abstractTemplateTarget, ihFirst, ihSecond, joined]

theorem macroFreeWellFormed_realized_endpoints_eq (code : BindingCode)
    (template : DerivationTemplate) (valid : MacroFreeWellFormed template) :
    templateSource code template = templateTarget code template := by
  rw [templateSource_eq_realizedAbstractEndpoint,
    templateTarget_eq_realizedAbstractEndpoint,
    macroFreeWellFormed_endpoints_eq template valid]

theorem freshIntervals_empty_of_macroFree (code : BindingCode)
    (template : DerivationTemplate) (valid : MacroFreeWellFormed template) :
    ExpansionCertificate.freshIntervals (instantiateDerivation code template) = [] := by
  induction valid with
  | refl tree => rfl
  | congList pre suffix child childValid ih => simpa [instantiateDerivation] using ih
  | trans first second firstValid secondValid joined ihFirst ihSecond =>
      simp [instantiateDerivation, ExpansionCertificate.freshIntervals, ihFirst, ihSecond]

/-- Direct template traversal. It computes only the rule-step inputs needed by
the existing local checker and checks transitivity endpoints from the
template; it does not construct an `ExpansionCertificate` value. -/
noncomputable def checkTemplateDirect (rules : List (Nat × AbstractTree))
    (code : BindingCode) : DerivationTemplate → Bool
  | .refl _ => true
  | .congList _ _ child => checkTemplateDirect rules code child
  | .macroStep origin fuel fresh final rule input output =>
      ExpansionCertificate.checkStep (instantiateRuleEnvironment code rules)
        origin fuel fresh final (instantiateTree code rule)
        (instantiateTree code input) (instantiateTree code output)
  | .trans first second =>
      checkTemplateDirect rules code first &&
        checkTemplateDirect rules code second &&
        decide (templateTarget code first = templateSource code second)

theorem checkTemplateDirect_eq_treeChecker (rules : List (Nat × AbstractTree))
    (code : BindingCode) (template : DerivationTemplate) :
    checkTemplateDirect rules code template =
      ExpansionCertificate.check (instantiateRuleEnvironment code rules)
        (instantiateDerivation code template) := by
  induction template with
  | refl tree => rfl
  | congList pre suffix child ih =>
      simp [checkTemplateDirect, ExpansionCertificate.check,
        instantiateDerivation, ih]
  | macroStep origin fuel fresh final rule input output => rfl
  | trans first second ihFirst ihSecond =>
      simp [checkTemplateDirect, ExpansionCertificate.check,
        instantiateDerivation, templateSource_eq_certificateSource,
        templateTarget_eq_certificateTarget,
        ihFirst, ihSecond]

noncomputable def checkTemplate (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (template : DerivationTemplate) : Bool :=
  checkTemplateDirect rules code template

/-- If the encoded rule environment and every tree observed by a template
realize identically, the direct checker result is reusable across the two
binding codes. By `checkTemplate_sound`, an accepted result therefore gives
the same concrete `Expands` endpoints in both realizations. -/
theorem checkTemplate_agrees
    (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (template : DerivationTemplate)
    (rulesAgree : instantiateRuleEnvironment first rules =
      instantiateRuleEnvironment second rules)
    (templateAgree : DerivationRealizationAgreement first second template) :
    checkTemplate rules first template = checkTemplate rules second template := by
  unfold checkTemplate
  rw [checkTemplateDirect_eq_treeChecker, checkTemplateDirect_eq_treeChecker,
    rulesAgree, instantiateDerivation_agrees first second template templateAgree]

/-- Macro-free templates are accepted by the direct template checker in every
binding realization. Their only nontrivial checker obligations are `trans`
endpoint equalities, which follow from the abstract join recorded in
`MacroFreeWellFormed`. This isolates the structural reuse case from macro
rule lookup, copying, types, and generated-binder freshness. -/
theorem checkTemplateDirect_macroFree (rules : List (Nat × AbstractTree))
    (code : BindingCode) (template : DerivationTemplate)
    (valid : MacroFreeWellFormed template) :
    checkTemplateDirect rules code template = true := by
  induction valid with
  | refl tree => rfl
  | congList pre suffix child childValid ih =>
      simp [checkTemplateDirect, ih]
  | trans first second firstValid secondValid joined ihFirst ihSecond =>
      simp [checkTemplateDirect,
        templateTarget_eq_realizedAbstractEndpoint,
        templateSource_eq_realizedAbstractEndpoint, joined,
        ihFirst, ihSecond]

theorem checkTemplate_sound (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (template : DerivationTemplate)
    (accepted : checkTemplate rules code template = true) :
    Expands (instantiateRuleEnvironment code rules)
      (templateSource code template)
      (templateTarget code template) := by
  have acceptedTree : ExpansionCertificate.check
      (instantiateRuleEnvironment code rules) (instantiateDerivation code template) = true := by
    rw [← checkTemplateDirect_eq_treeChecker]
    exact accepted
  have sound := ExpansionCertificate.check_sound (instantiateDerivation code template) acceptedTree
  simpa [templateSource_eq_certificateSource, templateTarget_eq_certificateTarget] using sound

/-- A checked abstract derivation transfers to a second binding code when
the shared encoded rules and every template payload have the same concrete
realization. The conclusion includes the semantic expansion witness, not only
the second checker's Boolean result. -/
theorem checkTemplate_transport
    (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (template : DerivationTemplate)
    (rulesAgree : instantiateRuleEnvironment first rules =
      instantiateRuleEnvironment second rules)
    (templateAgree : DerivationRealizationAgreement first second template)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) := by
  have transported : checkTemplate rules first template =
      checkTemplate rules second template :=
    checkTemplate_agrees rules first second template rulesAgree templateAgree
  have acceptedSecond : checkTemplate rules second template = true :=
    transported ▸ accepted
  exact ⟨acceptedSecond, checkTemplate_sound rules second template acceptedSecond⟩

/-- Stronger template checker that also accepts only certificates whose
recorded fresh-counter intervals are pairwise disjoint. This remains an
exact-instantiation checker; cross-environment transport is separate. -/
noncomputable def checkTemplateFresh (rules : List (Nat × AbstractTree))
    (code : BindingCode) (template : DerivationTemplate) : Bool :=
  ExpansionCertificate.checkFresh (instantiateRuleEnvironment code rules)
    (instantiateDerivation code template)

theorem checkTemplateFresh_sound (rules : List (Nat × AbstractTree))
    (code : BindingCode) (template : DerivationTemplate)
    (accepted : checkTemplateFresh rules code template = true) :
    Expands (instantiateRuleEnvironment code rules)
        (templateSource code template) (templateTarget code template) ∧
      NLisp.CExpansion.disjointIntervals
        (ExpansionCertificate.freshIntervals (instantiateDerivation code template)) = true := by
  have checked := ExpansionCertificate.checkFresh_sound_with_intervals
    (rules := instantiateRuleEnvironment code rules)
    (instantiateDerivation code template) accepted
  constructor
  · simpa [templateSource_eq_certificateSource, templateTarget_eq_certificateTarget]
      using checked.1
  · exact checked.2

/- Fresh checking is a strengthening of ordinary template checking: adding
the global interval-disjointness gate cannot turn an invalid local derivation
into an accepted one. -/
theorem checkTemplateFresh_implies_checkTemplate
    (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (template : DerivationTemplate)
    (accepted : checkTemplateFresh rules code template = true) :
    checkTemplate rules code template = true := by
  simp only [checkTemplateFresh, ExpansionCertificate.checkFresh,
    Bool.and_eq_true] at accepted
  rcases accepted with ⟨_intervals, localAccepted⟩
  unfold checkTemplate
  rw [checkTemplateDirect_eq_treeChecker rules code template]
  exact localAccepted

theorem checkTemplateFresh_macroFree (rules : List (Nat × AbstractTree))
    (code : BindingCode) (template : DerivationTemplate)
    (valid : MacroFreeWellFormed template) : checkTemplateFresh rules code template = true := by
  induction valid with
  | refl tree =>
      simp [checkTemplateFresh, instantiateDerivation, ExpansionCertificate.checkFresh,
        ExpansionCertificate.freshIntervals, NLisp.CExpansion.disjointIntervals,
        ExpansionCertificate.check]
  | congList pre suffix child childValid ih =>
      have childChecked : ExpansionCertificate.check
          (instantiateRuleEnvironment code rules) (instantiateDerivation code child) = true := by
        simpa [checkTemplateFresh, ExpansionCertificate.checkFresh,
          freshIntervals_empty_of_macroFree code child childValid,
          NLisp.CExpansion.disjointIntervals] using ih
      simp [checkTemplateFresh, instantiateDerivation, ExpansionCertificate.checkFresh,
        ExpansionCertificate.freshIntervals, NLisp.CExpansion.disjointIntervals,
        ExpansionCertificate.check, childChecked,
        freshIntervals_empty_of_macroFree code child childValid]
  | trans first second firstValid secondValid joined ihFirst ihSecond =>
      have sourceJoin : templateTarget code first = templateSource code second := by
        rw [templateTarget_eq_realizedAbstractEndpoint,
          templateSource_eq_realizedAbstractEndpoint]
        exact congrArg (instantiateTree code) joined
      have firstChecked : ExpansionCertificate.check
          (instantiateRuleEnvironment code rules) (instantiateDerivation code first) = true := by
        simpa [checkTemplateFresh, ExpansionCertificate.checkFresh,
          freshIntervals_empty_of_macroFree code first firstValid,
          NLisp.CExpansion.disjointIntervals] using ihFirst
      have secondChecked : ExpansionCertificate.check
          (instantiateRuleEnvironment code rules) (instantiateDerivation code second) = true := by
        simpa [checkTemplateFresh, ExpansionCertificate.checkFresh,
          freshIntervals_empty_of_macroFree code second secondValid,
          NLisp.CExpansion.disjointIntervals] using ihSecond
      have certificateJoin :
          ExpansionCertificate.target (instantiateDerivation code first) =
            ExpansionCertificate.source (instantiateDerivation code second) := by
        rw [← templateTarget_eq_certificateTarget, ← templateSource_eq_certificateSource]
        exact sourceJoin
      simp [checkTemplateFresh, instantiateDerivation, ExpansionCertificate.checkFresh,
        ExpansionCertificate.freshIntervals,
        freshIntervals_empty_of_macroFree code first firstValid,
        freshIntervals_empty_of_macroFree code second secondValid,
        NLisp.CExpansion.disjointIntervals, ExpansionCertificate.check,
        sourceJoin, certificateJoin, firstChecked, secondChecked]

theorem abstractDerivation_check_roundtrip (rules : List (Nat × Tree))
    (code : BindingCode) (certificate : Certificate) :
    checkTemplate (abstractRuleEnvironment code rules) code
        (abstractDerivation code certificate) =
      ExpansionCertificate.check rules certificate := by
  calc
    checkTemplate (abstractRuleEnvironment code rules) code
        (abstractDerivation code certificate) =
        ExpansionCertificate.check
          (instantiateRuleEnvironment code (abstractRuleEnvironment code rules))
          (instantiateDerivation code (abstractDerivation code certificate)) :=
      checkTemplateDirect_eq_treeChecker _ _ _
    _ = ExpansionCertificate.check rules certificate := by
      simp [instantiateDerivation_abstractDerivation,
        instantiateRuleEnvironment_abstractRuleEnvironment]

end NLisp.ProofSharing
