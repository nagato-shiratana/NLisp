import NLisp.ProofSharing.DerivationTemplate

open NLisp.CMacroCopy NLisp.ExpansionCertificate NLisp.ProofSharing

private def macroFreeIdentityTemplate : DerivationTemplate :=
  .trans (.refl (.atom ⟨"x", none, .rigid 5⟩))
    (.refl (.atom ⟨"x", none, .rigid 5⟩))

private theorem macroFreeIdentityTemplate_wellFormed :
    MacroFreeWellFormed macroFreeIdentityTemplate := by
  apply MacroFreeWellFormed.trans
  · exact .refl _
  · exact .refl _
  · rfl

example : abstractTemplateSource macroFreeIdentityTemplate =
    abstractTemplateTarget macroFreeIdentityTemplate :=
  macroFreeWellFormed_endpoints_eq macroFreeIdentityTemplate
    macroFreeIdentityTemplate_wellFormed

example (code : BindingCode) :
    templateSource code macroFreeIdentityTemplate =
      templateTarget code macroFreeIdentityTemplate :=
  macroFreeWellFormed_realized_endpoints_eq code macroFreeIdentityTemplate
    macroFreeIdentityTemplate_wellFormed

example (code : BindingCode) (certificate : Certificate) :
    instantiateDerivation code (abstractDerivation code certificate) = certificate :=
  instantiateDerivation_abstractDerivation code certificate

example (rules : List (Nat × Tree)) (code : BindingCode)
    (certificate : Certificate) :
    checkTemplate (abstractRuleEnvironment code rules) code
      (abstractDerivation code certificate) =
      NLisp.ExpansionCertificate.check rules certificate :=
  abstractDerivation_check_roundtrip rules code certificate

example (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (template : DerivationTemplate)
    (accepted : checkTemplateFresh rules code template = true) :
    NLisp.CExpansion.Expands (instantiateRuleEnvironment code rules)
        (templateSource code template) (templateTarget code template) ∧
      NLisp.CExpansion.disjointIntervals
        (NLisp.ExpansionCertificate.freshIntervals (instantiateDerivation code template)) = true :=
  checkTemplateFresh_sound rules code template accepted

example (rules : List (Nat × AbstractTree)) (code : BindingCode) :
    checkTemplateFresh rules code macroFreeIdentityTemplate = true :=
  checkTemplateFresh_macroFree rules code macroFreeIdentityTemplate
    macroFreeIdentityTemplate_wellFormed

example (rules : List (Nat × AbstractTree)) (code : BindingCode) :
    checkTemplateDirect rules code macroFreeIdentityTemplate = true :=
  checkTemplateDirect_macroFree rules code macroFreeIdentityTemplate
    macroFreeIdentityTemplate_wellFormed

example (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (template : DerivationTemplate)
    (accepted : checkTemplateFresh rules code template = true) :
    checkTemplate rules code template = true :=
  checkTemplateFresh_implies_checkTemplate rules code template accepted

example (rules : List (Nat × AbstractTree)) (first second : BindingCode)
    (template : DerivationTemplate)
    (rulesAgree : instantiateRuleEnvironment first rules =
      instantiateRuleEnvironment second rules)
    (templateAgree : DerivationRealizationAgreement first second template)
    (accepted : checkTemplate rules first template = true) :
    checkTemplate rules second template = true ∧
      NLisp.CExpansion.Expands (instantiateRuleEnvironment second rules)
        (templateSource second template) (templateTarget second template) :=
  checkTemplate_transport rules first second template rulesAgree templateAgree accepted

#print axioms instantiateDerivation_abstractDerivation
#print axioms checkTemplateDirect_eq_treeChecker
#print axioms checkTemplate_sound
#print axioms instantiateDerivation_agrees
#print axioms checkTemplate_agrees
#print axioms checkTemplate_transport
#print axioms abstractDerivation_check_roundtrip
#print axioms checkTemplateFresh_sound
#print axioms checkTemplateFresh_implies_checkTemplate
#print axioms checkTemplateFresh_macroFree
#print axioms checkTemplateDirect_macroFree
#print axioms macroFreeWellFormed_endpoints_eq
#print axioms macroFreeWellFormed_realized_endpoints_eq
