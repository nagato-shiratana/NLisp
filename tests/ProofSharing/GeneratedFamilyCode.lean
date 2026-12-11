import NLisp.ProofSharing.GeneratedFamilyCode

open NLisp.CMacroCopy NLisp.ProofSharing

private def rules : List (Nat × Tree) := generatedRulesThrough 2
private def code : GeneratedFamilyCode := ⟨2, 0⟩

example : checkGeneratedFamilyCode rules code = true := by
  simpa [rules, code] using checkGeneratedFamilyCode_canonical 2 0

example : ∃ certificate,
    NLisp.ExpansionCertificate.source certificate = generatedLevelCall 2 ∧
    NLisp.ExpansionCertificate.target certificate = generatedExpansionTree 2 0 ∧
    NLisp.ExpansionCertificate.check rules certificate = true :=
  checkGeneratedFamilyCode_sound rules code (by
    simpa [rules, code] using checkGeneratedFamilyCode_canonical 2 0)

example : generatedFamilyRequestBits rules code <
    expandedFamilyRequestBits rules
      (generatedExpansionTreeCertificate 2 2 0) := by
  apply generatedFamilyCode_compresses_zeroFresh rules 2 (by decide)
  rfl

#print axioms checkGeneratedFamilyCode_canonical
#print axioms checkGeneratedFamilyCode_sound
#print axioms generatedFamilyCode_compresses_zeroFresh
