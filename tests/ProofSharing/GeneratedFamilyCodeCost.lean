import NLisp.ProofSharing.GeneratedFamilyCodeCost

open NLisp.CMacroCopy NLisp.ProofSharing

private def rules : List (Nat × Tree) := generatedRulesThrough 2
private def code : GeneratedFamilyCode := ⟨2, 0⟩

example : (checkGeneratedFamilyCodeWithCost rules code).1 = true := by
  rw [checkGeneratedFamilyCodeWithCost_result]
  simpa [rules, code] using checkGeneratedFamilyCode_canonical 2 0

example : (checkGeneratedFamilyCodeWithCost rules code).2 ≤
    NLisp.CertificateSize.rulesBits rules + 1 + generatedFamilyRowsCostBudget rules 2 := by
  exact checkGeneratedFamilyCodeWithCost_cost_le rules code

example : (checkGeneratedFamilyCodeWithCost [] code).1 = false := by
  rw [checkGeneratedFamilyCodeWithCost_result]
  decide

#print axioms generatedFamilyStepWithCost_result
#print axioms generatedFamilyRowsWithCost_result
#print axioms generatedFamilyRowsWithCost_le_budget
#print axioms checkGeneratedFamilyCodeWithCost_result
#print axioms checkGeneratedFamilyCodeWithCost_cost_le
