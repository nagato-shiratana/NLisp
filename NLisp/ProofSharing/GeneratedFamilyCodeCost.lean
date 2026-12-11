import NLisp.ProofSharing.GeneratedFamilyCode

/-! # Partial checker cost model for the generated-family code

The model charges rule-table comparison by its encoded size and delegates
each representative macro row to `checkStepWithMatchCost`. As in the shared
DAG cost model, the internal work of `copyWithMacros` is not included. -/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.ExpansionCertificate

noncomputable def generatedFamilyStepWithCost
    (rules : List (Nat × Tree)) (fresh level : Nat) : Bool × Nat :=
  checkStepWithMatchCost rules 0 5 fresh
    (if level = 0 then fresh + 1 else fresh)
    (generatedLevelRule level) (generatedLevelCall level)
    (generatedLevelOutput level fresh)

theorem generatedFamilyStepWithCost_result
    (rules : List (Nat × Tree)) (fresh level : Nat) :
    (generatedFamilyStepWithCost rules fresh level).1 =
      checkStep rules 0 5 fresh (if level = 0 then fresh + 1 else fresh)
        (generatedLevelRule level) (generatedLevelCall level)
        (generatedLevelOutput level fresh) := by
  simp [generatedFamilyStepWithCost, checkStepWithMatchCost_result]

noncomputable def generatedFamilyRowsWithCost
    (environmentDepth fresh : Nat) : Nat → Bool × Nat
  | 0 => generatedFamilyStepWithCost (generatedRulesThrough environmentDepth) fresh 0
  | level + 1 =>
      let (rowAccepted, rowCost) := generatedFamilyStepWithCost
        (generatedRulesThrough environmentDepth) fresh (level + 1)
      if rowAccepted then
        let (tailAccepted, tailCost) := generatedFamilyRowsWithCost environmentDepth fresh level
        (rowAccepted && tailAccepted, rowCost + tailCost + 1)
      else (false, rowCost + 1)
termination_by remaining => remaining

theorem generatedFamilyRowsWithCost_result
    (environmentDepth fresh remaining : Nat) :
    (generatedFamilyRowsWithCost environmentDepth fresh remaining).1 =
      generatedFamilyRowsAccepted environmentDepth fresh remaining := by
  induction remaining with
  | zero =>
      rw [generatedFamilyRowsWithCost]
      rw [generatedFamilyStepWithCost_result]
      change generatedFamilyStepCheck environmentDepth fresh 0 = _
      rfl
  | succ level ih =>
      rw [generatedFamilyRowsWithCost]
      cases row : generatedFamilyStepWithCost
          (generatedRulesThrough environmentDepth) fresh (level + 1) with
      | mk accepted cost =>
          have rowResult : accepted =
              generatedFamilyStepCheck environmentDepth fresh (level + 1) := by
            have h := congrArg Prod.fst row
            calc
              accepted = (generatedFamilyStepWithCost
                  (generatedRulesThrough environmentDepth) fresh (level + 1)).1 := h.symm
              _ = generatedFamilyStepCheck environmentDepth fresh (level + 1) := by
                simpa [generatedFamilyStepCheck, generatedFamilyStepWithCost,
                  Nat.succ_ne_zero] using
                  (checkStepWithMatchCost_result (generatedRulesThrough environmentDepth)
                    0 5 fresh fresh (generatedLevelRule (level + 1))
                    (generatedLevelCall (level + 1)) (generatedLevelOutput (level + 1) fresh))
          cases hcheck : generatedFamilyStepCheck environmentDepth fresh (level + 1) <;>
            simp [generatedFamilyRowsAccepted, rowResult, hcheck, ih]

noncomputable def checkGeneratedFamilyCodeWithCost
    (rules : List (Nat × Tree)) (code : GeneratedFamilyCode) : Bool × Nat :=
  let ruleComparisonCost := NLisp.CertificateSize.rulesBits rules + 1
  if rules = generatedRulesThrough code.depth then
    let (rowsAccepted, rowsCost) := generatedFamilyRowsWithCost
      code.depth code.fresh code.depth
    (rowsAccepted, ruleComparisonCost + rowsCost)
  else (false, ruleComparisonCost)

theorem checkGeneratedFamilyCodeWithCost_result
    (rules : List (Nat × Tree)) (code : GeneratedFamilyCode) :
    (checkGeneratedFamilyCodeWithCost rules code).1 =
      checkGeneratedFamilyCode rules code := by
  by_cases rulesMatch : rules = generatedRulesThrough code.depth
  · simp [checkGeneratedFamilyCodeWithCost, checkGeneratedFamilyCode,
      rulesMatch, generatedFamilyRowsWithCost_result]
  · simp [checkGeneratedFamilyCodeWithCost, checkGeneratedFamilyCode,
      rulesMatch]

def generatedFamilyStepCostBudget (rules : List (Nat × Tree)) (level : Nat) : Nat :=
  NLisp.CExpansion.matchRuleParameterCount (generatedLevelRule level) +
    rules.length + 2

def generatedFamilyRowsCostBudget (rules : List (Nat × Tree)) : Nat → Nat
  | 0 => generatedFamilyStepCostBudget rules 0
  | level + 1 => generatedFamilyStepCostBudget rules (level + 1) +
      generatedFamilyRowsCostBudget rules level + 1

theorem generatedFamilyRowsWithCost_le_budget
    (environmentDepth fresh remaining : Nat) :
    (generatedFamilyRowsWithCost environmentDepth fresh remaining).2 ≤
      generatedFamilyRowsCostBudget (generatedRulesThrough environmentDepth) remaining := by
  induction remaining with
  | zero =>
      simpa [generatedFamilyRowsWithCost, generatedFamilyStepWithCost,
        generatedFamilyRowsCostBudget, generatedFamilyStepCostBudget] using
        (NLisp.ExpansionCertificate.checkStepWithMatchCost_cost_le
        (generatedRulesThrough environmentDepth) 0 5 fresh (fresh + 1) (generatedLevelRule 0)
        (generatedLevelCall 0) (generatedLevelOutput 0 fresh))
  | succ level ih =>
      let rules := generatedRulesThrough environmentDepth
      cases row : generatedFamilyStepWithCost rules fresh (level + 1) with
      | mk accepted cost =>
          have stepBound : cost ≤ generatedFamilyStepCostBudget rules (level + 1) := by
            have costEq : cost = (checkStepWithMatchCost
                (generatedRulesThrough environmentDepth) 0 5 fresh fresh
                (generatedLevelRule (level + 1)) (generatedLevelCall (level + 1))
                (generatedLevelOutput (level + 1) fresh)).2 := by
              have h := congrArg Prod.snd row
              simpa [rules, generatedFamilyStepWithCost, Nat.succ_ne_zero] using h.symm
            rw [costEq]
            have h := NLisp.ExpansionCertificate.checkStepWithMatchCost_cost_le
              (generatedRulesThrough environmentDepth) 0 5 fresh fresh
              (generatedLevelRule (level + 1))
              (generatedLevelCall (level + 1)) (generatedLevelOutput (level + 1) fresh)
            simpa [rules, generatedFamilyStepCostBudget] using h
          have stepBound' : cost ≤ generatedFamilyStepCostBudget
              (generatedRulesThrough environmentDepth) (level + 1) := by
            simpa [rules] using stepBound
          rw [generatedFamilyRowsWithCost]
          rw [row]
          cases accepted
          · simp [generatedFamilyRowsWithCost, row, generatedFamilyRowsCostBudget]
            omega
          · simp [generatedFamilyRowsWithCost, row, generatedFamilyRowsCostBudget]
            omega

theorem checkGeneratedFamilyCodeWithCost_cost_le
    (rules : List (Nat × Tree)) (code : GeneratedFamilyCode) :
    (checkGeneratedFamilyCodeWithCost rules code).2 ≤
      NLisp.CertificateSize.rulesBits rules + 1 +
        generatedFamilyRowsCostBudget rules code.depth := by
  by_cases rulesMatch : rules = generatedRulesThrough code.depth
  · subst rules
    simp only [checkGeneratedFamilyCodeWithCost, if_pos]
    exact Nat.add_le_add_left
      (generatedFamilyRowsWithCost_le_budget code.depth code.fresh code.depth)
      (NLisp.CertificateSize.rulesBits (generatedRulesThrough code.depth) + 1)
  · simp only [checkGeneratedFamilyCodeWithCost, if_neg rulesMatch]
    exact Nat.le_add_right _ _

end NLisp.ProofSharing
