import NLisp.ProofSharing.AbstractCopierTransport
import NLisp.ProofSharing.SharedDAGCost

/-! # Encoded-size and checking-cost bounds for generated DAGs

Compose heterogeneous-chain certificate generation with the existing
bit-size model and quadratic checker-cost theorem. The payload contribution
remains explicit in each concrete certificate's encoded bit size.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy

/-- A heterogeneous expansion chain produces a directly accepted SharedDAG
certificate in each realization. Both tables have `2*n-1` rows, and each
measured checker cost is bounded quadratically by that table's encoded bits.
The bound is representation-sensitive: realized token spellings contribute
their actual tree bits to each certificate. -/
theorem heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_costed
    (first second : BindingCode) (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ firstCertificate secondCertificate steps,
      checkedSharedDAGEndpoints (instantiateRuleEnvironment first abstractRules)
        firstCertificate = some (instantiateTree first source, instantiateTree first target) ∧
      checkSharedDAG (instantiateRuleEnvironment first abstractRules) firstCertificate = true ∧
      checkedSharedDAGEndpoints (instantiateRuleEnvironment second abstractRules)
        secondCertificate = some (instantiateTree second source, instantiateTree second target) ∧
      checkSharedDAG (instantiateRuleEnvironment second abstractRules) secondCertificate = true ∧
      firstCertificate.entries.length + 1 = 2 * steps ∧
      secondCertificate.entries.length + 1 = 2 * steps ∧
      (checkSharedDAGWithCost (instantiateRuleEnvironment first abstractRules)
        firstCertificate).2 ≤
          2 * sharedDAGBits firstCertificate +
            sharedDAGBits firstCertificate *
              ((instantiateRuleEnvironment first abstractRules).length +
                4 * sharedDAGBits firstCertificate) ∧
      (checkSharedDAGWithCost (instantiateRuleEnvironment second abstractRules)
        secondCertificate).2 ≤
          2 * sharedDAGBits secondCertificate +
            sharedDAGBits secondCertificate *
              ((instantiateRuleEnvironment second abstractRules).length +
                4 * sharedDAGBits secondCertificate) := by
  obtain ⟨firstCertificate, secondCertificate, steps,
    firstEndpoints, firstAccepted, secondEndpoints, secondAccepted,
    firstRows, secondRows⟩ :=
      heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_entryCount
        first second abstractRules source target chain
  have firstCostAccepted :
      (checkSharedDAGWithCost (instantiateRuleEnvironment first abstractRules)
        firstCertificate).1 = true := by
    rw [checkSharedDAGWithCost_result]
    exact firstAccepted
  have secondCostAccepted :
      (checkSharedDAGWithCost (instantiateRuleEnvironment second abstractRules)
        secondCertificate).1 = true := by
    rw [checkSharedDAGWithCost_result]
    exact secondAccepted
  have firstCost := checkSharedDAGWithCost_cost_le_quadratic
    (instantiateRuleEnvironment first abstractRules) firstCertificate firstCostAccepted
  have secondCost := checkSharedDAGWithCost_cost_le_quadratic
    (instantiateRuleEnvironment second abstractRules) secondCertificate secondCostAccepted
  exact ⟨firstCertificate, secondCertificate, steps,
    firstEndpoints, firstAccepted, secondEndpoints, secondAccepted,
    firstRows, secondRows, firstCost, secondCost⟩

end NLisp.ProofSharing
