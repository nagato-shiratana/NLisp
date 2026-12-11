import NLisp.ProofSharing.GeneratedDAGCost

open NLisp.ProofSharing
open NLisp.CMacroCopy

example (first second : BindingCode)
    (abstractRules : List (Nat × AbstractTree))
    (source target : AbstractTree)
    (chain : HeterogeneousParameterizedExpansionChain first
      (instantiateRuleEnvironment first abstractRules) source target) :
    ∃ (firstCertificate secondCertificate : SharedDAGCertificate) (steps : Nat),
      firstCertificate.entries.length + 1 = 2 * steps ∧
      secondCertificate.entries.length + 1 = 2 * steps := by
  obtain ⟨firstCertificate, secondCertificate, steps, _firstEndpoints,
    _firstAccepted, _secondEndpoints, _secondAccepted, firstRows, secondRows,
    _firstCost, _secondCost⟩ :=
      heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_costed
        first second abstractRules source target chain
  exact ⟨firstCertificate, secondCertificate, steps, firstRows, secondRows⟩

#print axioms
  heterogeneous_parameterized_chain_sharedDAG_cross_instantiations_costed
