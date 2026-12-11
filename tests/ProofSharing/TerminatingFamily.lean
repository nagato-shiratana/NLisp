import NLisp.ProofSharing.TerminatingFamily

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ProofSharing

example (depth : Nat) :
    Expands (terminatingRulesThrough depth) (terminatingLevelCall depth)
      (terminatingExpandedTree depth) :=
  terminatingMacroFamily_expands depth

example (depth : Nat) :
    terminatingInertLeafCount (terminatingExpandedTree depth) = 2 ^ depth :=
  terminatingExpandedTree_leafCount depth

example (depth : Nat) :
    2 ^ depth ≤ sharedDAGBits (terminatingFamilyDAG (depth + 1)) :=
  terminatingFamilyDAG_bits_ge_leaf_count depth

example : NLisp.ExpansionCertificate.checkStep (terminatingRulesThrough 2) 0 5 40 40
    (terminatingLevelRule 2) (terminatingLevelCall 2) (terminatingLevelOutput 2) = true :=
  terminatingLevelStep_accepted 2 2 (Nat.le_refl 2) 40

example : checkSharedDAG (terminatingRulesThrough 0) (terminatingFamilyDAG 0) = true := by
  decide

example : checkSharedDAG (terminatingRulesThrough 1) (terminatingFamilyDAG 1) = true := by
  decide

example : checkSharedDAG (terminatingRulesThrough 2) (terminatingFamilyDAG 2) = true := by
  decide

#print axioms terminatingLevelStep_accepted
#print axioms terminatingLevelExpansion
#print axioms terminatingMacroFamily_expands
#print axioms terminatingExpandedTree_leafCount
#print axioms terminatingFamilyDAG_bits_ge_leaf_count
