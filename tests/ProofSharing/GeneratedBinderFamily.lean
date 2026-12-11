import NLisp.ProofSharing.GeneratedBinderFamily

open NLisp.ProofSharing
open NLisp.ExpansionCertificate

example : NLisp.CExpansion.Expands generatedBinderRules generatedBinderCall1
    generatedBinderBranchTarget := generatedBinderBranch_expands
example : checkSharedDAG generatedBinderRules generatedBinderBranchDAG = true :=
  generatedBinderBranchDAG_accepted
example : abstractGeneratedLambda (generatedLambda 5) =
    abstractGeneratedLambda (generatedLambda 8) :=
  generatedBinder_outputs_have_same_abstract_shape
example : generatedLambda 5 ≠ generatedLambda 8 := by decide

#print axioms generatedBinderBranch_expands
#print axioms generatedBinderBranchDAG_accepted
#print axioms generatedBinder_outputs_have_same_abstract_shape
#print axioms generatedBinderBranchDAG_unfolds_to_accepted_tree_certificate
