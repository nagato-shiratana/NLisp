import NLisp.ProofSharing.ParametricGeneratedBinderFamily

open NLisp.ProofSharing

example (firstFresh secondFresh : Nat) :=
  generatedBaseStep_reuses_abstract_output firstFresh secondFresh

example (depth fresh : Nat) :=
  generatedExpansionTree_shared_shape_with_distinct_ids depth fresh

example := generatedBaseFreshProfile_wellFormed
example (fresh : Nat) := generatedBaseOutput_binder_token_matches_profile fresh
example (fresh : Nat) := generatedBaseOutput_binder_name_matches_offset fresh
example (firstFresh secondFresh : Nat) :=
  generatedBaseStep_crossInstantiation_certificates firstFresh secondFresh
example (depth fresh : Nat) :=
  generatedExpansionTreeCertificate_accepted depth depth fresh (Nat.le_refl depth)
example (depth fresh : Nat) :=
  generatedExpansionTreeCertificate_nodeCount depth depth fresh
example (depth fresh : Nat) :=
  checkGeneratedFamilyDAG_canonical depth fresh
example (certificate : GeneratedFamilyDAGCertificate)
    (accepted : checkGeneratedFamilyDAG certificate = true) :=
  checkGeneratedFamilyDAG_sound certificate accepted
example (certificate : GeneratedFamilyDAGCertificate)
    (accepted : checkGeneratedFamilyDAG certificate = true) :=
  checkGeneratedFamilyDAG_sound_with_binding_schedule certificate accepted
example (depth : Nat) := generatedRulesThrough_length depth
example (certificate : GeneratedFamilyDAGCertificate) :=
  generatedFamilyDAGRowCount_exact certificate
example (depth fresh : Nat) :=
  checkGeneratedFamilyDAG_canonical depth fresh
example (depth fresh : Nat) :=
  checkGeneratedFamilyDAG_rejects_missing_rules depth fresh
example (depth fresh : Nat) :=
  generatedFamilyDAG_rows_le_treeCertificate_nodes depth fresh

#print axioms generatedBaseOutput_same_abstract_shape
#print axioms generatedBaseStep_reuses_abstract_output
#print axioms generatedExpansionTree_shared_shape_with_distinct_ids
#print axioms generatedBaseFreshProfile_wellFormed
#print axioms generatedBaseOutput_binder_token_matches_profile
#print axioms generatedBaseOutput_binder_name_matches_offset
#print axioms generatedBaseStep_crossInstantiation_certificates
#print axioms generatedExpansionTreeCertificate_accepted
#print axioms generatedExpansionTreeCertificate_nodeCount
#print axioms checkGeneratedFamilyDAG_sound
#print axioms checkGeneratedFamilyDAG_sound_with_binding_schedule
#print axioms generatedRulesThrough_length
#print axioms checkGeneratedFamilyDAG_rejects_missing_rules
#print axioms generatedFamilyDAG_rows_le_treeCertificate_nodes
