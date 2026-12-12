import NLisp.ProofSharing.SharingFamilies

open NLisp.CMacroCopy NLisp.ExpansionCertificate
open NLisp.ProofSharing

private def familyTree : Tree := .atom ⟨"seed", none, 17⟩

example (depth : Nat) :
    (doublingEntries familyTree depth).length = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [doublingEntries, ih]

example (depth : Nat) :
    NLisp.ExpansionCertificate.certificateNodeCount (doublingCertificate familyTree depth) =
      2 ^ (depth + 1) - 1 := by
  exact doublingCertificate_nodeCount familyTree depth

example (depth : Nat) :
    unfoldSharedDAGCertificate (doublingDAG familyTree depth) =
      some (doublingCertificate familyTree depth) := by
  simp [unfoldSharedDAGCertificate, doublingDAG, unfold_doublingDAG]

example (depth : Nat) :
    match unfoldSharedDAGCertificate (doublingDAG familyTree depth) with
    | some certificate =>
        NLisp.ExpansionCertificate.certificateNodeCount certificate = 2 ^ (depth + 1) - 1
    | none => False := by
  exact unfold_doublingDAG_nodeCount familyTree depth

example (depth : Nat) :
    depth + 1 ≤ sharedDAGBits (doublingDAG familyTree depth) := by
  exact doublingDAG_bits_atLeast_entries familyTree depth

example (depth : Nat) :
    sharedDAGBits (doublingDAG familyTree depth) ≤
      2 * (depth + 1) + 3 + (1 + NLisp.CertificateSize.treeBits familyTree) +
        depth * (2 * depth + 7) + 1 := by
  exact doublingDAG_bits_le_quadratic familyTree depth

example (depth : Nat) :
    match unfoldSharedDAGCertificate (doublingDAG familyTree depth) with
    | some certificate =>
        2 ^ (depth + 1) - 1 ≤ NLisp.CertificateSize.certificateBits certificate
    | none => False := by
  exact doublingUnfoldedCertificate_bits_lower_bound familyTree depth

example : doublingFamilySeed = familyTree := by rfl

example :
    sharedDAGBits (doublingDAG doublingFamilySeed 16) <
      NLisp.CertificateSize.certificateBits (doublingCertificate doublingFamilySeed 16) := by
  exact doublingFamily_seed_depth16_compresses

example (interfaceBits : Nat) (interfaceBound : interfaceBits ≤ 130307) :
    sharedDAGBitsWithInterface (doublingDAG doublingFamilySeed 16) interfaceBits <
      NLisp.CertificateSize.certificateBits (doublingCertificate doublingFamilySeed 16) := by
  exact doublingFamily_seed_depth16_with_interface_compresses interfaceBits interfaceBound

example (depth : Nat) (large : 16 ≤ depth) :
    sharedDAGBits (doublingDAG doublingFamilySeed depth) <
      NLisp.CertificateSize.certificateBits (doublingCertificate doublingFamilySeed depth) := by
  exact doublingFamily_compresses_from_depth16 depth large

example (rules : List (Nat × Tree)) (depth : Nat)
    (baseAccepted : NLisp.ExpansionCertificate.check rules (.refl familyTree) = true) :
    NLisp.ExpansionCertificate.check rules (doublingCertificate familyTree depth) = true := by
  exact doublingCertificate_treeCheck rules familyTree depth baseAccepted

example (rules : List (Nat × Tree)) (depth : Nat) :
    checkSharedDAG rules (doublingDAG familyTree depth) = true := by
  exact doublingDAG_accepted rules familyTree depth

example (rules : List (Nat × Tree)) (depth : Nat)
    (baseAccepted : NLisp.ExpansionCertificate.check rules (.refl familyTree) = true) :
    (unfoldSharedDAGCertificate (doublingDAG familyTree depth)).map
      (NLisp.ExpansionCertificate.check rules) = some true := by
  exact unfold_doublingDAG_legacy_check rules familyTree depth baseAccepted

example :
    NLisp.ExpansionCertificate.check loopingMacroRules loopingMacroCertificate = true := by
  exact loopingMacroCertificate_accepted

example (depth : Nat) :
    NLisp.CExpansion.Expands loopingMacroRules loopingMacroCall loopingMacroCall := by
  exact loopingMacroStep_expands

example (depth : Nat) :
    NLisp.ExpansionCertificate.check loopingMacroRules
      (loopingMacroRepeatedCertificate depth) = true := by
  exact loopingMacroRepeated_accepted depth

example (depth : Nat) :
    NLisp.ExpansionCertificate.certificateNodeCount
      (loopingMacroRepeatedCertificate depth) = 2 ^ (depth + 1) - 1 := by
  exact loopingMacroRepeated_nodeCount depth

example (depth : Nat) :
    checkSharedDAG loopingMacroRules (loopingMacroDAG depth) = true := by
  exact loopingMacroDAG_accepted depth

example (depth : Nat) :
    unfoldSharedDAGCertificate (loopingMacroDAG depth) =
      some (loopingMacroRepeatedCertificate depth) := by
  exact loopingMacroDAG_unfolded_certificate depth

example (depth : Nat) :
    match unfoldSharedDAGCertificate (loopingMacroDAG depth) with
    | some certificate =>
        NLisp.ExpansionCertificate.certificateNodeCount certificate = 2 ^ (depth + 1) - 1
    | none => False := by
  exact loopingMacroDAG_unfolded_nodeCount depth

example (depth : Nat) (large : 16 ≤ depth) :
    sharedDAGBits (loopingMacroDAG depth) <
      NLisp.CertificateSize.certificateBits (loopingMacroRepeatedCertificate depth) := by
  exact loopingMacroDAG_compresses_from_depth16 depth large

#print axioms doublingCertificate_nodeCount
#print axioms doublingCertificate_treeCheck
#print axioms unfold_doublingDAG
#print axioms unfold_doublingDAG_nodeCount
#print axioms doublingDAG_bits_atLeast_entries
#print axioms doublingDAG_accepted
#print axioms doublingDAG_bits_exact
#print axioms doublingDAG_bits_le_quadratic
#print axioms doublingUnfoldedCertificate_bits_lower_bound
#print axioms doublingFamily_seed_depth16_compresses
#print axioms doublingFamily_compresses_from_depth16
#print axioms unfold_doublingDAG_legacy_check
#print axioms loopingMacroStep_expands
#print axioms loopingMacroRepeated_accepted
#print axioms loopingMacroRepeated_nodeCount
#print axioms loopingMacroDAG_accepted
#print axioms loopingMacroDAG_unfolded_certificate
#print axioms loopingMacroDAG_unfolded_nodeCount
#print axioms loopingMacroDAG_compresses_from_depth16
#print axioms branchingStep0_accepted
#print axioms branchingStep1_accepted
#print axioms branchingStep2_accepted
#print axioms terminatingBranchingMacro_expands_to_four_leaves
#print axioms terminatingBranchingDAG1_accepted
#print axioms terminatingBranchingDAG1_unfolded_tree_accepted
