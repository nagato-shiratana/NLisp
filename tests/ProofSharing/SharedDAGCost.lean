import NLisp.ProofSharing.SharedDAGCost

open NLisp.CMacroCopy NLisp.ProofSharing

example : listLookupWithCost ([10, 20] : List Nat) 1 = (some 20, 2) := rfl
example : listLookupWithCost ([10, 20] : List Nat) 9 = (none, 2) := rfl

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate) :
    (checkSharedDAGWithCost rules certificate).1 =
      checkSharedDAG rules certificate :=
  checkSharedDAGWithCost_result rules certificate

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (tree : Tree) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.refl tree) ≤ sharedDAGEntryBits (.refl tree) :=
  sharedDAGEntryCheckCost_refl_le_bits rules verifiedPrefix tree

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (index : Nat) (summary : VerifiedSummary rules)
    (found : verifiedPrefix.get? index = some summary) :
    verifiedSummaryEndpointBits summary ≤ verifiedPrefixEndpointBits verifiedPrefix :=
  verifiedPrefixEndpointBits_get_le verifiedPrefix index summary found

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (index : Nat) (summary : VerifiedSummary rules)
    (found : verifiedPrefix.get? index = some summary) :
    verifiedSummaryEndpointNodes summary ≤ verifiedPrefixEndpointNodes verifiedPrefix :=
  verifiedPrefixEndpointNodes_get_le verifiedPrefix index summary found

example (entry : SharedDAGEntry) :
    sharedDAGEntryEndpointPayloadNodes entry ≤ sharedDAGEntryBits entry :=
  sharedDAGEntryEndpointPayloadNodes_le_bits entry

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (origin fuel fresh final : Nat) (rule input output : Tree) :
    sharedDAGEntryCheckCost rules verifiedPrefix
        (.macroStep origin fuel fresh final rule input output) ≤
      2 * sharedDAGEntryBits (.macroStep origin fuel fresh final rule input output) +
        rules.length :=
  sharedDAGEntryCheckCost_macroStep_le_bits rules verifiedPrefix origin fuel fresh final
    rule input output

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (pre : List Tree) (suffix : List Tree) (index : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (SharedDAGEntry.congList pre suffix index) ≤
      sharedDAGEntryBits (SharedDAGEntry.congList pre suffix index) + verifiedPrefix.length :=
  sharedDAGEntryCheckCost_congList_le_bits rules verifiedPrefix pre suffix index

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix
        (.trans firstIndex secondIndex) ≤
      sharedDAGEntryBits (.trans firstIndex secondIndex) +
        2 * verifiedPrefix.length +
        (match (listLookupWithCost verifiedPrefix firstIndex).1,
            (listLookupWithCost verifiedPrefix secondIndex).1 with
          | some first, some second =>
              (NLisp.CMacroCopy.treeEqWithWorstCaseCost first.target second.source).2
          | _, _ => 0) :=
  sharedDAGEntryCheckCost_trans_le_bits_plus_prefix rules verifiedPrefix
    firstIndex secondIndex

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.trans firstIndex secondIndex) ≤
      sharedDAGEntryBits (.trans firstIndex secondIndex) +
        2 * verifiedPrefix.length +
        (match (listLookupWithCost verifiedPrefix firstIndex).1,
            (listLookupWithCost verifiedPrefix secondIndex).1 with
          | some first, some second =>
              NLisp.CertificateSize.treeBits first.target +
                NLisp.CertificateSize.treeBits second.source
          | _, _ => 0) :=
  sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits
    rules verifiedPrefix firstIndex secondIndex

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (entry : SharedDAGEntry) :
    sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
      2 * sharedDAGEntryBits entry + rules.length +
        2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointBits verifiedPrefix :=
  sharedDAGEntryCheckCost_le_prefixBound rules verifiedPrefix entry

example (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (entry : SharedDAGEntry) :
    sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
      2 * sharedDAGEntryBits entry + rules.length +
        2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointNodes verifiedPrefix :=
  sharedDAGEntryCheckCost_le_prefixNodeBound rules verifiedPrefix entry

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules certificate.entries [] none).1 =
      some (finalPrefix, finalRoot)) :
    verifiedPrefixEndpointNodes finalPrefix ≤ sharedDAGBits certificate :=
  verifySharedDAGAuxWithCost_finalEndpointNodes_le_bits
    rules certificate finalPrefix finalRoot success

example (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verified : List (VerifiedSummary rules)) (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules entries verified root).1 =
      some (finalPrefix, finalRoot)) :
    finalPrefix.length = verified.length + entries.length :=
  verifySharedDAGAuxWithCost_success_prefix_length
    rules entries verified root finalPrefix finalRoot success

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      (verifySharedDAGAuxWithBudget rules certificate.entries [] none).2 :=
  checkSharedDAGWithCost_cost_le_budget rules certificate

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : (checkSharedDAGWithCost rules certificate).1 = true) :
    certificate.entries.length ≤ (checkSharedDAGWithCost rules certificate).2 :=
  checkSharedDAGWithCost_cost_ge_entries rules certificate accepted

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (prefixLength endpointCap : Nat)
    (prefixLengthBound : prefixLength ≤ sharedDAGBits certificate)
    (endpointCapBound : endpointCap ≤ sharedDAGBits certificate) :
    sharedDAGEntriesCostEnvelope rules prefixLength endpointCap certificate.entries ≤
      2 * sharedDAGBits certificate +
        sharedDAGBits certificate * (rules.length + 4 * sharedDAGBits certificate) :=
  sharedDAGEntriesCostEnvelope_le_quadratic rules certificate prefixLength endpointCap
    prefixLengthBound endpointCapBound

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : (checkSharedDAGWithCost rules certificate).1 = true) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGBits certificate +
        sharedDAGBits certificate * (rules.length + 4 * sharedDAGBits certificate) :=
  checkSharedDAGWithCost_cost_le_quadratic rules certificate accepted

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : (checkSharedDAGWithCost rules certificate).1 = true) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGCheckInputBits rules certificate +
        4 * sharedDAGCheckInputBits rules certificate *
          sharedDAGCheckInputBits rules certificate :=
  checkSharedDAGWithCost_cost_le_quadratic_totalBits rules certificate accepted

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGCheckInputBits rules certificate +
        4 * sharedDAGCheckInputBits rules certificate *
          sharedDAGCheckInputBits rules certificate :=
  checkSharedDAGWithCost_cost_le_quadratic_totalBits_unconditionally
    rules certificate

#print axioms listLookupWithCost_result
#print axioms listLookupWithCost_le_length
#print axioms verifySharedDAGAuxWithCost_result
#print axioms checkSharedDAGWithCost_result
#print axioms sharedDAGEntryCheckCost_macroStep_le_bits
#print axioms sharedDAGEntryCheckCost_congList_le_bits
#print axioms sharedDAGEntryCheckCost_trans_le_bits_plus_prefix
#print axioms sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits
#print axioms sharedDAGEntryCheckCost_le_prefixBound
#print axioms sharedDAGEntryCheckCost_le_prefixNodeBound
#print axioms verifySharedDAGEntry_endpointNodes_le
#print axioms verifySharedDAGAuxWithCost_endpointNodes_le_payload
#print axioms verifySharedDAGAuxWithCost_finalEndpointNodes_le_bits
#print axioms verifySharedDAGAuxWithCost_success_prefix_length
#print axioms sharedDAGEntryCheckCost_le_budget
#print axioms verifySharedDAGAuxWithCost_le_budget
#print axioms checkSharedDAGWithCost_cost_le_budget
#print axioms checkSharedDAGWithCost_cost_ge_entries
#print axioms sharedDAGEntriesCostEnvelope_le_quadratic
#print axioms checkSharedDAGWithCost_cost_le_quadratic
#print axioms checkSharedDAGWithCost_cost_le_quadratic_totalBits
#print axioms checkSharedDAGWithCost_cost_le_quadratic_totalBits_unconditionally
