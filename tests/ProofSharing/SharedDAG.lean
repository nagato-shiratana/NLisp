import NLisp.ProofSharing.SharedDAG

open NLisp.CMacroCopy NLisp.ProofSharing

private def sharedIdentity : SharedDAGCertificate :=
  ⟨[.refl (.atom ⟨"x", none, 4⟩), .trans 0 0]⟩

private def sharedIdentityTree : Tree := .atom ⟨"x", none, 4⟩

example : unfoldSharedDAGCertificate sharedIdentity =
    some (.trans (.refl sharedIdentityTree) (.refl sharedIdentityTree)) := by
  rfl

example : NLisp.ExpansionCertificate.check []
    (.trans (.refl sharedIdentityTree) (.refl sharedIdentityTree)) = true := by
  simp [NLisp.ExpansionCertificate.check, NLisp.ExpansionCertificate.source,
    NLisp.ExpansionCertificate.target]

example : (unfoldSharedDAGCertificate sharedIdentity).map
    (NLisp.ExpansionCertificate.check []) = some true := by
  rfl

example : (unfoldSharedDAGAux sharedIdentity.entries [] none).map
    (fun result => result.1.length) = some 2 := by
  rfl

example : checkSharedDAG [] sharedIdentity = true := by
  rfl

example : checkedSharedDAGEndpoints [] sharedIdentity =
    some (sharedIdentityTree, sharedIdentityTree) := by
  rfl

example : checkSharedDAG [] sharedIdentity = true ∧
    NLisp.CExpansion.Expands [] sharedIdentityTree sharedIdentityTree :=
  checkedSharedDAGEndpoints_sound [] sharedIdentity
    sharedIdentityTree sharedIdentityTree (by rfl)

example : checkSharedDAG [] ⟨[.trans 0 0]⟩ = false := by
  rfl

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∃ summary verifiedPrefix,
      verifySharedDAGAux rules certificate.entries [] none =
        some (verifiedPrefix, some summary) ∧
      NLisp.CExpansion.Expands rules summary.source summary.target :=
  checkSharedDAG_sound rules certificate accepted

example : checkSharedDAG [] sharedIdentity = true ↔
    ∃ treeCertificate,
      chooseTreeCertificateWitness [] sharedIdentity = some treeCertificate ∧
      NLisp.ExpansionCertificate.check [] treeCertificate = true :=
  checkSharedDAG_iff_treeCertificateWitness [] sharedIdentity

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∃ summary verifiedPrefix treeCertificate,
      verifySharedDAGAux rules certificate.entries [] none =
        some (verifiedPrefix, some summary) ∧
      chooseTreeCertificateWitness rules certificate = some treeCertificate ∧
      NLisp.ExpansionCertificate.source treeCertificate = summary.source ∧
      NLisp.ExpansionCertificate.target treeCertificate = summary.target ∧
      NLisp.ExpansionCertificate.check rules treeCertificate = true :=
  chooseTreeCertificateWitness_sound rules certificate accepted

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∃ summaryPrefix summary treeCertificate,
      verifySharedDAGAux rules certificate.entries [] none =
        some (summaryPrefix, some summary) ∧
      unfoldSharedDAGCertificate certificate = some treeCertificate ∧
      NLisp.ExpansionCertificate.source treeCertificate = summary.source ∧
      NLisp.ExpansionCertificate.target treeCertificate = summary.target ∧
      NLisp.ExpansionCertificate.check rules treeCertificate = true :=
  checkSharedDAG_unfolded_legacy_check rules certificate accepted

example (rules : List (Nat × Tree)) (entries suffix : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules)) :
    verifySharedDAGAux rules (entries ++ suffix) verifiedPrefix root =
      match verifySharedDAGAux rules entries verifiedPrefix root with
      | none => none
      | some (newPrefix, newRoot) =>
          verifySharedDAGAux rules suffix newPrefix newRoot :=
  verifySharedDAGAux_append rules entries suffix verifiedPrefix root

#print axioms checkSharedDAG_sound
#print axioms checkedSharedDAGEndpoints_sound
#print axioms checkSharedDAG_iff_treeCertificateWitness
#print axioms chooseTreeCertificateWitness_sound
#print axioms unfoldSharedDAGAux_length
#print axioms unfoldSharedDAGAux_append
#print axioms verifySharedDAGAux_append
#print axioms verifyEntry_unfold_matches
#print axioms verifyUnfoldAux_matches
#print axioms checkSharedDAG_unfolded_legacy_check
