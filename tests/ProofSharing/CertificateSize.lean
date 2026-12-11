import NLisp.ProofSharing.CertificateSize

open NLisp.CMacroCopy NLisp.ProofSharing

private def smallSharedDAG : SharedDAGCertificate :=
  ⟨[.refl (.atom ⟨"x", none, 1⟩), .trans 0 0]⟩

example (certificate : SharedDAGCertificate) :
    certificate.entries.length ≤ sharedDAGBits certificate :=
  sharedDAGEntriesLength_le_bits certificate

example : 2 ≤ sharedDAGBits smallSharedDAG := by
  exact sharedDAGEntriesLength_le_bits smallSharedDAG

#print axioms sharedDAGEntryBits_positive
#print axioms sharedDAGEntriesLength_le_bits
