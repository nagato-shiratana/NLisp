import NLisp.ProofSharing.CertificateSize

open NLisp.CMacroCopy NLisp.ProofSharing

private def smallSharedDAG : SharedDAGCertificate :=
  ⟨[.refl (.atom ⟨"x", none, 1⟩), .trans 0 0]⟩

private def oneTree : NLisp.CMacroCopy.Tree := .atom ⟨"x", none, 1⟩
private def oneReflTreeCertificate : NLisp.ExpansionCertificate.Certificate :=
  .refl oneTree
private def oneReflSharedDAG : SharedDAGCertificate := ⟨[.refl oneTree]⟩
private def utf8Tree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"λ", none, 7⟩]
private def utf8SharedDAG : SharedDAGCertificate := ⟨[
  .refl utf8Tree,
  .macroStep 2 4 0 1 (.list [.atom ⟨"m", some 0, 3⟩]) utf8Tree
    (.list [.atom ⟨"z", some 1, 10⟩]),
  .congList [utf8Tree] [] 1,
  .trans 1 2]⟩

example : sharedDAGBits utf8SharedDAG = 198 := by decide

example (certificate : SharedDAGCertificate) :
    certificate.entries.length ≤ sharedDAGBits certificate :=
  sharedDAGEntriesLength_le_bits certificate

example : 2 ≤ sharedDAGBits smallSharedDAG := by
  exact sharedDAGEntriesLength_le_bits smallSharedDAG

/-- With no repeated structure, the shared format's list header and terminator
make even a single reflexive proof larger than its legacy tree encoding. -/
example :
    NLisp.CertificateSize.certificateBits oneReflTreeCertificate <
      sharedDAGBitsWithInterface oneReflSharedDAG 0 := by
  exact sharedDAG_reflexivity_bits_gt_tree oneTree

example (tree : NLisp.CMacroCopy.Tree) (interfaceBits : Nat) :
    NLisp.CertificateSize.certificateBits (.refl tree) <
      sharedDAGBitsWithInterface ⟨[.refl tree]⟩ interfaceBits :=
  sharedDAG_reflexivity_with_interface_bits_gt_tree tree interfaceBits

example (certificate : SharedDAGCertificate) (interfaceBits treeBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeBits) :
    sharedDAGBitsWithInterface certificate interfaceBits < treeBits ↔
      interfaceBits < treeBits - sharedDAGBits certificate :=
  sharedDAGBitsWithInterface_lt_tree_iff certificate interfaceBits treeBits baseLe

example (certificate : SharedDAGCertificate) (interfaceBits treeBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeBits)
    (overhead : treeBits - sharedDAGBits certificate ≤ interfaceBits) :
    treeBits ≤ sharedDAGBitsWithInterface certificate interfaceBits :=
  sharedDAGBitsWithInterface_ge_tree_of_overhead
    certificate interfaceBits treeBits baseLe overhead

#print axioms sharedDAGEntryBits_positive
#print axioms sharedDAGEntriesLength_le_bits
#print axioms sharedDAGBitsWithInterface_lt_tree_iff
#print axioms sharedDAGBitsWithInterface_ge_tree_of_overhead
#print axioms sharedDAG_reflexivity_bits_gt_tree
#print axioms sharedDAG_reflexivity_with_interface_bits_gt_tree
