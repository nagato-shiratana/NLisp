import NLisp.ProofSharing.SharedDAG
import NLisp.CertificateSize

/-! # Encoded size for shared-DAG certificates

This is the first bit-size model for `SharedDAGCertificate`. It includes
entry tags, all tree/list payloads, all macro counters, and every reference
index using the repository's self-delimiting natural and tree encodings.
It does not yet count interfaces or instantiation maps, which are absent from
the current exact-environment DAG format.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy

private theorem treeBits_positive (tree : Tree) :
    0 < NLisp.CertificateSize.treeBits tree := by
  have nodesPositive : 0 < NLisp.CMacroCopy.treeNodeCount tree := by
    cases tree <;> simp [NLisp.CMacroCopy.treeNodeCount]
  have sizeBound := NLisp.CertificateSize.treeNodeCount_le_treeBits tree
  omega

noncomputable def sharedDAGEntryBits : SharedDAGEntry → Nat
  | .refl tree => 1 + NLisp.CertificateSize.treeBits tree
  | .macroStep origin fuel fresh final rule input output =>
      1 + NLisp.CertificateSize.naturalBits origin +
        NLisp.CertificateSize.naturalBits fuel +
        NLisp.CertificateSize.naturalBits fresh +
        NLisp.CertificateSize.naturalBits final +
        NLisp.CertificateSize.treeBits rule +
        NLisp.CertificateSize.treeBits input +
        NLisp.CertificateSize.treeBits output
  | .congList pre suffix childIndex =>
      1 + NLisp.CertificateSize.treeListBits pre +
        NLisp.CertificateSize.treeListBits suffix +
        NLisp.CertificateSize.naturalBits childIndex
  | .trans firstIndex secondIndex =>
      1 + NLisp.CertificateSize.naturalBits firstIndex +
        NLisp.CertificateSize.naturalBits secondIndex

noncomputable def sharedDAGBits (certificate : SharedDAGCertificate) : Nat :=
  NLisp.CertificateSize.naturalBits certificate.entries.length +
    certificate.entries.foldr
      (fun entry rest => sharedDAGEntryBits entry + rest) 1

theorem sharedDAGEntryBits_positive (entry : SharedDAGEntry) :
    0 < sharedDAGEntryBits entry := by
  cases entry with
  | refl tree =>
      have positive := treeBits_positive tree
      simp only [sharedDAGEntryBits]
      omega
  | macroStep origin fuel fresh final rule input output =>
      simp only [sharedDAGEntryBits]
      have originPositive := NLisp.CertificateSize.naturalBits_positive origin
      have fuelPositive := NLisp.CertificateSize.naturalBits_positive fuel
      have freshPositive := NLisp.CertificateSize.naturalBits_positive fresh
      have finalPositive := NLisp.CertificateSize.naturalBits_positive final
      omega
  | congList pre suffix childIndex =>
      simp only [sharedDAGEntryBits]
      have indexPositive := NLisp.CertificateSize.naturalBits_positive childIndex
      omega
  | trans firstIndex secondIndex =>
      simp only [sharedDAGEntryBits]
      have firstPositive := NLisp.CertificateSize.naturalBits_positive firstIndex
      have secondPositive := NLisp.CertificateSize.naturalBits_positive secondIndex
      omega

private theorem sharedDAGEntriesLength_le_fold (entries : List SharedDAGEntry) :
    entries.length ≤ entries.foldr
      (fun entry rest => sharedDAGEntryBits entry + rest) 1 := by
  induction entries with
  | nil => simp
  | cons head tail ih =>
      simp only [List.length_cons, List.foldr]
      have headPositive := sharedDAGEntryBits_positive head
      omega

theorem sharedDAGEntriesLength_le_bits (certificate : SharedDAGCertificate) :
    certificate.entries.length ≤ sharedDAGBits certificate := by
  have structural := sharedDAGEntriesLength_le_fold certificate.entries
  unfold sharedDAGBits
  omega

/-- Parametric total size when a shared expansion is accompanied by an
interface encoding. The current certificate format does not yet serialize
such an interface, so callers must supply its measured encoded bit count. -/
noncomputable def sharedDAGBitsWithInterface
    (certificate : SharedDAGCertificate) (interfaceBits : Nat) : Nat :=
  sharedDAGBits certificate + interfaceBits

/-- Exact break-even condition for adding an interface encoding to a DAG
certificate whose base encoding is no larger than the tree certificate. -/
theorem sharedDAGBitsWithInterface_lt_tree_iff
    (certificate : SharedDAGCertificate) (interfaceBits treeCertificateBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeCertificateBits) :
    sharedDAGBitsWithInterface certificate interfaceBits < treeCertificateBits ↔
      interfaceBits < treeCertificateBits - sharedDAGBits certificate := by
  unfold sharedDAGBitsWithInterface
  omega

/-- If the encoded interface consumes at least the base certificate's size
savings, the interface-bearing shared certificate cannot be smaller. -/
theorem sharedDAGBitsWithInterface_ge_tree_of_overhead
    (certificate : SharedDAGCertificate) (interfaceBits treeCertificateBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeCertificateBits)
    (overhead : treeCertificateBits - sharedDAGBits certificate ≤ interfaceBits) :
    treeCertificateBits ≤ sharedDAGBitsWithInterface certificate interfaceBits := by
  unfold sharedDAGBitsWithInterface
  omega

/-- A singleton reflexivity table contains the same tree payload as the
legacy reflexivity certificate plus a DAG table header and terminator, so
proof sharing increases the encoded size when there is no repeated structure.
-/
theorem sharedDAG_reflexivity_bits_gt_tree (tree : Tree) :
    NLisp.CertificateSize.certificateBits (.refl tree) <
      sharedDAGBits ⟨[.refl tree]⟩ := by
  have headerPositive := NLisp.CertificateSize.naturalBits_positive 1
  simp [NLisp.CertificateSize.certificateBits, sharedDAGBits,
    sharedDAGEntryBits]
  omega

/-- Adding an interface encoding cannot make the no-sharing singleton case
smaller; it only increases the DAG representation cost. -/
theorem sharedDAG_reflexivity_with_interface_bits_gt_tree
    (tree : Tree) (interfaceBits : Nat) :
    NLisp.CertificateSize.certificateBits (.refl tree) <
      sharedDAGBitsWithInterface ⟨[.refl tree]⟩ interfaceBits := by
  have base := sharedDAG_reflexivity_bits_gt_tree tree
  unfold sharedDAGBitsWithInterface
  omega

end NLisp.ProofSharing
