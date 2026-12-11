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

end NLisp.ProofSharing
