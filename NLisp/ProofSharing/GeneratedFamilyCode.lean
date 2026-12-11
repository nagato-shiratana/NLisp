import NLisp.ProofSharing.ParametricGeneratedBinderFamily
import NLisp.CertificateSize

/-! # Compressed code for the terminating generated-binder family

This certificate stores only the family depth and fresh base. The rule set is
still an explicit input to the checker and is charged equally to both the
compressed and expanded representations. -/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.ExpansionCertificate

structure GeneratedFamilyCode where
  depth : Nat
  fresh : Nat
  deriving Repr

noncomputable def checkGeneratedFamilyCode
    (rules : List (Nat × Tree)) (code : GeneratedFamilyCode) : Bool :=
  decide (rules = generatedRulesThrough code.depth) &&
    generatedFamilyRowsAccepted code.depth code.fresh code.depth

theorem checkGeneratedFamilyCode_canonical (depth fresh : Nat) :
    checkGeneratedFamilyCode (generatedRulesThrough depth) ⟨depth, fresh⟩ = true := by
  simp [checkGeneratedFamilyCode,
    generatedFamilyRowsAccepted_canonical depth fresh depth (Nat.le_refl depth)]

theorem checkGeneratedFamilyCode_sound (rules : List (Nat × Tree))
    (code : GeneratedFamilyCode)
    (accepted : checkGeneratedFamilyCode rules code = true) :
    ∃ certificate,
      ExpansionCertificate.source certificate = generatedLevelCall code.depth ∧
      ExpansionCertificate.target certificate =
        generatedExpansionTree code.depth code.fresh ∧
      ExpansionCertificate.check rules certificate = true := by
  unfold checkGeneratedFamilyCode at accepted
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
  let certificate := generatedExpansionTreeCertificate
    code.depth code.depth code.fresh
  have endpoints := generatedExpansionTreeCertificate_endpoints
    code.depth code.depth code.fresh
  refine ⟨certificate, endpoints.1, endpoints.2, ?_⟩
  rw [accepted.1]
  exact generatedExpansionTreeCertificate_accepted_of_rows
    code.depth code.depth code.fresh code.fresh (Nat.le_refl code.depth) accepted.2

/-- Prefix-coded payload length for the family-specific proof request. The
rule environment is accounted separately by `generatedFamilyRequestBits`. -/
def generatedFamilyCodeBits (code : GeneratedFamilyCode) : Nat :=
  1 + NLisp.CertificateSize.naturalBits code.depth +
    NLisp.CertificateSize.naturalBits code.fresh

noncomputable def generatedFamilyRequestBits
    (rules : List (Nat × Tree)) (code : GeneratedFamilyCode) : Nat :=
  NLisp.CertificateSize.rulesBits rules + generatedFamilyCodeBits code

noncomputable def expandedFamilyRequestBits
    (rules : List (Nat × Tree)) (certificate : Certificate) : Nat :=
  NLisp.CertificateSize.rulesBits rules +
    NLisp.CertificateSize.certificateBits certificate

theorem naturalBits_le_linear_bound (value : Nat) :
    NLisp.CertificateSize.naturalBits value ≤ 2 * value + 3 := by
  rw [NLisp.CertificateSize.naturalBits]
  have logarithm := Nat.log2_le_self (value + 1)
  omega

theorem generatedFamilyCodeBits_zeroFresh_le_linear (depth : Nat) :
    generatedFamilyCodeBits ⟨depth, 0⟩ ≤ 2 * depth + 5 := by
  have depthBound := naturalBits_le_linear_bound depth
  have zeroBits : NLisp.CertificateSize.naturalBits 0 = 1 := by
    decide
  change 1 + NLisp.CertificateSize.naturalBits depth +
      NLisp.CertificateSize.naturalBits 0 ≤ 2 * depth + 5
  rw [zeroBits]
  omega

private theorem generatedFamily_linear_lt_treeNodes (depth : Nat)
    (positive : 2 ≤ depth) : 2 * depth + 5 < 6 * 2 ^ depth - 5 := by
  cases depth with
  | zero => omega
  | succ depth =>
      cases depth with
      | zero => omega
      | succ level =>
          have growth : ∀ level : Nat, 2 * (level + 2) + 5 <
              6 * 2 ^ (level + 2) - 5 := by
            intro level
            induction level with
            | zero => decide
            | succ level ih =>
                simp only [Nat.pow_succ] at *
                omega
          exact growth level

/-- The family-specific code is exponentially smaller than the unfolded tree
certificate payload for all positive depths, even after charging the same
rule environment to both sides. -/
theorem generatedFamilyCode_compresses_zeroFresh
    (rules : List (Nat × Tree)) (depth : Nat) (positive : 2 ≤ depth)
    (rulesAreFamily : rules = generatedRulesThrough depth) :
    generatedFamilyRequestBits rules ⟨depth, 0⟩ <
      expandedFamilyRequestBits rules
        (generatedExpansionTreeCertificate depth depth 0) := by
  have compactBound := generatedFamilyCodeBits_zeroFresh_le_linear depth
  have strictNodes := generatedFamily_linear_lt_treeNodes depth positive
  have treeNodes := generatedExpansionTreeCertificate_nodeCount depth depth 0
  have treeBits := NLisp.CertificateSize.certificateNodeCount_le_bits
    (generatedExpansionTreeCertificate depth depth 0)
  unfold generatedFamilyRequestBits expandedFamilyRequestBits
  rw [rulesAreFamily]
  simp only [generatedFamilyCodeBits] at compactBound ⊢
  rw [treeNodes] at treeBits
  omega

end NLisp.ProofSharing
