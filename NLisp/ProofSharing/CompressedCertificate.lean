import NLisp.ProofSharing.DerivationTemplate

/-! # Exact-sharing DAG certificates

This is the baseline DAG layer: a reference reuses a previously checked
template under the same rule environment and binding code. The representation
does not yet instantiate one body under a different environment; that remains
the proposed interface-transport layer.
-/

namespace NLisp.ProofSharing

open NLisp.CExpansion

inductive ExactDAGNode where
  | template (body : DerivationTemplate)
  | reuse (previousIndex : Nat)
  deriving Repr

abbrev VerifiedTemplate (rules : List (Nat × AbstractTree)) (code : BindingCode) :=
  { body : DerivationTemplate // checkTemplate rules code body = true }

/-- Process nodes left-to-right. `reuse i` can only see an entry already in
`verifiedPrefix`; a missing, current, or forward index returns `none`. -/
noncomputable def verifyExactDAGAux (rules : List (Nat × AbstractTree)) (code : BindingCode) :
    (nodes : List ExactDAGNode) →
    List (VerifiedTemplate rules code) → Option (VerifiedTemplate rules code) →
    Option (List (VerifiedTemplate rules code) × Option (VerifiedTemplate rules code)) :=
  fun nodes =>
    List.rec
      (motive := fun _ => List (VerifiedTemplate rules code) →
        Option (VerifiedTemplate rules code) →
        Option (List (VerifiedTemplate rules code) × Option (VerifiedTemplate rules code)))
      (fun verifiedPrefix root => some (verifiedPrefix, root))
      (fun node _ recurse verifiedPrefix _root =>
        match node with
        | .template body =>
            if accepted : checkTemplate rules code body = true then
              let verified : VerifiedTemplate rules code := ⟨body, accepted⟩
              recurse (verifiedPrefix ++ [verified]) (some verified)
            else none
        | .reuse previousIndex =>
            match verifiedPrefix[previousIndex]? with
            | none => none
            | some verified => recurse (verifiedPrefix ++ [verified]) (some verified))
      nodes

structure ExactDAGCertificate where
  nodes : List ExactDAGNode

noncomputable def checkExactDAG (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (certificate : ExactDAGCertificate) : Bool :=
  match verifyExactDAGAux rules code certificate.nodes [] none with
  | some (_, some _) => true
  | _ => false

/-- Semantic unfolding selects the last verified entry as the DAG root and
reconstructs its existing tree certificate. This function is for semantics
and correspondence proofs; the checker above never calls it. -/
noncomputable def unfoldCertificate (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (certificate : ExactDAGCertificate) : Option NLisp.ExpansionCertificate.Certificate :=
  match verifyExactDAGAux rules code certificate.nodes [] none with
  | some (_, some root) => some (instantiateDerivation code root.1)
  | _ => none

theorem checkExactDAG_sound (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (certificate : ExactDAGCertificate) (accepted :
      checkExactDAG rules code certificate = true) :
    ∃ verified : List (VerifiedTemplate rules code),
      ∃ root : VerifiedTemplate rules code,
        verifyExactDAGAux rules code certificate.nodes [] none = some (verified, some root) ∧
        Expands (instantiateRuleEnvironment code rules)
          (templateSource code root.1) (templateTarget code root.1) := by
  unfold checkExactDAG at accepted
  cases result : verifyExactDAGAux rules code certificate.nodes [] none with
  | none => simp [result] at accepted
  | some output =>
      cases output with
      | mk verified root =>
        cases root with
        | none => simp [result] at accepted
        | some root =>
          have rootValid := checkTemplate_sound rules code root.1 root.2
          exact ⟨verified, root, rfl, rootValid⟩

theorem unfoldCertificate_sound (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (certificate : ExactDAGCertificate) (accepted :
      checkExactDAG rules code certificate = true) :
    ∃ treeCertificate,
      unfoldCertificate rules code certificate = some treeCertificate ∧
      NLisp.ExpansionCertificate.check (instantiateRuleEnvironment code rules)
        treeCertificate = true := by
  obtain ⟨verified, root, run, _⟩ := checkExactDAG_sound rules code certificate accepted
  refine ⟨instantiateDerivation code root.1, ?_, ?_⟩
  · simp [unfoldCertificate, run]
  · have checkedDirect : checkTemplateDirect rules code root.1 = true := by
      simpa [checkTemplate] using root.2
    rw [checkTemplateDirect_eq_treeChecker] at checkedDirect
    exact checkedDirect

theorem unfoldCertificate_complete (rules : List (Nat × AbstractTree)) (code : BindingCode)
    (certificate : ExactDAGCertificate) (treeCertificate :
      NLisp.ExpansionCertificate.Certificate)
    (unfolded : unfoldCertificate rules code certificate = some treeCertificate) :
    checkExactDAG rules code certificate = true := by
  unfold unfoldCertificate at unfolded
  unfold checkExactDAG
  cases run : verifyExactDAGAux rules code certificate.nodes [] none with
  | none => simp [run] at unfolded
  | some output =>
      cases output with
      | mk verified root =>
        cases root with
        | none => simp [run] at unfolded
        | some root => simp [run] at unfolded ⊢

theorem checkExactDAG_iff_unfolded (rules : List (Nat × AbstractTree))
    (code : BindingCode) (certificate : ExactDAGCertificate) :
    checkExactDAG rules code certificate = true ↔
      ∃ treeCertificate,
        unfoldCertificate rules code certificate = some treeCertificate ∧
        NLisp.ExpansionCertificate.check (instantiateRuleEnvironment code rules)
          treeCertificate = true := by
  constructor
  · exact unfoldCertificate_sound rules code certificate
  · rintro ⟨treeCertificate, unfolded, _⟩
    exact unfoldCertificate_complete rules code certificate treeCertificate unfolded

end NLisp.ProofSharing
