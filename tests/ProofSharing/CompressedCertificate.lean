import NLisp.ProofSharing.CompressedCertificate

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ProofSharing

private noncomputable def leaf : Tree := .atom ⟨"x", none, 4⟩
private noncomputable def body (code : BindingCode) : DerivationTemplate :=
  .refl (abstractTree code leaf)
private noncomputable def single (code : BindingCode) : ExactDAGCertificate :=
  ⟨[.template (body code)]⟩

example (code : BindingCode) : checkTemplate [] code (body code) = true := by
  simp [body, checkTemplate, checkTemplateDirect]

example (code : BindingCode) : checkExactDAG [] code (single code) = true := by
  simp [checkExactDAG, verifyExactDAGAux, single, body,
    checkTemplate, checkTemplateDirect]

example (code : BindingCode) :
    checkExactDAG [] code ⟨[.reuse 0]⟩ = false := by
  unfold checkExactDAG
  simp only [verifyExactDAGAux]
  change (match ([] : List (VerifiedTemplate [] code)).get? 0 with
    | none => false
    | some _ => true) = false
  rw [List.get?_nil]

example (code : BindingCode)
    (checked : checkTemplate [] code (body code) = true) :
    verifyExactDAGAux [] code
        [.template (body code), .reuse 0] [] none =
      some ([⟨body code, checked⟩, ⟨body code, checked⟩], some ⟨body code, checked⟩) := by
  simp only [verifyExactDAGAux, checked, if_pos]
  let entry : VerifiedTemplate [] code := ⟨body code, checked⟩
  change (match ([entry] : List (VerifiedTemplate [] code)).get? 0 with
    | none => none
    | some verified => some ([entry, verified], some verified)) =
      some ([entry, entry], some entry)
  rw [List.get?_cons_zero]

example (code : BindingCode) (certificate : ExactDAGCertificate)
    (accepted : checkExactDAG [] code certificate = true) :
    ∃ verified,
      ∃ root,
        verifyExactDAGAux [] code certificate.nodes [] none =
            some (verified, some root) ∧
        Expands (instantiateRuleEnvironment code [])
          (templateSource code root.1) (templateTarget code root.1) :=
  checkExactDAG_sound [] code certificate accepted

example (code : BindingCode) (certificate : ExactDAGCertificate)
    (accepted : checkExactDAG [] code certificate = true) :
    ∃ treeCertificate,
      unfoldCertificate [] code certificate = some treeCertificate ∧
      NLisp.ExpansionCertificate.check (instantiateRuleEnvironment code [])
        treeCertificate = true :=
  unfoldCertificate_sound [] code certificate accepted

#print axioms checkExactDAG_sound
#print axioms unfoldCertificate_sound
#print axioms checkExactDAG_iff_unfolded
#print axioms checkTemplate_sound
#print axioms checkTemplate
#print axioms verifyExactDAGAux
#print axioms checkExactDAG
