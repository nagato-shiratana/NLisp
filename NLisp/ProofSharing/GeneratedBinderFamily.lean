import NLisp.ProofSharing.TerminatingFamily

/-! # A terminating branch with relative fresh binders

This finite witness instantiates the binder-sensitive case missing from the
all-inert family in `TerminatingFamily`.  One macro call produces two calls
to the same lower-level rule.  Expanding those calls at successive fresh
counters produces identical binding structure with distinct generated IDs.
The current concrete-endpoint DAG checker must store two leaf steps; a
relative-binder template would be needed to share the leaf derivation itself.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ExpansionCertificate

private def binderHead0 : Atom := ⟨"bind0", none, 100⟩
private def binderHead1 : Atom := ⟨"bind1", none, 101⟩

def generatedBinderCall0 : Tree :=
  .list [.atom {binderHead0 with origin := some 0}]
def generatedBinderCall1 : Tree :=
  .list [.atom {binderHead1 with origin := some 0}]

private def generatedBinderCallTemplate0 : Tree := .list [.atom binderHead0]
private def generatedBinderCallTemplate1 : Tree := .list [.atom binderHead1]

private def generatedLambdaTemplate : Tree :=
  .list [.atom ⟨"lambda", none, 2⟩,
    .list [.list [.atom ⟨"x", none, 3⟩, .atom ⟨"Int", none, 4⟩]],
    .atom ⟨"Int", none, 5⟩, .atom ⟨"x", none, 3⟩]

private def generatedBinderRule0 : Tree :=
  .list [.list [.atom binderHead0], .atom binderHead0, .atom binderHead0,
    generatedLambdaTemplate]

private def generatedBinderRule1 : Tree :=
  .list [.list [.atom binderHead1], .atom binderHead1, .atom binderHead1,
    .list [generatedBinderCallTemplate0, generatedBinderCallTemplate0]]

def generatedBinderRules : List (Nat × Tree) :=
  [(0, generatedBinderRule0), (0, generatedBinderRule1)]

def generatedLambda (token : Nat) : Tree :=
  .list [.atom ⟨"lambda", none, 2⟩,
    .list [.list [.atom ⟨(if token = 5 then "#%nlisp1" else "#%nlisp2"), none, token⟩,
      .atom ⟨"Int", none, 4⟩]],
    .atom ⟨"Int", none, 5⟩,
    .atom ⟨(if token = 5 then "#%nlisp1" else "#%nlisp2"), none, token⟩]

def generatedBinderBranchTarget : Tree :=
  .list [generatedLambda 5, generatedLambda 8]

/-- Canonicalize the generated binder and its bound reference in this lambda
shape. This exposes the common subderivation shape; it is not itself a
proof-sharing checker. -/
def abstractGeneratedLambda : Tree → Tree
  | .list [.atom head, .list [.list [.atom binder, type]], result, .atom reference] =>
      .list [.atom head,
        .list [.list [.atom {binder with name := "#%generated", token := 0}, type]],
        result, .atom {reference with name := "#%generated", token := 0}]
  | tree => tree

def generatedBinderBranchDAG : SharedDAGCertificate :=
  ⟨[.macroStep 0 8 0 0 generatedBinderRule1 generatedBinderCall1
      (.list [generatedBinderCall0, generatedBinderCall0]),
    .macroStep 0 8 0 1 generatedBinderRule0 generatedBinderCall0 (generatedLambda 5),
    .congList [] [generatedBinderCall0] 1,
    .macroStep 0 8 1 2 generatedBinderRule0 generatedBinderCall0 (generatedLambda 8),
    .congList [generatedLambda 5] [] 3,
    .trans 0 2,
    .trans 5 4]⟩

theorem generatedBinderRule1_step_accepted :
    ExpansionCertificate.checkStep generatedBinderRules 0 8 0 0
      generatedBinderRule1 generatedBinderCall1
      (.list [generatedBinderCall0, generatedBinderCall0]) = true := by
  decide

theorem generatedBinderRule0_first_step_accepted :
    ExpansionCertificate.checkStep generatedBinderRules 0 8 0 1
      generatedBinderRule0 generatedBinderCall0 (generatedLambda 5) = true := by
  decide

theorem generatedBinderRule0_second_step_accepted :
    ExpansionCertificate.checkStep generatedBinderRules 0 8 1 2
      generatedBinderRule0 generatedBinderCall0 (generatedLambda 8) = true := by
  decide

private theorem accepted_macro_expands
    (origin fuel fresh final : Nat) (rule input output : Tree)
    (accepted : ExpansionCertificate.checkStep generatedBinderRules origin fuel
      fresh final rule input output = true) :
    Expands generatedBinderRules input output := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  exact .macroStep origin fuel fresh final rule input template output holes
    member matched copied

theorem generatedBinderBranch_expands :
    Expands generatedBinderRules generatedBinderCall1 generatedBinderBranchTarget := by
  have branch := accepted_macro_expands 0 8 0 0 generatedBinderRule1
    generatedBinderCall1 (.list [generatedBinderCall0, generatedBinderCall0])
    generatedBinderRule1_step_accepted
  have left := accepted_macro_expands 0 8 0 1 generatedBinderRule0
    generatedBinderCall0 (generatedLambda 5)
    generatedBinderRule0_first_step_accepted
  have right := accepted_macro_expands 0 8 1 2 generatedBinderRule0
    generatedBinderCall0 (generatedLambda 8)
    generatedBinderRule0_second_step_accepted
  exact .trans branch (.cons left (.cons right (.refl (.list []))))

theorem generatedBinderBranchDAG_accepted :
    checkSharedDAG generatedBinderRules generatedBinderBranchDAG = true := by
  decide

theorem generatedBinderBranchDAG_unfolds_to_accepted_tree_certificate :
    ∃ certificate,
      unfoldSharedDAGCertificate generatedBinderBranchDAG = some certificate ∧
      ExpansionCertificate.check generatedBinderRules certificate = true := by
  obtain ⟨_, _, certificate, _verified, unfolded, _source, _target, accepted⟩ :=
    checkSharedDAG_unfolded_legacy_check generatedBinderRules generatedBinderBranchDAG
      generatedBinderBranchDAG_accepted
  exact ⟨certificate, unfolded, accepted⟩

theorem generatedBinder_branch_ids_are_distinct :
    (5 : Nat) ≠ 8 ∧ 5 = 3 * 1 + 2 ∧ 8 = 3 * 2 + 2 := by omega

theorem generatedBinder_outputs_have_same_abstract_shape :
    abstractGeneratedLambda (generatedLambda 5) =
      abstractGeneratedLambda (generatedLambda 8) := by
  decide

/-- The repeated child calls share their rule/template and abstract shape, but
the C copier instantiates them at consecutive freshness counters.  This
theorem records the different concrete results that a reusable summary must
transport between. -/
theorem generatedBinder_repeated_call_has_two_concretizations :
    generatedBinderRules = [(0, generatedBinderRule0), (0, generatedBinderRule1)] ∧
    generatedBinderCall0 = generatedBinderCall0 ∧
    generatedLambda 5 ≠ generatedLambda 8 ∧
    ExpansionCertificate.checkStep generatedBinderRules 0 8 0 1
      generatedBinderRule0 generatedBinderCall0 (generatedLambda 5) = true ∧
    ExpansionCertificate.checkStep generatedBinderRules 0 8 1 2
      generatedBinderRule0 generatedBinderCall0 (generatedLambda 8) = true := by
  refine ⟨rfl, rfl, ?_, generatedBinderRule0_first_step_accepted,
    generatedBinderRule0_second_step_accepted⟩
  intro h
  simp [generatedLambda] at h

end NLisp.ProofSharing
