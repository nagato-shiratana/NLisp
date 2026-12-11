import NLisp.ExpansionCertificate

/-! # Direct proof-sharing DAG over finite expansion derivations

Unlike `ExactDAGCertificate`, entries here can refer to earlier derivations
from `trans` and `congList`. The verifier stores only endpoint trees and an
`Expands` proof for each checked summary; it never builds a nested tree
certificate while checking references.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ExpansionCertificate

inductive SharedDAGEntry where
  | refl (tree : Tree)
  | macroStep (origin fuel fresh final : Nat) (rule input output : Tree)
  | congList (pre suffix : List Tree) (childIndex : Nat)
  | trans (firstIndex secondIndex : Nat)
  deriving Repr

structure SharedDAGCertificate where
  entries : List SharedDAGEntry

/- Freshness is checked over every macro-step row in the table. This can be
stronger than checking only rows reachable from the last entry, but it keeps
the interval inventory local to the transmitted DAG and cannot omit a step
used by the verified root. -/
def SharedDAGEntry.freshInterval? : SharedDAGEntry → Option (Nat × Nat)
  | .macroStep _ _ fresh final _ _ _ => some (fresh, final)
  | _ => none

def SharedDAGCertificate.freshIntervals (certificate : SharedDAGCertificate) :
    List (Nat × Nat) :=
  certificate.entries.filterMap SharedDAGEntry.freshInterval?

def checkSharedDAGFresh (certificate : SharedDAGCertificate) : Bool :=
  NLisp.CExpansion.disjointIntervals certificate.freshIntervals

theorem checkSharedDAGFresh_iff (certificate : SharedDAGCertificate) :
    checkSharedDAGFresh certificate = true ↔
      NLisp.CExpansion.disjointIntervals certificate.freshIntervals = true := Iff.rfl


/-- A checked summary carries exactly the semantic boundary and its proof.
The proof is erased by Lean's executable checker. -/
structure VerifiedSummary (rules : List (Nat × Tree)) where
  source : Tree
  target : Tree
  expands : Expands rules source target
  treeCertificateExists : ∃ certificate,
    ExpansionCertificate.source certificate = source ∧
    ExpansionCertificate.target certificate = target ∧
    ExpansionCertificate.check rules certificate = true

def SummaryMatchesCertificate (rules : List (Nat × Tree))
    (summary : VerifiedSummary rules) (certificate : Certificate) : Prop :=
  ExpansionCertificate.source certificate = summary.source ∧
  ExpansionCertificate.target certificate = summary.target ∧
  ExpansionCertificate.check rules certificate = true

inductive SummaryListMatches (rules : List (Nat × Tree)) :
    List (VerifiedSummary rules) → List Certificate → Prop where
  | nil : SummaryListMatches rules [] []
  | cons {summary : VerifiedSummary rules} {certificate : Certificate}
      {summaries : List (VerifiedSummary rules)} {certificates : List Certificate}
      (head : SummaryMatchesCertificate rules summary certificate)
      (tail : SummaryListMatches rules summaries certificates) :
      SummaryListMatches rules (summary :: summaries) (certificate :: certificates)

theorem SummaryListMatches_append_singleton {rules : List (Nat × Tree)}
    {summaries : List (VerifiedSummary rules)} {certificates : List Certificate}
    (paired : SummaryListMatches rules summaries certificates)
    {summary : VerifiedSummary rules} {certificate : Certificate}
    (last : SummaryMatchesCertificate rules summary certificate) :
    SummaryListMatches rules (summaries ++ [summary]) (certificates ++ [certificate]) := by
  induction paired generalizing summary certificate with
  | nil => simpa using SummaryListMatches.cons last SummaryListMatches.nil
  | cons head tail ih =>
      simpa [List.cons_append] using SummaryListMatches.cons head (ih last)

private theorem summaryListMatches_get {rules : List (Nat × Tree)}
    {summaries : List (VerifiedSummary rules)} {certificates : List Certificate}
    (paired : SummaryListMatches rules summaries certificates) (index : Nat)
    {summary : VerifiedSummary rules} (found : summaries.get? index = some summary) :
    ∃ certificate, certificates.get? index = some certificate ∧
      SummaryMatchesCertificate rules summary certificate := by
  induction summaries generalizing certificates index with
  | nil =>
      cases paired
      rw [List.get?_nil] at found
      cases found
  | cons headSummary summaries ih =>
      cases paired with
      | cons headRelation tailRelation =>
          cases index with
          | zero =>
              rw [List.get?_cons_zero] at found
              have same : headSummary = summary := Option.some.inj found
              cases same
              exact ⟨_, by simp, headRelation⟩
          | succ index =>
              rw [List.get?_cons_succ] at found
              obtain ⟨counterpart, counterpartFound, relates⟩ :=
                summaryListMatches_get tailRelation index found
              exact ⟨counterpart, by simpa using counterpartFound, relates⟩

def macroStepSummary (rules : List (Nat × Tree))
    (origin fuel fresh final : Nat) (rule input output : Tree)
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true) : VerifiedSummary rules := by
  exact ⟨input, output, by
    obtain ⟨holes, template, member, matched, copied⟩ :=
      ExpansionCertificate.checkStep_sound accepted
    exact Expands.macroStep origin fuel fresh final rule input template output holes
      member matched copied,
    ⟨.macroStep origin fuel fresh final rule input output, rfl, rfl, by
      simpa [ExpansionCertificate.check] using accepted⟩⟩

private theorem expands_list_context {rules : List (Nat × Tree)}
    {before after : Tree} (child : Expands rules before after)
    (pre suffix : List Tree) :
    Expands rules (.list (pre ++ before :: suffix))
      (.list (pre ++ after :: suffix)) := by
  induction pre with
  | nil =>
      simpa using (Expands.cons child (.refl (.list suffix)))
  | cons head tail ih =>
      simpa [List.cons_append] using (Expands.cons (.refl head) ih)

noncomputable def transSummary {rules : List (Nat × Tree)}
    (first second : VerifiedSummary rules)
    (joined : first.target = second.source) : VerifiedSummary rules := by
  refine ⟨first.source, second.target,
    .trans first.expands (joined ▸ second.expands), ?_⟩
  rcases first.treeCertificateExists with
    ⟨firstCertificate, firstSource, firstTarget, firstAccepted⟩
  rcases second.treeCertificateExists with
    ⟨secondCertificate, secondSource, secondTarget, secondAccepted⟩
  have certificatesJoin :
      ExpansionCertificate.target firstCertificate =
        ExpansionCertificate.source secondCertificate := by
    rw [firstTarget, secondSource]
    exact joined
  exact ⟨.trans firstCertificate secondCertificate, firstSource, secondTarget,
    ExpansionCertificate.check_trans firstAccepted secondAccepted certificatesJoin⟩

/-- Verify one entry against the already-checked prefix. -/
noncomputable def verifySharedDAGEntry (rules : List (Nat × Tree))
    (entry : SharedDAGEntry) (verifiedPrefix : List (VerifiedSummary rules)) :
    Option (VerifiedSummary rules) :=
  match entry with
  | .refl tree =>
      some ⟨tree, tree, .refl tree,
        ⟨.refl tree, rfl, rfl, by simp [ExpansionCertificate.check]⟩⟩
  | .macroStep origin fuel fresh final rule input output =>
      if accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
          rule input output = true then
        some (macroStepSummary rules origin fuel fresh final rule input output accepted)
      else none
  | .congList pre suffix childIndex =>
      match verifiedPrefix.get? childIndex with
      | none => none
      | some child =>
          some ⟨.list (pre ++ child.source :: suffix),
            .list (pre ++ child.target :: suffix),
            expands_list_context child.expands pre suffix,
            by
              rcases child.treeCertificateExists with
                ⟨treeCertificate, sourceEq, targetEq, treeAccepted⟩
              refine ⟨.congList pre suffix treeCertificate, ?_, ?_, ?_⟩
              · simpa [ExpansionCertificate.source, sourceEq]
              · simpa [ExpansionCertificate.target, targetEq]
              · exact ExpansionCertificate.check_congList treeAccepted⟩
  | .trans firstIndex secondIndex =>
      match verifiedPrefix.get? firstIndex with
      | none => none
      | some first =>
          match verifiedPrefix.get? secondIndex with
          | none => none
          | some second =>
              if joined : first.target = second.source then
                some (transSummary first second joined)
              else none

theorem verifySharedDAGEntry_trans {rules : List (Nat × Tree)}
    (verifiedPrefix : List (VerifiedSummary rules)) (firstIndex secondIndex : Nat)
    (first second : VerifiedSummary rules)
    (firstFound : verifiedPrefix.get? firstIndex = some first)
    (secondFound : verifiedPrefix.get? secondIndex = some second)
    (joined : first.target = second.source) :
    verifySharedDAGEntry rules (.trans firstIndex secondIndex) verifiedPrefix =
      some (transSummary first second joined) := by
  simp [verifySharedDAGEntry, firstFound, secondFound, joined]

/-- Structural traversal of the entry list. References can select only
summaries in the already-verified prefix. -/
noncomputable def verifySharedDAGAux (rules : List (Nat × Tree)) :
    (entries : List SharedDAGEntry) →
    List (VerifiedSummary rules) → Option (VerifiedSummary rules) →
    Option (List (VerifiedSummary rules) × Option (VerifiedSummary rules))
  | [], verifiedPrefix, root => some (verifiedPrefix, root)
  | entry :: rest, verifiedPrefix, _root =>
      match verifySharedDAGEntry rules entry verifiedPrefix with
      | none => none
      | some summary =>
          verifySharedDAGAux rules rest (verifiedPrefix ++ [summary]) (some summary)

/-- Direct checking composes over concatenated tables by carrying forward
the verified prefix and current root. -/
theorem verifySharedDAGAux_append (rules : List (Nat × Tree))
    (entries suffix : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules)) :
    verifySharedDAGAux rules (entries ++ suffix) verifiedPrefix root =
      match verifySharedDAGAux rules entries verifiedPrefix root with
      | none => none
      | some (newPrefix, newRoot) =>
          verifySharedDAGAux rules suffix newPrefix newRoot := by
  induction entries generalizing verifiedPrefix root with
  | nil => simp [verifySharedDAGAux]
  | cons entry rest ih =>
      simp only [List.cons_append, verifySharedDAGAux]
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked]
      | some summary =>
          simp only [checked]
          exact ih (verifiedPrefix ++ [summary]) (some summary)

/-- A successful nonempty traversal always leaves its final verified summary
as the last item in the extended prefix. This lets generated tables safely
refer to their preceding root by `entries.length - 1`. -/
theorem verifySharedDAGAux_success_root_last (rules : List (Nat × Tree))
    (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules))
    (finalRoot : Option (VerifiedSummary rules))
    (accepted : verifySharedDAGAux rules entries verifiedPrefix root =
      some (finalPrefix, finalRoot))
    (nonempty : entries ≠ []) :
    finalRoot = finalPrefix.get? (finalPrefix.length - 1) := by
  induction entries generalizing verifiedPrefix root finalPrefix finalRoot with
  | nil => contradiction
  | cons entry rest ih =>
      change (match verifySharedDAGEntry rules entry verifiedPrefix with
        | none => none
        | some summary => verifySharedDAGAux rules rest
            (verifiedPrefix ++ [summary]) (some summary)) = _ at accepted
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at accepted
      | some summary =>
          simp only [checked] at accepted
          cases rest with
          | nil =>
              simp only [verifySharedDAGAux] at accepted
              cases accepted
              simp
          | cons next tail =>
              exact ih (verifiedPrefix ++ [summary]) (some summary)
                finalPrefix finalRoot accepted (by simp)

/-- A successful table traversal adds exactly one verified summary per row. -/
theorem verifySharedDAGAux_success_prefix_length (rules : List (Nat × Tree))
    (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules))
    (finalRoot : Option (VerifiedSummary rules))
    (accepted : verifySharedDAGAux rules entries verifiedPrefix root =
      some (finalPrefix, finalRoot)) :
    finalPrefix.length = verifiedPrefix.length + entries.length := by
  induction entries generalizing verifiedPrefix root finalPrefix finalRoot with
  | nil =>
      simp only [verifySharedDAGAux] at accepted
      cases accepted
      simp
  | cons entry rest ih =>
      change (match verifySharedDAGEntry rules entry verifiedPrefix with
        | none => none
        | some summary => verifySharedDAGAux rules rest
            (verifiedPrefix ++ [summary]) (some summary)) = _ at accepted
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at accepted
      | some summary =>
          simp only [checked] at accepted
          have tailLength := ih (verifiedPrefix ++ [summary]) (some summary)
            finalPrefix finalRoot accepted
          simp only [List.length_append, List.length_cons, List.length_nil] at tailLength
          simp only [List.length_cons]
          omega

/-- Append a checked macro row and a checked composition row to a verified
prefix. This isolates the operational unfolding used by trace generation. -/
theorem verifySharedDAGAux_append_two (rules : List (Nat × Tree))
    (entries : List SharedDAGEntry)
    (initialPrefix : List (VerifiedSummary rules))
    (initialRoot : Option (VerifiedSummary rules))
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : VerifiedSummary rules)
    (stepEntry compositionEntry : SharedDAGEntry)
    (stepSummary compositionSummary : VerifiedSummary rules)
    (prefixAccepted : verifySharedDAGAux rules entries initialPrefix initialRoot =
      some (verifiedPrefix, some root))
    (stepAccepted : verifySharedDAGEntry rules stepEntry verifiedPrefix =
      some stepSummary)
    (compositionAccepted : verifySharedDAGEntry rules compositionEntry
      (verifiedPrefix ++ [stepSummary]) = some compositionSummary) :
    verifySharedDAGAux rules (entries ++ [stepEntry, compositionEntry])
      initialPrefix initialRoot =
        some (verifiedPrefix ++ [stepSummary, compositionSummary],
          some compositionSummary) := by
  rw [verifySharedDAGAux_append, prefixAccepted]
  simp [verifySharedDAGAux, stepAccepted, compositionAccepted]

theorem getElem?_append_singleton_last {α : Type} (xs : List α) (item : α) :
    (xs ++ [item])[xs.length]? = some item := by
  have inBounds : xs.length < (xs ++ [item]).length := by simp
  change (if h : xs.length < (xs ++ [item]).length then
    some ((xs ++ [item]).get ⟨xs.length, h⟩) else none) = some item
  split
  · rw [List.get_append_right]
    · simp
    · omega
    · simp
  · omega

/-- Deterministic expansion of one entry using only the already-expanded
certificate prefix. -/
def unfoldSharedDAGEntry (entry : SharedDAGEntry)
    (certificatePrefix : List Certificate) : Option Certificate :=
  match entry with
  | .refl tree => some (.refl tree)
  | .macroStep origin fuel fresh final rule input output =>
      some (.macroStep origin fuel fresh final rule input output)
  | .congList pre suffix childIndex =>
      (certificatePrefix.get? childIndex).map (.congList pre suffix)
  | .trans firstIndex secondIndex => do
      let first ← certificatePrefix.get? firstIndex
      let second ← certificatePrefix.get? secondIndex
      pure (.trans first second)

/-- One-entry correspondence: if the direct verifier accepts an entry and
the two prior prefixes agree entry-by-entry, its structural unfolding is a
legacy-accepted certificate with the same boundary. -/
theorem verifyEntry_unfold_matches {rules : List (Nat × Tree)}
    (entry : SharedDAGEntry)
    (summaryPrefix : List (VerifiedSummary rules))
    (certificatePrefix : List Certificate)
    (prefixMatches : SummaryListMatches rules summaryPrefix certificatePrefix)
    (summary : VerifiedSummary rules)
    (verified : verifySharedDAGEntry rules entry summaryPrefix = some summary) :
    ∃ certificate,
      unfoldSharedDAGEntry entry certificatePrefix = some certificate ∧
      SummaryMatchesCertificate rules summary certificate := by
  cases entry with
  | refl tree =>
      simp only [verifySharedDAGEntry] at verified
      have summaryEq := Option.some.inj verified
      subst summary
      exact ⟨.refl tree, by simp [unfoldSharedDAGEntry],
        ⟨rfl, rfl, by simp [ExpansionCertificate.check]⟩⟩
  | macroStep origin fuel fresh final rule input output =>
      simp only [verifySharedDAGEntry] at verified
      split at verified
      · have summaryEq := Option.some.inj verified
        subst summary
        exact ⟨.macroStep origin fuel fresh final rule input output,
          by simp [unfoldSharedDAGEntry],
          ⟨rfl, rfl, by simpa [ExpansionCertificate.check] using ‹_›⟩⟩
      · cases verified
  | congList pre suffix childIndex =>
      simp only [verifySharedDAGEntry] at verified
      cases found : summaryPrefix.get? childIndex with
      | none => simp [found] at verified
      | some child =>
          simp only [found] at verified
          have summaryEq := Option.some.inj verified
          subst summary
          obtain ⟨childCertificate, childFound, childMatches⟩ :=
            summaryListMatches_get prefixMatches childIndex found
          refine ⟨.congList pre suffix childCertificate, ?_, ?_⟩
          · simp [unfoldSharedDAGEntry, childFound]
          · rcases childMatches with ⟨sourceEq, targetEq, accepted⟩
            constructor
            · simp [ExpansionCertificate.source, sourceEq]
            constructor
            · simp [ExpansionCertificate.target, targetEq]
            · exact ExpansionCertificate.check_congList accepted
  | trans firstIndex secondIndex =>
      simp only [verifySharedDAGEntry] at verified
      cases firstFound : summaryPrefix.get? firstIndex with
      | none => simp [firstFound] at verified
      | some first =>
        cases secondFound : summaryPrefix.get? secondIndex with
        | none => simp [firstFound, secondFound] at verified
        | some second =>
          simp only [firstFound, secondFound] at verified
          split at verified
          · rename_i joined
            have summaryEq := Option.some.inj verified
            subst summary
            obtain ⟨firstCertificate, firstCertFound, firstMatches⟩ :=
              summaryListMatches_get prefixMatches firstIndex firstFound
            obtain ⟨secondCertificate, secondCertFound, secondMatches⟩ :=
              summaryListMatches_get prefixMatches secondIndex secondFound
            rcases firstMatches with ⟨firstSource, firstTarget, firstAccepted⟩
            rcases secondMatches with ⟨secondSource, secondTarget, secondAccepted⟩
            have certificatesJoin :
                ExpansionCertificate.target firstCertificate =
                  ExpansionCertificate.source secondCertificate := by
              rw [firstTarget, secondSource]
              exact joined
            refine ⟨.trans firstCertificate secondCertificate, ?_, ?_⟩
            · simp [unfoldSharedDAGEntry, firstCertFound, secondCertFound]
            · exact ⟨firstSource, secondTarget,
                ExpansionCertificate.check_trans firstAccepted secondAccepted
                  certificatesJoin⟩
          · cases verified

/-- Deterministic structural expansion for semantic use. References are
resolved from the already-expanded certificate prefix. Unlike the direct
checker, this function builds the (potentially much larger) tree certificate.
It does not repeat rule checks or endpoint checks. -/
def unfoldSharedDAGAux : List SharedDAGEntry →
    List Certificate → Option Certificate →
    Option (List Certificate × Option Certificate)
  | [], certificatePrefix, root => some (certificatePrefix, root)
  | entry :: rest, certificatePrefix, _root =>
      match unfoldSharedDAGEntry entry certificatePrefix with
      | none => none
      | some certificate =>
          unfoldSharedDAGAux rest (certificatePrefix ++ [certificate])
            (some certificate)

inductive SummaryOptionMatches (rules : List (Nat × Tree)) :
    Option (VerifiedSummary rules) → Option Certificate → Prop where
  | none : SummaryOptionMatches rules none none
  | some {summary : VerifiedSummary rules} {certificate : Certificate}
      (boundary : SummaryMatchesCertificate rules summary certificate) :
      SummaryOptionMatches rules (some summary) (some certificate)

/-- The direct checker and structural unfolding remain synchronized across
every successfully processed prefix. This theorem carries explicit evidence
that each generated summary agrees with the structurally unfolded certificate.
-/
theorem verifyUnfoldAux_matches {rules : List (Nat × Tree)}
    (entries : List SharedDAGEntry)
    (summaryPrefix : List (VerifiedSummary rules))
    (certificatePrefix : List Certificate)
    (summaryRoot : Option (VerifiedSummary rules))
    (certificateRoot : Option Certificate)
    (prefixMatches : SummaryListMatches rules summaryPrefix certificatePrefix)
    (rootMatches : SummaryOptionMatches rules summaryRoot certificateRoot)
    (output : List (VerifiedSummary rules) × Option (VerifiedSummary rules))
    (verified : verifySharedDAGAux rules entries summaryPrefix summaryRoot = some output) :
    ∃ unfoldedOutput,
      unfoldSharedDAGAux entries certificatePrefix certificateRoot = some unfoldedOutput ∧
      SummaryListMatches rules output.1 unfoldedOutput.1 ∧
      SummaryOptionMatches rules output.2 unfoldedOutput.2 := by
  induction entries generalizing summaryPrefix certificatePrefix summaryRoot
      certificateRoot output with
  | nil =>
      simp only [verifySharedDAGAux] at verified
      cases verified
      exact ⟨(certificatePrefix, certificateRoot), by simp [unfoldSharedDAGAux],
        prefixMatches, rootMatches⟩
  | cons entry rest ih =>
      simp only [verifySharedDAGAux] at verified
      cases entryResult : verifySharedDAGEntry rules entry summaryPrefix with
      | none => simp [entryResult] at verified
      | some summary =>
          obtain ⟨certificate, unfoldedEntry, entryMatches⟩ :=
            verifyEntry_unfold_matches entry summaryPrefix certificatePrefix
              prefixMatches summary entryResult
          have nextVerified :
              verifySharedDAGAux rules rest (summaryPrefix ++ [summary]) (some summary) =
                some output := by simpa [entryResult] using verified
          obtain ⟨unfoldedOutput, nextUnfolded, nextPrefixMatches, nextRootMatches⟩ :=
            ih (summaryPrefix ++ [summary]) (certificatePrefix ++ [certificate])
              (some summary) (some certificate)
              (SummaryListMatches_append_singleton prefixMatches entryMatches)
              (SummaryOptionMatches.some entryMatches) output nextVerified
          refine ⟨unfoldedOutput, ?_, nextPrefixMatches, nextRootMatches⟩
          simp only [unfoldSharedDAGAux, unfoldedEntry]
          exact nextUnfolded

/-- Full tree-certificate unfolding, intended for semantics and comparison
tests only. Direct verification uses `verifySharedDAGAux` instead. -/
def unfoldSharedDAGCertificate (certificate : SharedDAGCertificate) :
    Option Certificate :=
  match unfoldSharedDAGAux certificate.entries [] none with
  | some (_, some root) => some root
  | _ => none

/-- Structural unfolding composes over concatenated entry tables: process the
first table, then continue from its expanded certificate prefix and root. -/
theorem unfoldSharedDAGAux_append (entries suffix : List SharedDAGEntry)
    (certificatePrefix : List Certificate) (root : Option Certificate) :
    unfoldSharedDAGAux (entries ++ suffix) certificatePrefix root =
      match unfoldSharedDAGAux entries certificatePrefix root with
      | none => none
      | some (expandedPrefix, expandedRoot) =>
          unfoldSharedDAGAux suffix expandedPrefix expandedRoot := by
  induction entries generalizing certificatePrefix root with
  | nil => simp [unfoldSharedDAGAux]
  | cons entry rest ih =>
      cases entry with
      | refl tree =>
          simp only [List.cons_append, unfoldSharedDAGAux, unfoldSharedDAGEntry]
          exact ih (certificatePrefix ++ [.refl tree]) (some (.refl tree))
      | macroStep origin fuel fresh final rule input output =>
          simp only [List.cons_append, unfoldSharedDAGAux, unfoldSharedDAGEntry]
          exact ih
            (certificatePrefix ++ [.macroStep origin fuel fresh final rule input output])
            (some (.macroStep origin fuel fresh final rule input output))
      | congList pre suffix childIndex =>
          simp only [List.cons_append, unfoldSharedDAGAux, unfoldSharedDAGEntry]
          cases certificatePrefix.get? childIndex with
          | none => rfl
          | some child =>
              exact ih (certificatePrefix ++ [.congList pre suffix child])
                (some (.congList pre suffix child))
      | trans firstIndex secondIndex =>
          simp only [List.cons_append, unfoldSharedDAGAux, unfoldSharedDAGEntry]
          cases certificatePrefix.get? firstIndex with
          | none => rfl
          | some first =>
              cases certificatePrefix.get? secondIndex with
              | none => rfl
              | some second =>
                  exact ih (certificatePrefix ++ [.trans first second])
                    (some (.trans first second))

/-- Every successful structural unfolding appends exactly one tree
certificate node for each DAG entry. This is independent of checker
acceptance; references may duplicate earlier unfolded subtrees. -/
theorem unfoldSharedDAGAux_length (entries : List SharedDAGEntry)
    (certificatePrefix : List Certificate) (root : Option Certificate)
    (expanded : List Certificate) (expandedRoot : Option Certificate)
    (unfolded : unfoldSharedDAGAux entries certificatePrefix root =
      some (expanded, expandedRoot)) :
    expanded.length = certificatePrefix.length + entries.length := by
  induction entries generalizing certificatePrefix root with
  | nil =>
      simp [unfoldSharedDAGAux] at unfolded
      simp_all
  | cons entry rest ih =>
      cases entry with
      | refl tree =>
          simp only [unfoldSharedDAGAux, unfoldSharedDAGEntry] at unfolded
          have lengthRest := ih (certificatePrefix ++ [.refl tree])
            (some (.refl tree)) unfolded
          simp only [List.length_append, List.length_cons, List.length_nil] at lengthRest ⊢
          omega
      | macroStep origin fuel fresh final rule input output =>
          simp only [unfoldSharedDAGAux, unfoldSharedDAGEntry] at unfolded
          have lengthRest := ih
            (certificatePrefix ++ [.macroStep origin fuel fresh final rule input output])
            (some (.macroStep origin fuel fresh final rule input output)) unfolded
          simp only [List.length_append, List.length_cons, List.length_nil] at lengthRest ⊢
          omega
      | congList pre suffix childIndex =>
          simp only [unfoldSharedDAGAux, unfoldSharedDAGEntry] at unfolded
          cases found : certificatePrefix.get? childIndex with
          | none => simp [found] at unfolded
          | some child =>
              have lengthRest := ih
                (certificatePrefix ++ [.congList pre suffix child])
                (some (.congList pre suffix child)) (by simpa [found] using unfolded)
              simp only [List.length_append, List.length_cons, List.length_nil] at lengthRest ⊢
              omega
      | trans firstIndex secondIndex =>
          simp only [unfoldSharedDAGAux, unfoldSharedDAGEntry] at unfolded
          cases firstFound : certificatePrefix.get? firstIndex with
          | none => simp [firstFound] at unfolded
          | some first =>
              cases secondFound : certificatePrefix.get? secondIndex with
              | none => simp [firstFound, secondFound] at unfolded
              | some second =>
                  have lengthRest := ih
                    (certificatePrefix ++ [.trans first second])
                    (some (.trans first second))
                    (by simpa [firstFound, secondFound] using unfolded)
                  simp only [List.length_append, List.length_cons, List.length_nil] at lengthRest ⊢
                  omega

noncomputable def checkSharedDAG (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) : Bool :=
  match verifySharedDAGAux rules certificate.entries [] none with
  | some (_, some _) => true
  | _ => false

/-- Return the verified root boundary without constructing an unfolded tree
certificate. This is the endpoint projection needed by certificate producers
that connect a shared table to an external source/result claim. -/
noncomputable def checkedSharedDAGEndpoints (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) : Option (Tree × Tree) :=
  match verifySharedDAGAux rules certificate.entries [] none with
  | some (_, some summary) => some (summary.source, summary.target)
  | _ => none

/-- A reported root boundary comes from an accepted direct checker run and
denotes a finite `Expands` derivation. The proof uses the verified summary
already produced by the checker; it does not invoke the structural unfolder. -/
theorem checkedSharedDAGEndpoints_sound (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) (source target : Tree)
    (accepted : checkedSharedDAGEndpoints rules certificate = some (source, target)) :
    checkSharedDAG rules certificate = true ∧ Expands rules source target := by
  unfold checkedSharedDAGEndpoints at accepted
  cases run : verifySharedDAGAux rules certificate.entries [] none with
  | none => simp [run] at accepted
  | some result =>
      cases result with
      | mk verifiedPrefix root =>
          cases root with
          | none => simp [run] at accepted
          | some summary =>
              simp only [run, Option.some.injEq, Prod.mk.injEq] at accepted
              rcases accepted with ⟨sourceEq, targetEq⟩
              constructor
              · simp [checkSharedDAG, run]
              · simpa [sourceEq, targetEq] using summary.expands

/-- Accepted direct DAGs structurally unfold to legacy-accepted tree
certificates with exactly the root summary endpoints. This uses the
deterministic table traversal, not the noncomputable witness selector. -/
theorem checkSharedDAG_unfolded_legacy_check (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∃ summaryPrefix summary treeCertificate,
      verifySharedDAGAux rules certificate.entries [] none =
        some (summaryPrefix, some summary) ∧
      unfoldSharedDAGCertificate certificate = some treeCertificate ∧
      ExpansionCertificate.source treeCertificate = summary.source ∧
      ExpansionCertificate.target treeCertificate = summary.target ∧
      ExpansionCertificate.check rules treeCertificate = true := by
  unfold checkSharedDAG at accepted
  cases checked : verifySharedDAGAux rules certificate.entries [] none with
  | none => simp [checked] at accepted
  | some result =>
      cases result with
      | mk summaryPrefix root =>
          cases root with
          | none => simp [checked] at accepted
          | some summary =>
              have directRun : verifySharedDAGAux rules certificate.entries [] none =
                  some (summaryPrefix, some summary) := checked
              obtain ⟨unfolded, unfoldedRun, _prefixMatches, rootMatches⟩ :=
                verifyUnfoldAux_matches certificate.entries [] [] none none
                  SummaryListMatches.nil SummaryOptionMatches.none
                  (summaryPrefix, some summary) directRun
              generalize rootEq : unfolded.2 = unfoldedRoot at rootMatches
              cases unfoldedRoot with
              | none => cases rootMatches
              | some treeCertificate =>
                  cases rootMatches with
                  | some boundary =>
                      rcases boundary with ⟨sourceEq, targetEq, treeAccepted⟩
                      refine ⟨summaryPrefix, summary, treeCertificate, rfl, ?_,
                        sourceEq, targetEq, treeAccepted⟩
                      cases unfolded with
                      | mk expandedPrefix expandedRoot =>
                          simp only [Prod.snd] at rootEq
                          subst expandedRoot
                          simp [unfoldSharedDAGCertificate, unfoldedRun]

/-- Select an existing tree-certificate witness with the same endpoints as a
checked root. This is a noncomputable witness selector, not a structural
unfolder of the DAG entries. The direct checker never calls it. -/
noncomputable def chooseTreeCertificateWitness (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) : Option Certificate :=
  match verifySharedDAGAux rules certificate.entries [] none with
  | some (_, some root) => some (Classical.choose root.treeCertificateExists)
  | _ => none

theorem checkSharedDAG_sound (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∃ summary,
      ∃ verifiedPrefix,
        verifySharedDAGAux rules certificate.entries [] none =
          some (verifiedPrefix, some summary) ∧
        Expands rules summary.source summary.target := by
  unfold checkSharedDAG at accepted
  cases result : verifySharedDAGAux rules certificate.entries [] none with
  | none => simp [result] at accepted
  | some output =>
      cases output with
      | mk verifiedPrefix root =>
        cases root with
        | none => simp [result] at accepted
        | some summary =>
          exact ⟨summary, verifiedPrefix, rfl, summary.expands⟩

theorem chooseTreeCertificateWitness_sound (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate)
    (accepted : checkSharedDAG rules certificate = true) :
    ∃ summary verifiedPrefix treeCertificate,
      verifySharedDAGAux rules certificate.entries [] none =
        some (verifiedPrefix, some summary) ∧
      chooseTreeCertificateWitness rules certificate = some treeCertificate ∧
      ExpansionCertificate.source treeCertificate = summary.source ∧
      ExpansionCertificate.target treeCertificate = summary.target ∧
      ExpansionCertificate.check rules treeCertificate = true := by
  obtain ⟨summary, verifiedPrefix, run, _expands⟩ :=
    checkSharedDAG_sound rules certificate accepted
  obtain ⟨sourceEq, targetEq, treeAccepted⟩ :=
    Classical.choose_spec summary.treeCertificateExists
  exact ⟨summary, verifiedPrefix, Classical.choose summary.treeCertificateExists,
    run, by simp [chooseTreeCertificateWitness, run], sourceEq, targetEq, treeAccepted⟩

theorem chooseTreeCertificateWitness_complete (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) (treeCertificate : Certificate)
    (chosen : chooseTreeCertificateWitness rules certificate = some treeCertificate) :
    checkSharedDAG rules certificate = true := by
  unfold chooseTreeCertificateWitness at chosen
  unfold checkSharedDAG
  cases run : verifySharedDAGAux rules certificate.entries [] none with
  | none => simp [run] at chosen
  | some output =>
      cases output with
      | mk verifiedPrefix root =>
        cases root with
        | none => simp [run] at chosen
        | some root => simp [run] at chosen ⊢

theorem checkSharedDAG_iff_treeCertificateWitness (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) :
    checkSharedDAG rules certificate = true ↔
      ∃ treeCertificate,
        chooseTreeCertificateWitness rules certificate = some treeCertificate ∧
        ExpansionCertificate.check rules treeCertificate = true := by
  constructor
  · intro accepted
    obtain ⟨_summary, _verifiedPrefix, treeCertificate, _run, chosen,
      _sourceEq, _targetEq, treeAccepted⟩ :=
      chooseTreeCertificateWitness_sound rules certificate accepted
    exact ⟨treeCertificate, chosen, treeAccepted⟩
  · rintro ⟨treeCertificate, chosen, _treeAccepted⟩
    exact chooseTreeCertificateWitness_complete rules certificate treeCertificate chosen

end NLisp.ProofSharing
