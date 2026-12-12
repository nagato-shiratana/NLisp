import NLisp.ProofSharing.CertificateSize

/-! # Costed traversal for the current exact-environment shared DAG

This cost semantics counts entry traversal, list-index scans, the existing
macro-match/membership cost, endpoint-tree comparisons, and the syntax payload
construction represented by the checker summaries. It does not yet charge the
internal work of `copyWithMacros`; the existing `checkStepWithMatchCost` has
the same documented limitation. -/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ExpansionCertificate

def listLookupWithCost {α : Type} (items : List α) (index : Nat) :
    Option α × Nat :=
  (items.get? index, min (index + 1) items.length)

/-- Maximum encoded endpoint size retained by the already checked prefix. -/
noncomputable def verifiedSummaryEndpointBits {rules : List (Nat × Tree)}
    (summary : VerifiedSummary rules) : Nat :=
  max (NLisp.CertificateSize.treeBits summary.source)
    (NLisp.CertificateSize.treeBits summary.target)

noncomputable def verifiedPrefixEndpointBits {rules : List (Nat × Tree)} :
    List (VerifiedSummary rules) → Nat
  | [] => 0
  | summary :: tail =>
      max (verifiedSummaryEndpointBits summary) (verifiedPrefixEndpointBits tail)

/-- Node-count counterpart used to bound how far concrete endpoints can grow
while the direct checker constructs summaries. -/
noncomputable def verifiedSummaryEndpointNodes {rules : List (Nat × Tree)}
    (summary : VerifiedSummary rules) : Nat :=
  max (treeNodeCount summary.source) (treeNodeCount summary.target)

noncomputable def verifiedPrefixEndpointNodes {rules : List (Nat × Tree)} :
    List (VerifiedSummary rules) → Nat
  | [] => 0
  | summary :: tail =>
      max (verifiedSummaryEndpointNodes summary) (verifiedPrefixEndpointNodes tail)

theorem verifiedPrefixEndpointNodes_append_singleton
    {rules : List (Nat × Tree)} (summaries : List (VerifiedSummary rules))
    (summary : VerifiedSummary rules) :
    verifiedPrefixEndpointNodes (summaries ++ [summary]) =
      max (verifiedPrefixEndpointNodes summaries) (verifiedSummaryEndpointNodes summary) := by
  induction summaries with
  | nil => simp [verifiedPrefixEndpointNodes]
  | cons head tail ih =>
      simp [verifiedPrefixEndpointNodes, ih, Nat.max_assoc]

noncomputable def sharedDAGEntryEndpointPayloadNodes : SharedDAGEntry → Nat
  | .refl tree => treeNodeCount tree
  | .macroStep _ _ _ _ _ input output => treeNodeCount input + treeNodeCount output
  | .congList pre suffix _ =>
      1 + treeListNodeCount pre + treeListNodeCount suffix
  | .trans _ _ => 0

noncomputable def sharedDAGEntriesEndpointPayloadNodes : List SharedDAGEntry → Nat
  | [] => 0
  | entry :: tail =>
      sharedDAGEntryEndpointPayloadNodes entry + sharedDAGEntriesEndpointPayloadNodes tail

theorem sharedDAGEntryEndpointPayloadNodes_le_bits (entry : SharedDAGEntry) :
    sharedDAGEntryEndpointPayloadNodes entry ≤ sharedDAGEntryBits entry := by
  cases entry with
  | refl tree =>
      simp only [sharedDAGEntryEndpointPayloadNodes, sharedDAGEntryBits]
      have treeBound := NLisp.CertificateSize.treeNodeCount_le_treeBits tree
      omega
  | macroStep origin fuel fresh final rule input output =>
      simp only [sharedDAGEntryEndpointPayloadNodes, sharedDAGEntryBits]
      have inputBound := NLisp.CertificateSize.treeNodeCount_le_treeBits input
      have outputBound := NLisp.CertificateSize.treeNodeCount_le_treeBits output
      omega
  | congList pre suffix childIndex =>
      simp only [sharedDAGEntryEndpointPayloadNodes, sharedDAGEntryBits]
      have preBound := NLisp.CertificateSize.treeListNodeCount_le_treeListBits pre
      have suffixBound := NLisp.CertificateSize.treeListNodeCount_le_treeListBits suffix
      omega
  | trans firstIndex secondIndex =>
      simp only [sharedDAGEntryEndpointPayloadNodes, sharedDAGEntryBits]
      omega

theorem sharedDAGEntriesEndpointPayloadNodes_le_bits (entries : List SharedDAGEntry) :
    sharedDAGEntriesEndpointPayloadNodes entries ≤
      entries.foldr (fun entry rest => sharedDAGEntryBits entry + rest) 1 := by
  induction entries with
  | nil => simp [sharedDAGEntriesEndpointPayloadNodes]
  | cons entry tail ih =>
      simp only [sharedDAGEntriesEndpointPayloadNodes, List.length_cons, List.foldr]
      have entryBound := sharedDAGEntryEndpointPayloadNodes_le_bits entry
      omega

theorem verifiedPrefixEndpointNodes_append_singleton_le
    {rules : List (Nat × Tree)} (summaries : List (VerifiedSummary rules))
    (summary : VerifiedSummary rules) (payload : Nat)
    (summaryBound : verifiedSummaryEndpointNodes summary ≤
      verifiedPrefixEndpointNodes summaries + payload) :
    verifiedPrefixEndpointNodes (summaries ++ [summary]) ≤
      verifiedPrefixEndpointNodes summaries + payload := by
  rw [verifiedPrefixEndpointNodes_append_singleton]
  exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, summaryBound⟩

theorem verifiedPrefixEndpointNodes_le_append {rules : List (Nat × Tree)}
    (summaries added : List (VerifiedSummary rules)) :
    verifiedPrefixEndpointNodes summaries ≤
      verifiedPrefixEndpointNodes (summaries ++ added) := by
  induction added generalizing summaries with
  | nil => simp
  | cons head tail ih =>
      have oneStep : verifiedPrefixEndpointNodes summaries ≤
          verifiedPrefixEndpointNodes (summaries ++ [head]) := by
        rw [verifiedPrefixEndpointNodes_append_singleton]
        exact Nat.le_max_left _ _
      calc
        verifiedPrefixEndpointNodes summaries ≤
            verifiedPrefixEndpointNodes (summaries ++ [head]) := oneStep
        _ ≤ verifiedPrefixEndpointNodes ((summaries ++ [head]) ++ tail) :=
          ih (summaries ++ [head])
        _ = verifiedPrefixEndpointNodes (summaries ++ head :: tail) := by
          simp [List.append_assoc]

theorem verifiedPrefixEndpointBits_get_le {rules : List (Nat × Tree)}
    (summaries : List (VerifiedSummary rules)) (index : Nat)
    (summary : VerifiedSummary rules) (found : summaries.get? index = some summary) :
    verifiedSummaryEndpointBits summary ≤ verifiedPrefixEndpointBits summaries := by
  induction summaries generalizing index with
  | nil => cases index <;> cases found
  | cons head tail ih =>
      cases index with
      | zero =>
          rw [List.get?_cons_zero] at found
          have same : head = summary := Option.some.inj found
          subst summary
          exact Nat.le_max_left _ _
      | succ index =>
          rw [List.get?_cons_succ] at found
          exact Nat.le_trans (ih index found) (Nat.le_max_right _ _)

theorem verifiedPrefixEndpointNodes_get_le {rules : List (Nat × Tree)}
    (summaries : List (VerifiedSummary rules)) (index : Nat)
    (summary : VerifiedSummary rules) (found : summaries.get? index = some summary) :
    verifiedSummaryEndpointNodes summary ≤ verifiedPrefixEndpointNodes summaries := by
  induction summaries generalizing index with
  | nil => cases index <;> cases found
  | cons head tail ih =>
      cases index with
      | zero =>
          rw [List.get?_cons_zero] at found
          have same : head = summary := Option.some.inj found
          subst summary
          exact Nat.le_max_left _ _
      | succ index =>
          rw [List.get?_cons_succ] at found
          exact Nat.le_trans (ih index found) (Nat.le_max_right _ _)

theorem transEndpointComparison_le_prefixEndpointNodes
    (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    (match (listLookupWithCost verifiedPrefix firstIndex).1,
        (listLookupWithCost verifiedPrefix secondIndex).1 with
      | some first, some second =>
          (treeEqWithWorstCaseCost first.target second.source).2
      | _, _ => 0) ≤ verifiedPrefixEndpointNodes verifiedPrefix := by
  cases first : (listLookupWithCost verifiedPrefix firstIndex).1 with
  | none => simp [first]
  | some firstSummary =>
      cases second : (listLookupWithCost verifiedPrefix secondIndex).1 with
      | none => simp [first, second]
      | some secondSummary =>
          have firstFound : verifiedPrefix.get? firstIndex = some firstSummary := by
            simpa [listLookupWithCost] using first
          have firstBound := verifiedPrefixEndpointNodes_get_le
            verifiedPrefix firstIndex firstSummary firstFound
          simp only [first, second, treeEqWithWorstCaseCost_cost]
          exact Nat.le_trans (Nat.le_max_right _ _) firstBound

theorem listLookupWithCost_result {α : Type} (items : List α) (index : Nat) :
    (listLookupWithCost items index).1 = items.get? index := by
  rfl

theorem listLookupWithCost_le_length {α : Type} (items : List α) (index : Nat) :
    (listLookupWithCost items index).2 ≤ items.length := by
  exact Nat.min_le_right _ _

/-- Cost attributed to checking one DAG entry after the checker has the
already-verified summary prefix. A reference lookup is charged by the number
of list cells inspected. A transitivity check additionally charges the
worst-case structural comparison of the endpoint trees. -/
noncomputable def sharedDAGEntryCheckCost (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) : SharedDAGEntry → Nat
  | .refl tree => 1 + treeNodeCount tree
  | .macroStep origin fuel fresh final rule input output =>
      1 + (checkStepWithMatchCost rules origin fuel fresh final rule input output).2 +
        treeNodeCount rule + treeNodeCount input + treeNodeCount output
  | .congList pre suffix childIndex =>
      1 + (listLookupWithCost verifiedPrefix childIndex).2 +
        treeListNodeCount pre + treeListNodeCount suffix
  | .trans firstIndex secondIndex =>
      let (first, firstCost) := listLookupWithCost verifiedPrefix firstIndex
      let (second, secondCost) := listLookupWithCost verifiedPrefix secondIndex
      1 + firstCost + secondCost +
        match first, second with
        | some first, some second =>
            (treeEqWithWorstCaseCost first.target second.source).2
        | _, _ => 0

/-- A newly verified summary can only reuse an existing endpoint or add the
syntax nodes explicitly carried by its DAG row. -/
theorem verifySharedDAGEntry_endpointNodes_le (rules : List (Nat × Tree))
    (entry : SharedDAGEntry) (verifiedPrefix : List (VerifiedSummary rules))
    (summary : VerifiedSummary rules)
    (accepted : verifySharedDAGEntry rules entry verifiedPrefix = some summary) :
    verifiedSummaryEndpointNodes summary ≤
      verifiedPrefixEndpointNodes verifiedPrefix +
        sharedDAGEntryEndpointPayloadNodes entry := by
  cases entry with
  | refl tree =>
      simp only [verifySharedDAGEntry] at accepted
      have same := Option.some.inj accepted
      subst summary
      simp only [verifiedSummaryEndpointNodes, sharedDAGEntryEndpointPayloadNodes,
        Nat.max_self]
      exact Nat.le_add_left _ _
  | macroStep origin fuel fresh final rule input output =>
      simp only [verifySharedDAGEntry] at accepted
      split at accepted
      · have same := Option.some.inj accepted
        subst summary
        simp [macroStepSummary, verifiedSummaryEndpointNodes,
          sharedDAGEntryEndpointPayloadNodes]
        omega
      · cases accepted
  | congList pre suffix childIndex =>
      simp only [verifySharedDAGEntry] at accepted
      cases childFound : verifiedPrefix.get? childIndex with
      | none => simp [childFound] at accepted
      | some child =>
          simp only [childFound] at accepted
          have same := Option.some.inj accepted
          subst summary
          have childBound := verifiedPrefixEndpointNodes_get_le
            verifiedPrefix childIndex child childFound
          have sourceNodes :
              treeNodeCount (.list (pre ++ child.source :: suffix)) =
                treeListNodeCount pre + treeNodeCount child.source +
                  treeListNodeCount suffix + 1 := by
            calc
              treeNodeCount (.list (pre ++ child.source :: suffix)) =
                  treeListNodeCount (pre ++ child.source :: suffix) + 1 := rfl
              _ = treeListNodeCount pre + treeListNodeCount (child.source :: suffix) + 1 := by
                rw [treeListNodeCount_append]
              _ = treeListNodeCount pre + treeNodeCount child.source +
                    treeListNodeCount suffix + 1 := by
                change treeListNodeCount pre +
                  (treeNodeCount child.source + treeListNodeCount suffix) + 1 = _
                omega
          have targetNodes :
              treeNodeCount (.list (pre ++ child.target :: suffix)) =
                treeListNodeCount pre + treeNodeCount child.target +
                  treeListNodeCount suffix + 1 := by
            calc
              treeNodeCount (.list (pre ++ child.target :: suffix)) =
                  treeListNodeCount (pre ++ child.target :: suffix) + 1 := rfl
              _ = treeListNodeCount pre + treeListNodeCount (child.target :: suffix) + 1 := by
                rw [treeListNodeCount_append]
              _ = treeListNodeCount pre + treeNodeCount child.target +
                    treeListNodeCount suffix + 1 := by
                change treeListNodeCount pre +
                  (treeNodeCount child.target + treeListNodeCount suffix) + 1 = _
                omega
          simp only [verifiedSummaryEndpointNodes, sharedDAGEntryEndpointPayloadNodes,
            verifiedPrefixEndpointNodes]
          rw [sourceNodes, targetNodes]
          have sourceBound := Nat.le_trans (Nat.le_max_left _ _) childBound
          have targetBound := Nat.le_trans (Nat.le_max_right _ _) childBound
          omega
  | trans firstIndex secondIndex =>
      simp only [verifySharedDAGEntry] at accepted
      cases firstFound : verifiedPrefix.get? firstIndex with
      | none => simp [firstFound] at accepted
      | some first =>
        cases secondFound : verifiedPrefix.get? secondIndex with
        | none => simp [firstFound, secondFound] at accepted
        | some second =>
          simp only [firstFound, secondFound] at accepted
          split at accepted
          · have same := Option.some.inj accepted
            subst summary
            have firstBound := verifiedPrefixEndpointNodes_get_le
              verifiedPrefix firstIndex first firstFound
            have secondBound := verifiedPrefixEndpointNodes_get_le
              verifiedPrefix secondIndex second secondFound
            simp only [verifiedSummaryEndpointNodes, sharedDAGEntryEndpointPayloadNodes,
              verifiedPrefixEndpointNodes]
            simp only [transSummary]
            have sourceBound := Nat.le_trans (Nat.le_max_left _ _) firstBound
            have targetBound := Nat.le_trans (Nat.le_max_right _ _) secondBound
            omega
          · cases accepted

theorem sharedDAGEntryCheckCost_positive (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (entry : SharedDAGEntry) :
    0 < sharedDAGEntryCheckCost rules verifiedPrefix entry := by
  cases entry <;> simp [sharedDAGEntryCheckCost, listLookupWithCost] <;> omega

theorem sharedDAGEntryCheckCost_refl_le_bits (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (tree : Tree) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.refl tree) ≤
      sharedDAGEntryBits (.refl tree) := by
  simp only [sharedDAGEntryCheckCost, sharedDAGEntryBits]
  exact Nat.add_le_add_left
    (NLisp.CertificateSize.treeNodeCount_le_treeBits tree) 1

theorem sharedDAGEntryCheckCost_macroStep_le_bits (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (origin fuel fresh final : Nat)
    (rule input output : Tree) :
    sharedDAGEntryCheckCost rules verifiedPrefix
        (.macroStep origin fuel fresh final rule input output) ≤
      2 * sharedDAGEntryBits (.macroStep origin fuel fresh final rule input output) +
        rules.length := by
  have matchBound := checkStepWithMatchCost_cost_le rules origin fuel fresh final
    rule input output
  have ruleBound := NLisp.CertificateSize.treeNodeCount_le_treeBits rule
  have inputBound := NLisp.CertificateSize.treeNodeCount_le_treeBits input
  have outputBound := NLisp.CertificateSize.treeNodeCount_le_treeBits output
  have parameterBound :=
    NLisp.CertificateSize.matchRuleParameterCount_le_treeNodeCount rule
  have originBits := NLisp.CertificateSize.naturalBits_positive origin
  have fuelBits := NLisp.CertificateSize.naturalBits_positive fuel
  have freshBits := NLisp.CertificateSize.naturalBits_positive fresh
  have finalBits := NLisp.CertificateSize.naturalBits_positive final
  have measuredBound :
      sharedDAGEntryCheckCost rules verifiedPrefix
          (.macroStep origin fuel fresh final rule input output) ≤
        sharedDAGEntryBits (.macroStep origin fuel fresh final rule input output) +
          rules.length + matchRuleParameterCount rule := by
    change 1 + (checkStepWithMatchCost rules origin fuel fresh final rule input output).2 +
        treeNodeCount rule + treeNodeCount input + treeNodeCount output ≤
      (1 + NLisp.CertificateSize.naturalBits origin +
        NLisp.CertificateSize.naturalBits fuel + NLisp.CertificateSize.naturalBits fresh +
        NLisp.CertificateSize.naturalBits final + NLisp.CertificateSize.treeBits rule +
        NLisp.CertificateSize.treeBits input + NLisp.CertificateSize.treeBits output) +
        rules.length + NLisp.CExpansion.matchRuleParameterCount rule
    omega
  have parameterWithinEntry :
      matchRuleParameterCount rule ≤
        sharedDAGEntryBits (.macroStep origin fuel fresh final rule input output) := by
    change matchRuleParameterCount rule ≤
      1 + NLisp.CertificateSize.naturalBits origin +
        NLisp.CertificateSize.naturalBits fuel + NLisp.CertificateSize.naturalBits fresh +
        NLisp.CertificateSize.naturalBits final + NLisp.CertificateSize.treeBits rule +
        NLisp.CertificateSize.treeBits input + NLisp.CertificateSize.treeBits output
    omega
  omega

theorem sharedDAGEntryCheckCost_congList_le_bits (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (pre suffix : List Tree)
    (childIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.congList pre suffix childIndex) ≤
      sharedDAGEntryBits (.congList pre suffix childIndex) + verifiedPrefix.length := by
  have lookupBound := listLookupWithCost_le_length verifiedPrefix childIndex
  have preBound := NLisp.CertificateSize.treeListNodeCount_le_treeListBits pre
  have suffixBound := NLisp.CertificateSize.treeListNodeCount_le_treeListBits suffix
  have indexBits := NLisp.CertificateSize.naturalBits_positive childIndex
  change 1 + (listLookupWithCost verifiedPrefix childIndex).2 +
      treeListNodeCount pre + treeListNodeCount suffix ≤
    (1 + NLisp.CertificateSize.treeListBits pre +
      NLisp.CertificateSize.treeListBits suffix +
      NLisp.CertificateSize.naturalBits childIndex) + verifiedPrefix.length
  omega

theorem sharedDAGEntryCheckCost_trans_le_bits_plus_prefix
    (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.trans firstIndex secondIndex) ≤
      sharedDAGEntryBits (.trans firstIndex secondIndex) + 2 * verifiedPrefix.length +
        (match (listLookupWithCost verifiedPrefix firstIndex).1,
            (listLookupWithCost verifiedPrefix secondIndex).1 with
          | some first, some second =>
              (treeEqWithWorstCaseCost first.target second.source).2
          | _, _ => 0) := by
  have firstBound := listLookupWithCost_le_length verifiedPrefix firstIndex
  have secondBound := listLookupWithCost_le_length verifiedPrefix secondIndex
  have firstBits := NLisp.CertificateSize.naturalBits_positive firstIndex
  have secondBits := NLisp.CertificateSize.naturalBits_positive secondIndex
  simp only [sharedDAGEntryCheckCost, sharedDAGEntryBits]
  omega

/-- The endpoint comparison in a trans entry is linear in the encoded size of
the endpoints already present in the checked summaries. This makes the
previous per-entry bound explicit about summary payloads rather than leaving
the equality-comparison operation as an opaque cost term. -/
theorem sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits
    (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.trans firstIndex secondIndex) ≤
      sharedDAGEntryBits (.trans firstIndex secondIndex) +
        2 * verifiedPrefix.length +
        (match (listLookupWithCost verifiedPrefix firstIndex).1,
            (listLookupWithCost verifiedPrefix secondIndex).1 with
          | some first, some second =>
              NLisp.CertificateSize.treeBits first.target +
                NLisp.CertificateSize.treeBits second.source
          | _, _ => 0) := by
  have previous := sharedDAGEntryCheckCost_trans_le_bits_plus_prefix
    rules verifiedPrefix firstIndex secondIndex
  cases first : (listLookupWithCost verifiedPrefix firstIndex).1 with
  | none => simpa [first] using previous
  | some firstSummary =>
      cases second : (listLookupWithCost verifiedPrefix secondIndex).1 with
      | none => simpa [first, second] using previous
      | some secondSummary =>
          have equalityCost :
              (treeEqWithWorstCaseCost firstSummary.target secondSummary.source).2 ≤
                NLisp.CertificateSize.treeBits firstSummary.target := by
            rw [treeEqWithWorstCaseCost_cost]
            exact NLisp.CertificateSize.treeNodeCount_le_treeBits firstSummary.target
          simp only [first, second] at previous ⊢
          have comparisonWithinEndpoints :
              (treeEqWithWorstCaseCost firstSummary.target secondSummary.source).2 ≤
                NLisp.CertificateSize.treeBits firstSummary.target +
                  NLisp.CertificateSize.treeBits secondSummary.source := by omega
          exact Nat.le_trans previous (Nat.add_le_add_left comparisonWithinEndpoints
            (sharedDAGEntryBits (.trans firstIndex secondIndex) +
              2 * verifiedPrefix.length))

/-- Replace the selected trans endpoints by a single explicit upper bound for
the whole verified prefix. -/
theorem sharedDAGEntryCheckCost_trans_le_bits_plus_prefixEndpointBits
    (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.trans firstIndex secondIndex) ≤
      sharedDAGEntryBits (.trans firstIndex secondIndex) +
        2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointBits verifiedPrefix := by
  have previous := sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits
    rules verifiedPrefix firstIndex secondIndex
  cases first : (listLookupWithCost verifiedPrefix firstIndex).1 with
  | none =>
      cases second : (listLookupWithCost verifiedPrefix secondIndex).1 <;>
        simp [first, second, verifiedPrefixEndpointBits] at previous ⊢ <;> omega
  | some firstSummary =>
      have firstFound : verifiedPrefix.get? firstIndex = some firstSummary := by
        simpa [listLookupWithCost] using first
      have firstBound := verifiedPrefixEndpointBits_get_le
        verifiedPrefix firstIndex firstSummary firstFound
      cases second : (listLookupWithCost verifiedPrefix secondIndex).1 with
      | none =>
          simp [first, second, verifiedPrefixEndpointBits] at previous ⊢ <;> omega
      | some secondSummary =>
          have secondFound : verifiedPrefix.get? secondIndex = some secondSummary := by
            simpa [listLookupWithCost] using second
          have secondBound := verifiedPrefixEndpointBits_get_le
            verifiedPrefix secondIndex secondSummary secondFound
          simp only [first, second] at previous ⊢
          have endpointsBound :
              NLisp.CertificateSize.treeBits firstSummary.target +
                  NLisp.CertificateSize.treeBits secondSummary.source ≤
                2 * verifiedPrefixEndpointBits verifiedPrefix := by
            have firstTarget := Nat.le_trans
              (Nat.le_max_right _ _) firstBound
            have secondSource := Nat.le_trans
              (Nat.le_max_left _ _) secondBound
            omega
          calc
            sharedDAGEntryCheckCost rules verifiedPrefix
                (.trans firstIndex secondIndex) ≤
              sharedDAGEntryBits (.trans firstIndex secondIndex) +
                2 * verifiedPrefix.length +
                (NLisp.CertificateSize.treeBits firstSummary.target +
                  NLisp.CertificateSize.treeBits secondSummary.source) := previous
            _ ≤ sharedDAGEntryBits (.trans firstIndex secondIndex) +
                2 * verifiedPrefix.length +
                2 * verifiedPrefixEndpointBits verifiedPrefix := by omega

theorem sharedDAGEntryCheckCost_trans_le_bits_plus_prefixEndpointNodes
    (rules : List (Nat × Tree)) (verifiedPrefix : List (VerifiedSummary rules))
    (firstIndex secondIndex : Nat) :
    sharedDAGEntryCheckCost rules verifiedPrefix (.trans firstIndex secondIndex) ≤
      sharedDAGEntryBits (.trans firstIndex secondIndex) +
        2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointNodes verifiedPrefix := by
  have previous := sharedDAGEntryCheckCost_trans_le_bits_plus_prefix
    rules verifiedPrefix firstIndex secondIndex
  have comparison := transEndpointComparison_le_prefixEndpointNodes
    rules verifiedPrefix firstIndex secondIndex
  have comparisonDouble :
      (match (listLookupWithCost verifiedPrefix firstIndex).1,
          (listLookupWithCost verifiedPrefix secondIndex).1 with
        | some first, some second =>
            (treeEqWithWorstCaseCost first.target second.source).2
        | _, _ => 0) ≤ 2 * verifiedPrefixEndpointNodes verifiedPrefix := by
    apply Nat.le_trans comparison
    omega
  exact Nat.le_trans previous
    (Nat.add_le_add_left comparisonDouble
      (sharedDAGEntryBits (.trans firstIndex secondIndex) +
        2 * verifiedPrefix.length))

noncomputable def verifySharedDAGAuxWithCost (rules : List (Nat × Tree)) :
    (entries : List SharedDAGEntry) →
    List (VerifiedSummary rules) → Option (VerifiedSummary rules) →
    Option (List (VerifiedSummary rules) × Option (VerifiedSummary rules)) × Nat
  | [], verifiedPrefix, root => (some (verifiedPrefix, root), 0)
  | entry :: rest, verifiedPrefix, _root =>
      let entryCost := sharedDAGEntryCheckCost rules verifiedPrefix entry
      match verifySharedDAGEntry rules entry verifiedPrefix with
      | none => (none, entryCost)
      | some summary =>
          let (result, restCost) := verifySharedDAGAuxWithCost rules rest
            (verifiedPrefix ++ [summary]) (some summary)
          (result, entryCost + restCost)

theorem verifySharedDAGAuxWithCost_result (rules : List (Nat × Tree))
    (entries : List SharedDAGEntry) (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules)) :
    (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).1 =
      verifySharedDAGAux rules entries verifiedPrefix root := by
  induction entries generalizing verifiedPrefix root with
  | nil => rfl
  | cons entry rest ih =>
      simp only [verifySharedDAGAuxWithCost, verifySharedDAGAux]
      cases verified : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => rfl
      | some summary => simp [verified, ih]

theorem verifySharedDAGAuxWithCost_endpointNodes_le_payload
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules)) (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).1 =
      some (finalPrefix, finalRoot)) :
    verifiedPrefixEndpointNodes finalPrefix ≤
      verifiedPrefixEndpointNodes verifiedPrefix +
        sharedDAGEntriesEndpointPayloadNodes entries := by
  induction entries generalizing verifiedPrefix root finalPrefix finalRoot with
  | nil =>
      simp only [verifySharedDAGAuxWithCost] at success
      have same := Option.some.inj success
      cases same
      simp [sharedDAGEntriesEndpointPayloadNodes]
  | cons entry tail ih =>
      simp only [verifySharedDAGAuxWithCost] at success
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at success
      | some summary =>
          simp only [checked] at success
          have tailBound := ih (verifiedPrefix ++ [summary]) (some summary)
            finalPrefix finalRoot success
          have entryBound := verifySharedDAGEntry_endpointNodes_le
            rules entry verifiedPrefix summary checked
          have appendBound := verifiedPrefixEndpointNodes_append_singleton_le
            verifiedPrefix summary (sharedDAGEntryEndpointPayloadNodes entry) entryBound
          simp only [sharedDAGEntriesEndpointPayloadNodes]
          calc
            verifiedPrefixEndpointNodes finalPrefix ≤
                verifiedPrefixEndpointNodes (verifiedPrefix ++ [summary]) +
                  sharedDAGEntriesEndpointPayloadNodes tail := tailBound
            _ ≤ (verifiedPrefixEndpointNodes verifiedPrefix +
                  sharedDAGEntryEndpointPayloadNodes entry) +
                  sharedDAGEntriesEndpointPayloadNodes tail :=
              Nat.add_le_add_right appendBound _
            _ = verifiedPrefixEndpointNodes verifiedPrefix +
                  (sharedDAGEntryEndpointPayloadNodes entry +
                    sharedDAGEntriesEndpointPayloadNodes tail) := by omega

theorem verifySharedDAGAuxWithCost_success_prefix_length
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules)) (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).1 =
      some (finalPrefix, finalRoot)) :
    finalPrefix.length = verifiedPrefix.length + entries.length := by
  induction entries generalizing verifiedPrefix root finalPrefix finalRoot with
  | nil =>
      simp only [verifySharedDAGAuxWithCost] at success
      have same := Option.some.inj success
      cases same
      simp
  | cons entry tail ih =>
      simp only [verifySharedDAGAuxWithCost] at success
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at success
      | some summary =>
          simp only [checked] at success
          have tailLength := ih (verifiedPrefix ++ [summary]) (some summary)
            finalPrefix finalRoot success
          simp at tailLength
          simp only [List.length_cons]
          omega

theorem verifySharedDAGAuxWithCost_success_prefix_extension
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules)) (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).1 =
      some (finalPrefix, finalRoot)) :
    ∃ added, finalPrefix = verifiedPrefix ++ added := by
  induction entries generalizing verifiedPrefix root finalPrefix finalRoot with
  | nil =>
      simp only [verifySharedDAGAuxWithCost] at success
      have same := Option.some.inj success
      cases same
      exact ⟨[], by simp⟩
  | cons entry tail ih =>
      simp only [verifySharedDAGAuxWithCost] at success
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at success
      | some summary =>
          simp only [checked] at success
          obtain ⟨added, prefixExtends⟩ :=
            ih (verifiedPrefix ++ [summary]) (some summary) finalPrefix finalRoot success
          refine ⟨summary :: added, ?_⟩
          rw [prefixExtends, List.append_assoc]
          rfl

noncomputable def sharedDAGEntriesCostEnvelope (rules : List (Nat × Tree))
    (prefixLength endpointCap : Nat) : List SharedDAGEntry → Nat
  | [] => 0
  | entry :: tail =>
      2 * sharedDAGEntryBits entry + rules.length +
        2 * prefixLength + 2 * endpointCap +
          sharedDAGEntriesCostEnvelope rules prefixLength endpointCap tail

theorem verifySharedDAGAuxWithCost_finalEndpointNodes_le_bits
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules certificate.entries [] none).1 =
      some (finalPrefix, finalRoot)) :
    verifiedPrefixEndpointNodes finalPrefix ≤ sharedDAGBits certificate := by
  have growth := verifySharedDAGAuxWithCost_endpointNodes_le_payload rules
    certificate.entries [] none finalPrefix finalRoot success
  have payloadBound := sharedDAGEntriesEndpointPayloadNodes_le_bits certificate.entries
  simp only [verifiedPrefixEndpointNodes] at growth
  unfold sharedDAGBits
  calc
    verifiedPrefixEndpointNodes finalPrefix ≤
        sharedDAGEntriesEndpointPayloadNodes certificate.entries := by omega
    _ ≤ certificate.entries.foldr
        (fun entry rest => sharedDAGEntryBits entry + rest) 1 := payloadBound
    _ ≤ NLisp.CertificateSize.naturalBits certificate.entries.length +
        certificate.entries.foldr
          (fun entry rest => sharedDAGEntryBits entry + rest) 1 := Nat.le_add_left _ _

/-- Every entry in a successfully verified table is visited and charged at
least one unit by the cost semantics. -/
theorem verifySharedDAGAuxWithCost_success_length_le_cost (rules : List (Nat × Tree))
    (entries : List SharedDAGEntry) (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules)) (result : List (VerifiedSummary rules) ×
      Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).1 =
      some result) :
    entries.length ≤ (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).2 := by
  induction entries generalizing verifiedPrefix root result with
  | nil => simp [verifySharedDAGAuxWithCost]
  | cons entry rest ih =>
      simp only [verifySharedDAGAuxWithCost] at success ⊢
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at success
      | some summary =>
          simp only [checked] at success
          have tailBound := ih (verifiedPrefix ++ [summary]) (some summary) result success
          have currentPositive := sharedDAGEntryCheckCost_positive rules verifiedPrefix entry
          simp only [List.length_cons]
          omega

noncomputable def checkSharedDAGWithCost (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) : Bool × Nat :=
  let (result, cost) := verifySharedDAGAuxWithCost rules certificate.entries [] none
  (match result with
    | some (_, some _) => true
    | _ => false, cost)

theorem checkSharedDAGWithCost_result (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) :
    (checkSharedDAGWithCost rules certificate).1 = checkSharedDAG rules certificate := by
  change (match (verifySharedDAGAuxWithCost rules certificate.entries [] none).1 with
    | some (_, some _) => true
    | _ => false) = _
  rw [verifySharedDAGAuxWithCost_result]
  rfl

/-- Acceptance entails at least one charged check for every certificate row. -/
theorem checkSharedDAGWithCost_cost_ge_entries (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate)
    (accepted : (checkSharedDAGWithCost rules certificate).1 = true) :
    certificate.entries.length ≤ (checkSharedDAGWithCost rules certificate).2 := by
  let verification := verifySharedDAGAuxWithCost rules certificate.entries [] none
  have acceptedVerification :
      (match verification.1 with
        | some (_, some _) => true
        | _ => false) = true := by
    simpa [checkSharedDAGWithCost, verification] using accepted
  cases result : verification.1 with
  | none => simp [result] at acceptedVerification
  | some value =>
      cases value with
      | mk summaries root =>
          cases root with
          | none => simp [result] at acceptedVerification
          | some summary =>
              have successful : verification.1 = some (summaries, some summary) := by
                simpa [result] using result
              have bound := verifySharedDAGAuxWithCost_success_length_le_cost
                rules certificate.entries [] none (summaries, some summary) (by
                  simpa [verification] using successful)
              simpa [checkSharedDAGWithCost, verification] using bound

/-- A per-entry budget that also charges the boundary trees compared by a
transitivity row. Those trees come from the already verified prefix, so their
encoded sizes are recorded explicitly in the budget rather than hidden behind
an assumption that summaries stay small. -/
noncomputable def sharedDAGEntryCostBudget (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (entry : SharedDAGEntry) : Nat :=
  2 * sharedDAGEntryBits entry + rules.length + 2 * verifiedPrefix.length +
    match entry with
    | .trans firstIndex secondIndex =>
        match (listLookupWithCost verifiedPrefix firstIndex).1,
            (listLookupWithCost verifiedPrefix secondIndex).1 with
        | some first, some second =>
            NLisp.CertificateSize.treeBits first.target +
              NLisp.CertificateSize.treeBits second.source
        | _, _ => 0
    | _ => 0

theorem sharedDAGEntryCheckCost_le_budget (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (entry : SharedDAGEntry) :
    sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
      sharedDAGEntryCostBudget rules verifiedPrefix entry := by
  cases entry with
  | refl tree =>
      have bound := sharedDAGEntryCheckCost_refl_le_bits rules verifiedPrefix tree
      simp only [sharedDAGEntryCostBudget]
      omega
  | macroStep origin fuel fresh final rule input output =>
      have bound := sharedDAGEntryCheckCost_macroStep_le_bits rules verifiedPrefix
        origin fuel fresh final rule input output
      simp only [sharedDAGEntryCostBudget]
      omega
  | congList pre suffix childIndex =>
      have bound := sharedDAGEntryCheckCost_congList_le_bits rules verifiedPrefix
        pre suffix childIndex
      simp only [sharedDAGEntryCostBudget]
      omega
  | trans firstIndex secondIndex =>
      have bound := sharedDAGEntryCheckCost_trans_le_bits_plus_endpointBits
        rules verifiedPrefix firstIndex secondIndex
      simp only [sharedDAGEntryCostBudget]
      calc
        sharedDAGEntryCheckCost rules verifiedPrefix
            (.trans firstIndex secondIndex) ≤
          sharedDAGEntryBits (.trans firstIndex secondIndex) +
            2 * verifiedPrefix.length +
            (match (listLookupWithCost verifiedPrefix firstIndex).1,
                (listLookupWithCost verifiedPrefix secondIndex).1 with
              | some first, some second =>
                  NLisp.CertificateSize.treeBits first.target +
                    NLisp.CertificateSize.treeBits second.source
              | _, _ => 0) := bound
        _ ≤ 2 * sharedDAGEntryBits (.trans firstIndex secondIndex) + rules.length +
            2 * verifiedPrefix.length +
            (match (listLookupWithCost verifiedPrefix firstIndex).1,
                (listLookupWithCost verifiedPrefix secondIndex).1 with
              | some first, some second =>
                  NLisp.CertificateSize.treeBits first.target +
                    NLisp.CertificateSize.treeBits second.source
              | _, _ => 0) := by omega

/-- Uniform per-row operation bound parameterized only by certificate-row
bits, rule-environment length, prefix length, and the maximum encoded endpoint
retained by that prefix. -/
theorem sharedDAGEntryCheckCost_le_prefixBound (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (entry : SharedDAGEntry) :
    sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
      2 * sharedDAGEntryBits entry + rules.length +
        2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointBits verifiedPrefix := by
  cases entry with
  | refl tree =>
      have bound := sharedDAGEntryCheckCost_refl_le_bits rules verifiedPrefix tree
      simp only [sharedDAGEntryBits, sharedDAGEntryCostBudget] at bound ⊢
      omega
  | macroStep origin fuel fresh final rule input output =>
      have bound := sharedDAGEntryCheckCost_macroStep_le_bits rules verifiedPrefix
        origin fuel fresh final rule input output
      simp only [sharedDAGEntryBits] at bound ⊢
      omega
  | congList pre suffix childIndex =>
      have bound := sharedDAGEntryCheckCost_congList_le_bits rules verifiedPrefix
        pre suffix childIndex
      simp only [sharedDAGEntryBits] at bound ⊢
      omega
  | trans firstIndex secondIndex =>
      have bound := sharedDAGEntryCheckCost_trans_le_bits_plus_prefixEndpointBits
        rules verifiedPrefix firstIndex secondIndex
      calc
        sharedDAGEntryCheckCost rules verifiedPrefix
            (.trans firstIndex secondIndex) ≤
          sharedDAGEntryBits (.trans firstIndex secondIndex) +
            2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointBits verifiedPrefix := bound
        _ ≤ 2 * sharedDAGEntryBits (.trans firstIndex secondIndex) + rules.length +
            2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointBits verifiedPrefix := by omega

theorem sharedDAGEntryCheckCost_le_prefixNodeBound (rules : List (Nat × Tree))
    (verifiedPrefix : List (VerifiedSummary rules)) (entry : SharedDAGEntry) :
    sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
      2 * sharedDAGEntryBits entry + rules.length +
        2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointNodes verifiedPrefix := by
  cases entry with
  | refl tree =>
      have bound := sharedDAGEntryCheckCost_refl_le_bits rules verifiedPrefix tree
      simp only [sharedDAGEntryBits] at bound ⊢
      omega
  | macroStep origin fuel fresh final rule input output =>
      have bound := sharedDAGEntryCheckCost_macroStep_le_bits rules verifiedPrefix
        origin fuel fresh final rule input output
      simp only [sharedDAGEntryBits] at bound ⊢
      omega
  | congList pre suffix childIndex =>
      have bound := sharedDAGEntryCheckCost_congList_le_bits rules verifiedPrefix
        pre suffix childIndex
      simp only [sharedDAGEntryBits] at bound ⊢
      omega
  | trans firstIndex secondIndex =>
      have bound := sharedDAGEntryCheckCost_trans_le_bits_plus_prefixEndpointNodes
        rules verifiedPrefix firstIndex secondIndex
      calc
        sharedDAGEntryCheckCost rules verifiedPrefix
            (.trans firstIndex secondIndex) ≤
          sharedDAGEntryBits (.trans firstIndex secondIndex) +
            2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointNodes verifiedPrefix := bound
        _ ≤ 2 * sharedDAGEntryBits (.trans firstIndex secondIndex) + rules.length +
            2 * verifiedPrefix.length + 2 * verifiedPrefixEndpointNodes verifiedPrefix := by omega

theorem verifySharedDAGAuxWithCost_le_staticEnvelope
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules)) (root : Option (VerifiedSummary rules))
    (finalPrefix : List (VerifiedSummary rules)) (finalRoot : Option (VerifiedSummary rules))
    (success : (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).1 =
      some (finalPrefix, finalRoot)) :
    (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).2 ≤
      sharedDAGEntriesCostEnvelope rules finalPrefix.length
        (verifiedPrefixEndpointNodes finalPrefix) entries := by
  induction entries generalizing verifiedPrefix root finalPrefix finalRoot with
  | nil => simp [verifySharedDAGAuxWithCost, sharedDAGEntriesCostEnvelope]
  | cons entry tail ih =>
      simp only [verifySharedDAGAuxWithCost] at success ⊢
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none => simp [checked] at success
      | some summary =>
          simp only [checked] at success
          have tailBound := ih (verifiedPrefix ++ [summary]) (some summary)
            finalPrefix finalRoot success
          obtain ⟨added, prefixExtends⟩ :=
            verifySharedDAGAuxWithCost_success_prefix_extension rules
              (entry :: tail) verifiedPrefix root finalPrefix finalRoot (by
                simp only [verifySharedDAGAuxWithCost, checked]
                exact success)
          have nodePrefixBound :
              verifiedPrefixEndpointNodes verifiedPrefix ≤
                verifiedPrefixEndpointNodes finalPrefix := by
            rw [prefixExtends]
            exact verifiedPrefixEndpointNodes_le_append verifiedPrefix added
          have lengthPrefixBound : verifiedPrefix.length ≤ finalPrefix.length := by
            rw [prefixExtends]
            simp
            omega
          have entryBound := sharedDAGEntryCheckCost_le_prefixNodeBound
            rules verifiedPrefix entry
          have entryStaticBound :
              sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
                2 * sharedDAGEntryBits entry + rules.length +
                  2 * finalPrefix.length +
                    2 * verifiedPrefixEndpointNodes finalPrefix := by
            omega
          simp only [sharedDAGEntriesCostEnvelope]
          calc
            sharedDAGEntryCheckCost rules verifiedPrefix entry +
                (verifySharedDAGAuxWithCost rules tail
                  (verifiedPrefix ++ [summary]) (some summary)).2 ≤
              (2 * sharedDAGEntryBits entry + rules.length +
                2 * finalPrefix.length +
                  2 * verifiedPrefixEndpointNodes finalPrefix) +
                sharedDAGEntriesCostEnvelope rules finalPrefix.length
                  (verifiedPrefixEndpointNodes finalPrefix) tail :=
              Nat.add_le_add entryStaticBound tailBound

theorem sharedDAGEntriesBitsPayload_le_certificateBits
    (certificate : SharedDAGCertificate) :
    certificate.entries.foldr (fun entry rest => sharedDAGEntryBits entry + rest) 0 ≤
      sharedDAGBits certificate := by
  have foldBound :
      certificate.entries.foldr (fun entry rest => sharedDAGEntryBits entry + rest) 0 ≤
        certificate.entries.foldr (fun entry rest => sharedDAGEntryBits entry + rest) 1 := by
    induction certificate.entries with
    | nil => simp
    | cons entry tail ih =>
        simp only [List.foldr]
        omega
  unfold sharedDAGBits
  exact Nat.le_trans foldBound (Nat.le_add_left _ _)

theorem sharedDAGEntriesCostEnvelope_eq_closed_form
    (rules : List (Nat × Tree)) (prefixLength endpointCap : Nat)
    (entries : List SharedDAGEntry) :
    sharedDAGEntriesCostEnvelope rules prefixLength endpointCap entries =
      2 * entries.foldr (fun entry rest => sharedDAGEntryBits entry + rest) 0 +
        entries.length * (rules.length + 2 * prefixLength + 2 * endpointCap) := by
  induction entries with
  | nil => simp [sharedDAGEntriesCostEnvelope]
  | cons entry tail ih =>
      simp only [sharedDAGEntriesCostEnvelope, List.length_cons, List.foldr,
        Nat.succ_mul, Nat.mul_add] at ih ⊢
      omega

theorem sharedDAGEntryBits_le_fold (entries : List SharedDAGEntry)
    (entry : SharedDAGEntry) (member : entry ∈ entries) :
    sharedDAGEntryBits entry ≤
      entries.foldr (fun item rest => sharedDAGEntryBits item + rest) 1 := by
  induction entries with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      rcases member with same | member
      · cases same
        simp only [List.foldr]
        exact Nat.le_add_right _ _
      · simp only [List.foldr]
        exact Nat.le_trans (ih member) (Nat.le_add_left _ _)

theorem sharedDAGEntriesCostEnvelope_le_entries_times_cap
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (prefixLength endpointCap rowCap : Nat)
    (prefixLengthBound : prefixLength ≤ rowCap)
    (endpointCapBound : endpointCap ≤ rowCap)
    (entryBitsBound : ∀ entry ∈ entries, sharedDAGEntryBits entry ≤ rowCap) :
    sharedDAGEntriesCostEnvelope rules prefixLength endpointCap entries ≤
      entries.length * (2 * rowCap + rules.length + 4 * rowCap) := by
  induction entries with
  | nil => simp [sharedDAGEntriesCostEnvelope]
  | cons head tail ih =>
      have headBound := entryBitsBound head (by simp)
      have tailBounds : ∀ entry ∈ tail, sharedDAGEntryBits entry ≤ rowCap := by
        intro entry member
        exact entryBitsBound entry (List.mem_cons_of_mem head member)
      have tailBound := ih tailBounds
      have rowBound :
          2 * sharedDAGEntryBits head + rules.length +
              2 * prefixLength + 2 * endpointCap ≤
            2 * rowCap + rules.length + 4 * rowCap := by omega
      simp only [sharedDAGEntriesCostEnvelope, List.length_cons]
      calc
        2 * sharedDAGEntryBits head + rules.length +
            2 * prefixLength + 2 * endpointCap +
              sharedDAGEntriesCostEnvelope rules prefixLength endpointCap tail ≤
          (2 * rowCap + rules.length + 4 * rowCap) +
            tail.length * (2 * rowCap + rules.length + 4 * rowCap) :=
          Nat.add_le_add rowBound tailBound
        _ = (tail.length + 1) * (2 * rowCap + rules.length + 4 * rowCap) := by
          simp only [Nat.add_mul, Nat.one_mul]
          omega

theorem sharedDAGEntriesCostEnvelope_le_quadratic
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (prefixLength endpointCap : Nat)
    (prefixLengthBound : prefixLength ≤ sharedDAGBits certificate)
    (endpointCapBound : endpointCap ≤ sharedDAGBits certificate) :
    sharedDAGEntriesCostEnvelope rules prefixLength endpointCap certificate.entries ≤
      2 * sharedDAGBits certificate +
        sharedDAGBits certificate * (rules.length + 4 * sharedDAGBits certificate) := by
  rw [sharedDAGEntriesCostEnvelope_eq_closed_form]
  have payloadBits := sharedDAGEntriesBitsPayload_le_certificateBits certificate
  have rowCount := sharedDAGEntriesLength_le_bits certificate
  have capSum : rules.length + 2 * prefixLength + 2 * endpointCap ≤
      rules.length + 4 * sharedDAGBits certificate := by omega
  calc
    2 * certificate.entries.foldr
          (fun entry rest => sharedDAGEntryBits entry + rest) 0 +
        certificate.entries.length *
          (rules.length + 2 * prefixLength + 2 * endpointCap) ≤
      2 * sharedDAGBits certificate + certificate.entries.length *
          (rules.length + 4 * sharedDAGBits certificate) := by
        exact Nat.add_le_add
          (Nat.mul_le_mul_left 2 payloadBits)
          (Nat.mul_le_mul_left certificate.entries.length capSum)
    _ ≤ 2 * sharedDAGBits certificate +
        sharedDAGBits certificate *
          (rules.length + 4 * sharedDAGBits certificate) := by
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_right _ rowCount) _

theorem sharedDAGEntriesCostEnvelope_mono
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (prefixSmall prefixLarge endpointSmall endpointLarge : Nat)
    (prefixBound : prefixSmall ≤ prefixLarge)
    (endpointBound : endpointSmall ≤ endpointLarge) :
    sharedDAGEntriesCostEnvelope rules prefixSmall endpointSmall entries ≤
      sharedDAGEntriesCostEnvelope rules prefixLarge endpointLarge entries := by
  induction entries with
  | nil => simp [sharedDAGEntriesCostEnvelope]
  | cons entry tail ih =>
      simp only [sharedDAGEntriesCostEnvelope]
      exact Nat.add_le_add (by omega) ih

/-- Successful checking of a shared-DAG certificate is quadratic in its
encoded bit size under the explicit checker-operation cost model. -/
theorem checkSharedDAGWithCost_cost_le_quadratic (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate)
    (accepted : (checkSharedDAGWithCost rules certificate).1 = true) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGBits certificate +
        sharedDAGBits certificate * (rules.length + 4 * sharedDAGBits certificate) := by
  let verification := verifySharedDAGAuxWithCost rules certificate.entries [] none
  have acceptedVerification :
      (match verification.1 with
        | some (_, some _) => true
        | _ => false) = true := by
    simpa [checkSharedDAGWithCost, verification] using accepted
  cases result : verification.1 with
  | none => simp [result] at acceptedVerification
  | some value =>
      rcases value with ⟨finalPrefix, finalRoot⟩
      cases rootResult : finalRoot with
      | none => simp [result, rootResult] at acceptedVerification
      | some root =>
          have successful : verification.1 = some (finalPrefix, some root) := by
            simpa [result, rootResult] using result
          have verifierSuccess :
              (verifySharedDAGAuxWithCost rules certificate.entries [] none).1 =
                some (finalPrefix, some root) := by
            simpa [verification] using successful
          have prefixLength := verifySharedDAGAuxWithCost_success_prefix_length
            rules certificate.entries [] none finalPrefix (some root) verifierSuccess
          have rowCount := sharedDAGEntriesLength_le_bits certificate
          have prefixBound : finalPrefix.length ≤ sharedDAGBits certificate := by
            simp at prefixLength
            omega
          have endpointBound := verifySharedDAGAuxWithCost_finalEndpointNodes_le_bits
            rules certificate finalPrefix (some root) verifierSuccess
          have costBound := verifySharedDAGAuxWithCost_le_staticEnvelope
            rules certificate.entries [] none finalPrefix (some root) verifierSuccess
          have envelopeBound := sharedDAGEntriesCostEnvelope_le_quadratic
            rules certificate finalPrefix.length
            (verifiedPrefixEndpointNodes finalPrefix) prefixBound endpointBound
          change verification.2 ≤ _
          exact Nat.le_trans costBound envelopeBound

/-- Total encoded input size for the current exact-environment DAG checker:
the explicit rule environment plus the shared certificate table. -/
noncomputable def sharedDAGCheckInputBits (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) : Nat :=
  NLisp.CertificateSize.rulesBits rules + sharedDAGBits certificate

/-- Under the documented operation model, the successful exact-environment
DAG traversal is quadratic in the combined encoded rule and certificate bits.
The model still treats copier execution and low-level string comparisons as
unmetered operations, as stated at the module boundary. -/
theorem checkSharedDAGWithCost_cost_le_quadratic_totalBits
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (accepted : (checkSharedDAGWithCost rules certificate).1 = true) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGCheckInputBits rules certificate +
        4 * sharedDAGCheckInputBits rules certificate *
          sharedDAGCheckInputBits rules certificate := by
  let totalBits := sharedDAGCheckInputBits rules certificate
  have certificateBound : sharedDAGBits certificate ≤ totalBits := by
    change sharedDAGBits certificate ≤
      NLisp.CertificateSize.rulesBits rules + sharedDAGBits certificate
    omega
  have ruleCountBound : rules.length ≤ NLisp.CertificateSize.rulesBits rules :=
    NLisp.CertificateSize.rules_length_le_bits rules
  have perEntryBound : rules.length + 4 * sharedDAGBits certificate ≤
      4 * totalBits := by
    dsimp [totalBits, sharedDAGCheckInputBits]
    omega
  have productBound := Nat.mul_le_mul_left (sharedDAGBits certificate) perEntryBound
  have productToTotal := Nat.mul_le_mul_right (4 * totalBits) certificateBound
  have modelBound := checkSharedDAGWithCost_cost_le_quadratic rules certificate accepted
  calc
    (checkSharedDAGWithCost rules certificate).2 ≤
        2 * sharedDAGBits certificate +
          sharedDAGBits certificate *
            (rules.length + 4 * sharedDAGBits certificate) := modelBound
    _ ≤ 2 * totalBits + sharedDAGBits certificate * (4 * totalBits) := by
      exact Nat.add_le_add
        (Nat.mul_le_mul_left 2 certificateBound) productBound
    _ ≤ 2 * totalBits + totalBits * (4 * totalBits) :=
      Nat.add_le_add_left productToTotal _
    _ = 2 * totalBits + 4 * totalBits * totalBits := by
      rw [← Nat.mul_assoc, Nat.mul_comm totalBits 4]

/-- A global envelope also bounds rejected inputs. A failed traversal may
stop before producing a final summary prefix, so this proof caps every
intermediate prefix by the initial prefix plus all possible rows and endpoint
payloads of the unprocessed table. -/
theorem verifySharedDAGAuxWithCost_le_globalEnvelope
    (rules : List (Nat × Tree)) (entries : List SharedDAGEntry)
    (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules)) :
    (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).2 ≤
      sharedDAGEntriesCostEnvelope rules
        (verifiedPrefix.length + entries.length)
        (verifiedPrefixEndpointNodes verifiedPrefix +
          sharedDAGEntriesEndpointPayloadNodes entries) entries := by
  induction entries generalizing verifiedPrefix root with
  | nil => simp [verifySharedDAGAuxWithCost, sharedDAGEntriesCostEnvelope]
  | cons entry tail ih =>
      simp only [verifySharedDAGAuxWithCost]
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none =>
          simp only [checked]
          have rowBound := sharedDAGEntryCheckCost_le_prefixNodeBound
            rules verifiedPrefix entry
          have prefixLengthBound : verifiedPrefix.length ≤
              verifiedPrefix.length + (entry :: tail).length := by omega
          have endpointBound : verifiedPrefixEndpointNodes verifiedPrefix ≤
              verifiedPrefixEndpointNodes verifiedPrefix +
                sharedDAGEntryEndpointPayloadNodes entry +
                sharedDAGEntriesEndpointPayloadNodes tail := by omega
          have rowGlobal : sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
              2 * sharedDAGEntryBits entry + rules.length +
                2 * (verifiedPrefix.length + (entry :: tail).length) +
                2 * (verifiedPrefixEndpointNodes verifiedPrefix +
                  sharedDAGEntriesEndpointPayloadNodes (entry :: tail)) := by
            simp only [sharedDAGEntriesEndpointPayloadNodes]
            omega
          simp only [sharedDAGEntriesCostEnvelope]
          omega
      | some summary =>
          simp only [checked]
          have tailBound := ih (verifiedPrefix ++ [summary]) (some summary)
          have endpointGrowth := verifySharedDAGEntry_endpointNodes_le
            rules entry verifiedPrefix summary checked
          have endpointCapBound :
              verifiedPrefixEndpointNodes (verifiedPrefix ++ [summary]) +
                  sharedDAGEntriesEndpointPayloadNodes tail ≤
                verifiedPrefixEndpointNodes verifiedPrefix +
                  sharedDAGEntryEndpointPayloadNodes entry +
                  sharedDAGEntriesEndpointPayloadNodes tail := by
            rw [verifiedPrefixEndpointNodes_append_singleton]
            omega
          have tailEnvelopeBound := sharedDAGEntriesCostEnvelope_mono rules tail
            ((verifiedPrefix ++ [summary]).length + tail.length)
            (verifiedPrefix.length + (entry :: tail).length)
            (verifiedPrefixEndpointNodes (verifiedPrefix ++ [summary]) +
              sharedDAGEntriesEndpointPayloadNodes tail)
            (verifiedPrefixEndpointNodes verifiedPrefix +
              sharedDAGEntriesEndpointPayloadNodes (entry :: tail))
            (by simp [List.length_append]; omega) (by
              simpa [sharedDAGEntriesEndpointPayloadNodes, Nat.add_assoc]
                using endpointCapBound)
          have rowBound := sharedDAGEntryCheckCost_le_prefixNodeBound
            rules verifiedPrefix entry
          have rowGlobal : sharedDAGEntryCheckCost rules verifiedPrefix entry ≤
              2 * sharedDAGEntryBits entry + rules.length +
                2 * (verifiedPrefix.length + (entry :: tail).length) +
                2 * (verifiedPrefixEndpointNodes verifiedPrefix +
                  sharedDAGEntriesEndpointPayloadNodes (entry :: tail)) := by
            simp only [sharedDAGEntriesEndpointPayloadNodes]
            omega
          simp only [sharedDAGEntriesCostEnvelope]
          calc
            sharedDAGEntryCheckCost rules verifiedPrefix entry +
                (verifySharedDAGAuxWithCost rules tail
                  (verifiedPrefix ++ [summary]) (some summary)).2 ≤
              (2 * sharedDAGEntryBits entry + rules.length +
                2 * (verifiedPrefix.length + (entry :: tail).length) +
                2 * (verifiedPrefixEndpointNodes verifiedPrefix +
                  sharedDAGEntriesEndpointPayloadNodes (entry :: tail))) +
                sharedDAGEntriesCostEnvelope rules
                  ((verifiedPrefix ++ [summary]).length + tail.length)
                  (verifiedPrefixEndpointNodes (verifiedPrefix ++ [summary]) +
                    sharedDAGEntriesEndpointPayloadNodes tail) tail :=
              Nat.add_le_add rowGlobal tailBound
            _ ≤
              (2 * sharedDAGEntryBits entry + rules.length +
                2 * (verifiedPrefix.length + (entry :: tail).length) +
                2 * (verifiedPrefixEndpointNodes verifiedPrefix +
                  sharedDAGEntriesEndpointPayloadNodes (entry :: tail))) +
                sharedDAGEntriesCostEnvelope rules
                  (verifiedPrefix.length + (entry :: tail).length)
                  (verifiedPrefixEndpointNodes verifiedPrefix +
                    sharedDAGEntriesEndpointPayloadNodes (entry :: tail)) tail :=
              Nat.add_le_add_left tailEnvelopeBound _

/-- Recursively accumulate the per-entry cost budget along exactly the same
verified-prefix path used by the checker. A rejected row is charged before
the traversal stops, matching `verifySharedDAGAuxWithCost`. -/
noncomputable def verifySharedDAGAuxWithBudget (rules : List (Nat × Tree)) :
    (entries : List SharedDAGEntry) →
    List (VerifiedSummary rules) → Option (VerifiedSummary rules) →
    Option (List (VerifiedSummary rules) × Option (VerifiedSummary rules)) × Nat
  | [], verifiedPrefix, root => (some (verifiedPrefix, root), 0)
  | entry :: rest, verifiedPrefix, _root =>
      let entryBudget := sharedDAGEntryCostBudget rules verifiedPrefix entry
      match verifySharedDAGEntry rules entry verifiedPrefix with
      | none => (none, entryBudget)
      | some summary =>
          let (result, restBudget) := verifySharedDAGAuxWithBudget rules rest
            (verifiedPrefix ++ [summary]) (some summary)
          (result, entryBudget + restBudget)

theorem verifySharedDAGAuxWithCost_le_budget (rules : List (Nat × Tree))
    (entries : List SharedDAGEntry) (verifiedPrefix : List (VerifiedSummary rules))
    (root : Option (VerifiedSummary rules)) :
    (verifySharedDAGAuxWithCost rules entries verifiedPrefix root).2 ≤
      (verifySharedDAGAuxWithBudget rules entries verifiedPrefix root).2 := by
  induction entries generalizing verifiedPrefix root with
  | nil => simp [verifySharedDAGAuxWithCost, verifySharedDAGAuxWithBudget]
  | cons entry rest ih =>
      simp only [verifySharedDAGAuxWithCost, verifySharedDAGAuxWithBudget]
      cases checked : verifySharedDAGEntry rules entry verifiedPrefix with
      | none =>
          simp only [checked]
          exact sharedDAGEntryCheckCost_le_budget rules verifiedPrefix entry
      | some summary =>
          simp only [checked]
          have entryBound := sharedDAGEntryCheckCost_le_budget rules verifiedPrefix entry
          have tailBound := ih (verifiedPrefix ++ [summary]) (some summary)
          omega

theorem checkSharedDAGWithCost_cost_le_budget (rules : List (Nat × Tree))
    (certificate : SharedDAGCertificate) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      (verifySharedDAGAuxWithBudget rules certificate.entries [] none).2 := by
  exact verifySharedDAGAuxWithCost_le_budget rules certificate.entries [] none

/-- The same combined-input quadratic bound applies whether the verifier
accepts or rejects: rows reached before the first rejection are charged, and
their intermediate summaries stay within the input table's endpoint payload
budget. -/
theorem checkSharedDAGWithCost_cost_le_quadratic_totalBits_unconditionally
    (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate) :
    (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGCheckInputBits rules certificate +
        4 * sharedDAGCheckInputBits rules certificate *
          sharedDAGCheckInputBits rules certificate := by
  let totalBits := sharedDAGCheckInputBits rules certificate
  have prefixBound : certificate.entries.length ≤ sharedDAGBits certificate :=
    sharedDAGEntriesLength_le_bits certificate
  have endpointBound :
      sharedDAGEntriesEndpointPayloadNodes certificate.entries ≤
        sharedDAGBits certificate := by
    unfold sharedDAGBits
    calc
      sharedDAGEntriesEndpointPayloadNodes certificate.entries ≤
          certificate.entries.foldr
            (fun entry rest => sharedDAGEntryBits entry + rest) 1 :=
        sharedDAGEntriesEndpointPayloadNodes_le_bits certificate.entries
      _ ≤ NLisp.CertificateSize.naturalBits certificate.entries.length +
          certificate.entries.foldr
            (fun entry rest => sharedDAGEntryBits entry + rest) 1 :=
        Nat.le_add_left _ _
  have globalEnvelope := verifySharedDAGAuxWithCost_le_globalEnvelope rules
    certificate.entries [] none
  have envelopeBits := sharedDAGEntriesCostEnvelope_le_quadratic rules certificate
    certificate.entries.length
    (sharedDAGEntriesEndpointPayloadNodes certificate.entries)
    prefixBound endpointBound
  have envelopeBits' :
      sharedDAGEntriesCostEnvelope rules
        (([] : List (VerifiedSummary rules)).length + certificate.entries.length)
        (verifiedPrefixEndpointNodes ([] : List (VerifiedSummary rules)) +
          sharedDAGEntriesEndpointPayloadNodes certificate.entries)
        certificate.entries ≤
      2 * sharedDAGBits certificate +
        sharedDAGBits certificate * (rules.length + 4 * sharedDAGBits certificate) := by
    simpa [verifiedPrefixEndpointNodes] using envelopeBits
  have certificateCost : (checkSharedDAGWithCost rules certificate).2 ≤
      2 * sharedDAGBits certificate +
        sharedDAGBits certificate *
          (rules.length + 4 * sharedDAGBits certificate) := by
    change (verifySharedDAGAuxWithCost rules certificate.entries [] none).2 ≤ _
    exact Nat.le_trans globalEnvelope envelopeBits'
  have certificateBound : sharedDAGBits certificate ≤ totalBits := by
    change sharedDAGBits certificate ≤
      NLisp.CertificateSize.rulesBits rules + sharedDAGBits certificate
    omega
  have ruleCountBound : rules.length ≤ NLisp.CertificateSize.rulesBits rules :=
    NLisp.CertificateSize.rules_length_le_bits rules
  have perEntryBound : rules.length + 4 * sharedDAGBits certificate ≤
      4 * totalBits := by
    dsimp [totalBits, sharedDAGCheckInputBits]
    omega
  have productBound := Nat.mul_le_mul_left (sharedDAGBits certificate) perEntryBound
  have productToTotal := Nat.mul_le_mul_right (4 * totalBits) certificateBound
  calc
    (checkSharedDAGWithCost rules certificate).2 ≤
        2 * sharedDAGBits certificate +
          sharedDAGBits certificate *
            (rules.length + 4 * sharedDAGBits certificate) := certificateCost
    _ ≤ 2 * totalBits + sharedDAGBits certificate * (4 * totalBits) := by
      exact Nat.add_le_add
        (Nat.mul_le_mul_left 2 certificateBound) productBound
    _ ≤ 2 * totalBits + totalBits * (4 * totalBits) :=
      Nat.add_le_add_left productToTotal _
    _ = 2 * totalBits + 4 * totalBits * totalBits := by
      rw [← Nat.mul_assoc, Nat.mul_comm totalBits 4]


end NLisp.ProofSharing
