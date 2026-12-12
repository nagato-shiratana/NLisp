import NLisp.ProofSharing.CertificateSize

/-! # A repeated-reference family for the shared-DAG representation

`doublingEntries tree depth` starts with a reflexive derivation, then each
new entry composes the immediately preceding derivation with itself. Its
structural unfolding is a full binary tree even though the DAG contains only
one additional entry at each depth.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.ExpansionCertificate

def doublingFamilySeed : Tree := .atom ⟨"seed", none, 17⟩

def loopingMacroHead : Atom := ⟨"loop", none, 41⟩

def loopingMacroCall : Tree := .list [.atom ⟨"loop", some 0, 41⟩]

def loopingMacroRule : Tree :=
  .list [.list [.atom loopingMacroHead], .atom loopingMacroHead,
    .atom loopingMacroHead, .list [.atom loopingMacroHead]]

def loopingMacroRules : List (Nat × Tree) := [(0, loopingMacroRule)]

theorem loopingMacroStep_accepted :
    ExpansionCertificate.checkStep loopingMacroRules 0 2 41 41
      loopingMacroRule loopingMacroCall loopingMacroCall = true := by
  decide

def repeatedSelfEntries (baseEntry : SharedDAGEntry) : Nat → List SharedDAGEntry
  | 0 => [baseEntry]
  | depth + 1 => repeatedSelfEntries baseEntry depth ++ [.trans depth depth]

theorem repeatedSelfEntries_length (baseEntry : SharedDAGEntry) (depth : Nat) :
    (repeatedSelfEntries baseEntry depth).length = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [repeatedSelfEntries, ih]

def loopingMacroCertificate : Certificate :=
  .macroStep 0 2 41 41 loopingMacroRule loopingMacroCall loopingMacroCall

def loopingMacroEntry : SharedDAGEntry :=
  .macroStep 0 2 41 41 loopingMacroRule loopingMacroCall loopingMacroCall

def loopingMacroDAG (depth : Nat) : SharedDAGCertificate :=
  ⟨repeatedSelfEntries loopingMacroEntry depth⟩

theorem loopingMacroStep_expands :
    CExpansion.Expands loopingMacroRules loopingMacroCall loopingMacroCall := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound loopingMacroStep_accepted
  exact .macroStep 0 2 41 41 loopingMacroRule loopingMacroCall template
    loopingMacroCall holes member matched copied

theorem loopingMacroBaseRun : ∃ root : VerifiedSummary loopingMacroRules,
    verifySharedDAGAux loopingMacroRules [loopingMacroEntry] [] none =
      some ([root], some root) ∧
    root.source = loopingMacroCall ∧ root.target = loopingMacroCall := by
  have stepOk : ExpansionCertificate.checkStep [(0, loopingMacroRule)] 0 2 41 41
      loopingMacroRule loopingMacroCall loopingMacroCall = true := by
    simpa [loopingMacroRules] using loopingMacroStep_accepted
  have accepted :
      verifySharedDAGEntry loopingMacroRules loopingMacroEntry [] ≠ none := by
    simp [verifySharedDAGEntry, loopingMacroEntry, loopingMacroRules,
      stepOk, macroStepSummary]
  cases h : verifySharedDAGEntry loopingMacroRules loopingMacroEntry [] with
  | none => simp [h] at accepted
  | some root =>
      refine ⟨root, ?_, ?_, ?_⟩
      · simp [verifySharedDAGAux, h]
      · have hSource := congrArg (Option.map VerifiedSummary.source) h
        have mapped : some loopingMacroCall = some root.source := by
          simpa [verifySharedDAGEntry, loopingMacroEntry, loopingMacroRules,
            stepOk, macroStepSummary] using hSource
        exact (Option.some.inj mapped).symm
      · have hTarget := congrArg (Option.map VerifiedSummary.target) h
        have mapped : some loopingMacroCall = some root.target := by
          simpa [verifySharedDAGEntry, loopingMacroEntry, loopingMacroRules,
            stepOk, macroStepSummary] using hTarget
        exact (Option.some.inj mapped).symm

theorem loopingMacroCertificate_accepted :
    ExpansionCertificate.check loopingMacroRules loopingMacroCertificate = true := by
  simp [loopingMacroCertificate, ExpansionCertificate.check,
    loopingMacroStep_accepted]

def loopingMacroRepeatedCertificate : Nat → Certificate
  | 0 => loopingMacroCertificate
  | depth + 1 =>
      .trans (loopingMacroRepeatedCertificate depth) (loopingMacroRepeatedCertificate depth)

theorem loopingMacroRepeated_endpoints (depth : Nat) :
    ExpansionCertificate.source (loopingMacroRepeatedCertificate depth) =
      ExpansionCertificate.target (loopingMacroRepeatedCertificate depth) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simpa [loopingMacroRepeatedCertificate, ExpansionCertificate.source,
        ExpansionCertificate.target] using ih

theorem loopingMacroRepeated_accepted (depth : Nat) :
    ExpansionCertificate.check loopingMacroRules
      (loopingMacroRepeatedCertificate depth) = true := by
  induction depth with
  | zero => exact loopingMacroCertificate_accepted
  | succ depth ih =>
      have endpoints := loopingMacroRepeated_endpoints depth
      exact ExpansionCertificate.check_trans ih ih (by simpa [endpoints])

theorem loopingMacroRepeated_nodeCount (depth : Nat) :
    ExpansionCertificate.certificateNodeCount (loopingMacroRepeatedCertificate depth) =
      2 ^ (depth + 1) - 1 := by
  have aux : ExpansionCertificate.certificateNodeCount
      (loopingMacroRepeatedCertificate depth) + 1 = 2 ^ (depth + 1) := by
    induction depth with
    | zero => simp [loopingMacroRepeatedCertificate, loopingMacroCertificate,
        ExpansionCertificate.certificateNodeCount]
    | succ depth ih =>
        simp [loopingMacroRepeatedCertificate, ExpansionCertificate.certificateNodeCount,
          Nat.pow_succ, ih]
        omega
  omega

def loopingMacroExpandedPrefix : Nat → List Certificate
  | 0 => [loopingMacroCertificate]
  | depth + 1 =>
      loopingMacroExpandedPrefix depth ++ [loopingMacroRepeatedCertificate (depth + 1)]

theorem loopingMacroExpandedPrefix_length (depth : Nat) :
    (loopingMacroExpandedPrefix depth).length = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [loopingMacroExpandedPrefix, ih]

theorem loopingMacroExpandedPrefix_get_last (depth : Nat) :
    (loopingMacroExpandedPrefix depth).get? depth =
      some (loopingMacroRepeatedCertificate depth) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [loopingMacroExpandedPrefix]
      rw [List.get?_append_right (by rw [loopingMacroExpandedPrefix_length]; omega)]
      simp [loopingMacroExpandedPrefix_length]

theorem unfold_loopingMacroDAG (depth : Nat) :
    unfoldSharedDAGAux (repeatedSelfEntries loopingMacroEntry depth) [] none =
      some (loopingMacroExpandedPrefix depth,
        some (loopingMacroRepeatedCertificate depth)) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [repeatedSelfEntries, unfoldSharedDAGAux_append, ih,
        loopingMacroExpandedPrefix]
      simp [unfoldSharedDAGAux, unfoldSharedDAGEntry, loopingMacroExpandedPrefix_get_last,
        loopingMacroRepeatedCertificate]

theorem loopingMacroDAG_unfolded_certificate (depth : Nat) :
    unfoldSharedDAGCertificate (loopingMacroDAG depth) =
      some (loopingMacroRepeatedCertificate depth) := by
  simp [unfoldSharedDAGCertificate, loopingMacroDAG, unfold_loopingMacroDAG]

theorem loopingMacroDAG_unfolded_nodeCount (depth : Nat) :
    match unfoldSharedDAGCertificate (loopingMacroDAG depth) with
    | some certificate =>
        ExpansionCertificate.certificateNodeCount certificate = 2 ^ (depth + 1) - 1
    | none => False := by
  simp [loopingMacroDAG_unfolded_certificate, loopingMacroRepeated_nodeCount]

theorem loopingMacroDAG_unfolded_bits_lower_bound (depth : Nat) :
    NLisp.CertificateSize.certificateBits (loopingMacroRepeatedCertificate depth) ≥
      2 ^ (depth + 1) - 1 := by
  have bits := NLisp.CertificateSize.certificateNodeCount_le_bits
    (loopingMacroRepeatedCertificate depth)
  rw [loopingMacroRepeated_nodeCount] at bits
  exact bits

theorem doublingFamilySeed_treeBits_le :
    NLisp.CertificateSize.treeBits doublingFamilySeed ≤ 100 := by
  have seedBytes : "seed".toUTF8.data.size = 4 := by decide
  have nameLog : Nat.log2 ("seed".toUTF8.data.size + 1) = 2 := by
    rw [seedBytes]
    decide
  have sizeLog : Nat.log2 5 = 2 := by decide
  have tokenLog : Nat.log2 (17 + 1) = 4 := by decide
  simp [doublingFamilySeed, NLisp.CertificateSize.treeBits,
    NLisp.CertificateSize.atomBits, NLisp.CertificateSize.byteStringBits,
    NLisp.CertificateSize.optionalNaturalBits, NLisp.CertificateSize.naturalBits,
    seedBytes, nameLog, sizeLog, tokenLog]

def doublingEntries (tree : Tree) : Nat → List SharedDAGEntry
  | 0 => [.refl tree]
  | depth + 1 => doublingEntries tree depth ++ [.trans depth depth]

def doublingCertificate (tree : Tree) : Nat → Certificate
  | 0 => .refl tree
  | depth + 1 => .trans (doublingCertificate tree depth) (doublingCertificate tree depth)

def doublingExpandedPrefix (tree : Tree) : Nat → List Certificate
  | 0 => [.refl tree]
  | depth + 1 =>
      doublingExpandedPrefix tree depth ++ [doublingCertificate tree (depth + 1)]

def doublingDAG (tree : Tree) (depth : Nat) : SharedDAGCertificate :=
  ⟨doublingEntries tree depth⟩

def doublingReferencePayload : Nat → Nat
  | 0 => 0
  | depth + 1 => doublingReferencePayload depth +
      1 + 2 * NLisp.CertificateSize.naturalBits depth

theorem doublingEntries_length (tree : Tree) (depth : Nat) :
    (doublingEntries tree depth).length = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [doublingEntries, ih]

theorem doublingExpandedPrefix_length (tree : Tree) (depth : Nat) :
    (doublingExpandedPrefix tree depth).length = depth + 1 := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [doublingExpandedPrefix, ih]

theorem doublingExpandedPrefix_get_last (tree : Tree) (depth : Nat) :
    (doublingExpandedPrefix tree depth).get? depth =
      some (doublingCertificate tree depth) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [doublingExpandedPrefix]
      rw [List.get?_append_right (by rw [doublingExpandedPrefix_length]; omega)]
      simp [doublingExpandedPrefix_length]

theorem doublingDAG_verifies (rules : List (Nat × Tree)) (tree : Tree) :
    ∀ depth, ∃ history : List (VerifiedSummary rules),
      ∃ root : VerifiedSummary rules,
        verifySharedDAGAux rules (doublingEntries tree depth) [] none =
          some (history ++ [root], some root) ∧
        history.length = depth ∧ root.source = tree ∧ root.target = tree := by
  intro depth
  induction depth with
  | zero =>
      let root : VerifiedSummary rules :=
        ⟨tree, tree, .refl tree,
          ⟨.refl tree, rfl, rfl, by simp [ExpansionCertificate.check]⟩⟩
      refine ⟨[], root, ?_, rfl, rfl, rfl⟩
      simp [doublingEntries, verifySharedDAGAux, verifySharedDAGEntry, root]
  | succ depth ih =>
      obtain ⟨history, root, run, historyLength, rootSource, rootTarget⟩ := ih
      have last : (history ++ [root]).get? depth = some root := by
        rw [List.get?_append_right (by simp [historyLength])]
        simp [historyLength]
      have stepExists : ∃ next : VerifiedSummary rules,
          verifySharedDAGAux rules [.trans depth depth] (history ++ [root]) (some root) =
            some (history ++ [root] ++ [next], some next) ∧
          next.source = tree ∧ next.target = tree := by
        simp [verifySharedDAGAux, verifySharedDAGEntry, transSummary, last,
          rootSource, rootTarget]
      obtain ⟨next, stepRun, nextSource, nextTarget⟩ := stepExists
      refine ⟨history ++ [root], next, ?_, ?_, nextSource, nextTarget⟩
      · rw [doublingEntries, verifySharedDAGAux_append, run]
        simpa [stepRun]
      · simp [historyLength]

theorem repeatedSelfEntries_verifies (rules : List (Nat × Tree))
    (baseEntry : SharedDAGEntry) (tree : Tree)
    (baseRun : ∃ root : VerifiedSummary rules,
      verifySharedDAGAux rules [baseEntry] [] none = some ([root], some root) ∧
      root.source = tree ∧ root.target = tree) :
    ∀ depth, ∃ history : List (VerifiedSummary rules),
      ∃ root : VerifiedSummary rules,
        verifySharedDAGAux rules (repeatedSelfEntries baseEntry depth) [] none =
          some (history ++ [root], some root) ∧
        history.length = depth ∧ root.source = tree ∧ root.target = tree := by
  intro depth
  induction depth with
  | zero =>
      obtain ⟨root, run, sourceEq, targetEq⟩ := baseRun
      exact ⟨[], root, run, rfl, sourceEq, targetEq⟩
  | succ depth ih =>
      obtain ⟨history, root, run, historyLength, rootSource, rootTarget⟩ := ih
      have last : (history ++ [root]).get? depth = some root := by
        rw [List.get?_append_right (by simp [historyLength])]
        simp [historyLength]
      have stepExists : ∃ next : VerifiedSummary rules,
          verifySharedDAGAux rules [.trans depth depth] (history ++ [root]) (some root) =
            some (history ++ [root] ++ [next], some next) ∧
          next.source = tree ∧ next.target = tree := by
        simp [verifySharedDAGAux, verifySharedDAGEntry, transSummary, last,
          rootSource, rootTarget]
      obtain ⟨next, stepRun, nextSource, nextTarget⟩ := stepExists
      refine ⟨history ++ [root], next, ?_, ?_, nextSource, nextTarget⟩
      · rw [repeatedSelfEntries, verifySharedDAGAux_append, run]
        simpa [stepRun]
      · simp [historyLength]

theorem loopingMacroDAG_accepted (depth : Nat) :
    checkSharedDAG loopingMacroRules (loopingMacroDAG depth) = true := by
  obtain ⟨history, root, run, _historyLength, _sourceEq, _targetEq⟩ :=
    repeatedSelfEntries_verifies loopingMacroRules loopingMacroEntry loopingMacroCall
      loopingMacroBaseRun depth
  simp [checkSharedDAG, loopingMacroDAG, run]

theorem doublingDAG_accepted (rules : List (Nat × Tree)) (tree : Tree)
    (depth : Nat) : checkSharedDAG rules (doublingDAG tree depth) = true := by
  obtain ⟨history, root, run, _historyLength, _rootSource, _rootTarget⟩ :=
    doublingDAG_verifies rules tree depth
  simp [checkSharedDAG, doublingDAG, run]

theorem unfold_doublingDAG (tree : Tree) (depth : Nat) :
    unfoldSharedDAGAux (doublingEntries tree depth) [] none =
      some (doublingExpandedPrefix tree depth, some (doublingCertificate tree depth)) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [doublingEntries, unfoldSharedDAGAux_append, ih,
        doublingExpandedPrefix]
      simp [unfoldSharedDAGAux, unfoldSharedDAGEntry,
        doublingExpandedPrefix_get_last, doublingCertificate]

theorem doublingCertificate_endpoints (tree : Tree) (depth : Nat) :
    ExpansionCertificate.target (doublingCertificate tree depth) =
      ExpansionCertificate.source (doublingCertificate tree depth) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simpa [doublingCertificate, ExpansionCertificate.source,
        ExpansionCertificate.target] using ih

theorem doublingCertificate_treeCheck (rules : List (Nat × Tree))
    (tree : Tree) (depth : Nat)
    (baseAccepted : ExpansionCertificate.check rules (.refl tree) = true) :
    ExpansionCertificate.check rules (doublingCertificate tree depth) = true := by
  induction depth with
  | zero => exact baseAccepted
  | succ depth ih =>
      have endpoints := doublingCertificate_endpoints tree depth
      simp [doublingCertificate, ExpansionCertificate.check, ih, endpoints]

theorem doublingCertificate_nodeCount_add_one (tree : Tree) (depth : Nat) :
    ExpansionCertificate.certificateNodeCount (doublingCertificate tree depth) + 1 =
      2 ^ (depth + 1) := by
  induction depth with
  | zero => simp [doublingCertificate, ExpansionCertificate.certificateNodeCount]
  | succ depth ih =>
      simp [doublingCertificate, ExpansionCertificate.certificateNodeCount,
        Nat.pow_succ, ih]
      omega

theorem doublingCertificate_nodeCount (tree : Tree) (depth : Nat) :
    ExpansionCertificate.certificateNodeCount (doublingCertificate tree depth) =
      2 ^ (depth + 1) - 1 := by
  have exactSuccessor := doublingCertificate_nodeCount_add_one tree depth
  omega

theorem unfold_doublingDAG_nodeCount (tree : Tree) (depth : Nat) :
    match unfoldSharedDAGCertificate (doublingDAG tree depth) with
    | some certificate =>
        ExpansionCertificate.certificateNodeCount certificate = 2 ^ (depth + 1) - 1
    | none => False := by
  simp [unfoldSharedDAGCertificate, doublingDAG, unfold_doublingDAG,
    doublingCertificate_nodeCount]

/-- On the repeated-reference family, structural unfolding preserves the
legacy tree check result. This connects the concrete unroller to the legacy
checker for every depth (the direct DAG checker remains the production path).
-/
theorem unfold_doublingDAG_legacy_check (rules : List (Nat × Tree))
    (tree : Tree) (depth : Nat)
    (baseAccepted : ExpansionCertificate.check rules (.refl tree) = true) :
    (unfoldSharedDAGCertificate (doublingDAG tree depth)).map
      (ExpansionCertificate.check rules) = some true := by
  simp only [unfoldSharedDAGCertificate, doublingDAG, unfold_doublingDAG]
  exact congrArg some (doublingCertificate_treeCheck rules tree depth baseAccepted)

theorem doublingDAG_bits_atLeast_entries (tree : Tree) (depth : Nat) :
    depth + 1 ≤ sharedDAGBits (doublingDAG tree depth) := by
  have h := sharedDAGEntriesLength_le_bits (doublingDAG tree depth)
  change (doublingEntries tree depth).length ≤ _ at h
  rw [doublingEntries_length] at h
  exact h

theorem doublingEntries_payload_exact (tree : Tree) (depth tail : Nat) :
    (doublingEntries tree depth).foldr
      (fun entry rest => sharedDAGEntryBits entry + rest) tail =
        (1 + NLisp.CertificateSize.treeBits tree) +
          doublingReferencePayload depth + tail := by
  induction depth generalizing tail with
  | zero => simp [doublingEntries, sharedDAGEntryBits, doublingReferencePayload]
  | succ depth ih =>
      rw [doublingEntries]
      rw [List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      rw [ih]
      simp [sharedDAGEntryBits, doublingReferencePayload]
      omega

theorem repeatedSelfEntries_payload_exact (baseEntry : SharedDAGEntry)
    (depth tail : Nat) :
    (repeatedSelfEntries baseEntry depth).foldr
      (fun entry rest => sharedDAGEntryBits entry + rest) tail =
        sharedDAGEntryBits baseEntry + doublingReferencePayload depth + tail := by
  induction depth generalizing tail with
  | zero => simp [repeatedSelfEntries, doublingReferencePayload]
  | succ depth ih =>
      rw [repeatedSelfEntries]
      rw [List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil]
      rw [ih]
      simp [sharedDAGEntryBits, doublingReferencePayload]
      omega

theorem loopingMacroDAG_bits_exact (depth : Nat) :
    sharedDAGBits (loopingMacroDAG depth) =
      NLisp.CertificateSize.naturalBits (depth + 1) +
        sharedDAGEntryBits loopingMacroEntry + doublingReferencePayload depth + 1 := by
  simp [sharedDAGBits, loopingMacroDAG, repeatedSelfEntries_length,
    repeatedSelfEntries_payload_exact]
  omega

theorem loopingMacroEntryBits_le_1000 : sharedDAGEntryBits loopingMacroEntry ≤ 1000 := by
  have nameBytes : "loop".toUTF8.data.size = 4 := by decide
  have nameLog : Nat.log2 5 = 2 := by decide
  have tokenLog : Nat.log2 42 = 5 := by decide
  have singletonLog : Nat.log2 2 = 1 := by decide
  have zeroLog : Nat.log2 1 = 0 := by decide
  have tripleLog : Nat.log2 3 = 1 := by decide
  simp [loopingMacroEntry, sharedDAGEntryBits, loopingMacroRule,
    loopingMacroHead, loopingMacroCall, NLisp.CertificateSize.treeBits,
    NLisp.CertificateSize.atomBits, NLisp.CertificateSize.byteStringBits,
    NLisp.CertificateSize.optionalNaturalBits, NLisp.CertificateSize.naturalBits,
    nameBytes, nameLog, tokenLog, singletonLog, zeroLog, tripleLog]

theorem doublingDAG_bits_exact (tree : Tree) (depth : Nat) :
    sharedDAGBits (doublingDAG tree depth) =
      NLisp.CertificateSize.naturalBits (depth + 1) +
        (1 + NLisp.CertificateSize.treeBits tree) +
        doublingReferencePayload depth + 1 := by
  simp [sharedDAGBits, doublingDAG, doublingEntries_length,
    doublingEntries_payload_exact, Nat.add_assoc]

theorem naturalBits_le_linear (value : Nat) :
    NLisp.CertificateSize.naturalBits value ≤ 2 * value + 3 := by
  rw [NLisp.CertificateSize.naturalBits]
  have h := Nat.log2_le_self (value + 1)
  omega

theorem doublingReferencePayload_le_quadratic (depth : Nat) :
    doublingReferencePayload depth ≤ depth * (2 * depth + 7) := by
  induction depth with
  | zero => simp [doublingReferencePayload]
  | succ depth ih =>
      have bits := naturalBits_le_linear depth
      simp only [doublingReferencePayload]
      have addedBits : 1 + 2 * NLisp.CertificateSize.naturalBits depth ≤
          1 + 2 * (2 * depth + 3) := by omega
      have payloadBound := Nat.add_le_add ih addedBits
      have algebra : depth * (2 * depth + 7) + (1 + 2 * (2 * depth + 3)) ≤
          (depth + 1) * (2 * (depth + 1) + 7) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      have payloadBound' : doublingReferencePayload depth + 1 +
          2 * NLisp.CertificateSize.naturalBits depth ≤
          depth * (2 * depth + 7) + (1 + 2 * (2 * depth + 3)) := by
        omega
      exact Nat.le_trans payloadBound' algebra

theorem loopingMacroDAG_bits_le_quadratic (depth : Nat) :
    sharedDAGBits (loopingMacroDAG depth) ≤
      2 * (depth + 1) + 3 + sharedDAGEntryBits loopingMacroEntry +
        depth * (2 * depth + 7) + 1 := by
  rw [loopingMacroDAG_bits_exact]
  have header := naturalBits_le_linear (depth + 1)
  have refs := doublingReferencePayload_le_quadratic depth
  omega

theorem doublingDAG_bits_le_quadratic (tree : Tree) (depth : Nat) :
    sharedDAGBits (doublingDAG tree depth) ≤
      2 * (depth + 1) + 3 + (1 + NLisp.CertificateSize.treeBits tree) +
        depth * (2 * depth + 7) + 1 := by
  rw [doublingDAG_bits_exact]
  have header := naturalBits_le_linear (depth + 1)
  have refs := doublingReferencePayload_le_quadratic depth
  omega

theorem doublingUnfoldedCertificate_bits_lower_bound (tree : Tree) (depth : Nat) :
    match unfoldSharedDAGCertificate (doublingDAG tree depth) with
    | some certificate => 2 ^ (depth + 1) - 1 ≤
        NLisp.CertificateSize.certificateBits certificate
    | none => False := by
  have nodeBound := NLisp.CertificateSize.certificateNodeCount_le_bits
    (doublingCertificate tree depth)
  rw [doublingCertificate_nodeCount] at nodeBound
  simp [unfoldSharedDAGCertificate, doublingDAG, unfold_doublingDAG]
  exact nodeBound

theorem doublingFamily_seed_depth16_compresses :
    sharedDAGBits (doublingDAG doublingFamilySeed 16) <
      NLisp.CertificateSize.certificateBits (doublingCertificate doublingFamilySeed 16) := by
  have compressedBound := doublingDAG_bits_le_quadratic doublingFamilySeed 16
  have seedBound := doublingFamilySeed_treeBits_le
  have compressedConcrete :
      sharedDAGBits (doublingDAG doublingFamilySeed 16) ≤ 763 := by
    omega
  have treeBound := NLisp.CertificateSize.certificateNodeCount_le_bits
    (doublingCertificate doublingFamilySeed 16)
  rw [doublingCertificate_nodeCount] at treeBound
  omega

/-- The depth-16 exponential family remains compressed after adding any
interface encoding of at most 130307 bits. The bound is conservative: the
DAG body is at most 763 bits, while the unfolded tree is at least 131071 bits.
-/
theorem doublingFamily_seed_depth16_with_interface_compresses
    (interfaceBits : Nat) (interfaceBound : interfaceBits ≤ 130307) :
    sharedDAGBitsWithInterface (doublingDAG doublingFamilySeed 16) interfaceBits <
      NLisp.CertificateSize.certificateBits (doublingCertificate doublingFamilySeed 16) := by
  have compressed := doublingDAG_bits_le_quadratic doublingFamilySeed 16
  have seedBound := doublingFamilySeed_treeBits_le
  have dagBound : sharedDAGBits (doublingDAG doublingFamilySeed 16) ≤ 763 := by
    omega
  have treeBound := NLisp.CertificateSize.certificateNodeCount_le_bits
    (doublingCertificate doublingFamilySeed 16)
  rw [doublingCertificate_nodeCount] at treeBound
  have totalBound :
      sharedDAGBitsWithInterface (doublingDAG doublingFamilySeed 16) interfaceBits ≤
        131070 := by
    unfold sharedDAGBitsWithInterface
    omega
  unfold sharedDAGBitsWithInterface at totalBound ⊢
  omega

def doublingFamilyBitsUpper (depth : Nat) : Nat :=
  2 * (depth + 1) + 3 + 101 + depth * (2 * depth + 7) + 1

theorem doublingFamilyBitsUpper_succ (depth : Nat) :
    doublingFamilyBitsUpper (depth + 1) =
      doublingFamilyBitsUpper depth + (4 * depth + 11) := by
  simp [doublingFamilyBitsUpper, Nat.add_mul, Nat.mul_add]
  omega

theorem power_dominates_quadratic_increment (depth : Nat) (large : 16 ≤ depth) :
    4 * depth + 11 ≤ 2 ^ (depth + 1) := by
  induction depth with
  | zero => omega
  | succ depth ih =>
      by_cases h : depth = 15
      · subst depth
        decide
      · have previousLarge : 16 ≤ depth := by omega
        have previous := ih previousLarge
        rw [Nat.pow_succ]
        omega

def loopingMacroBitsUpper (depth : Nat) : Nat :=
  2 * (depth + 1) + 3 + 1000 + depth * (2 * depth + 7) + 1

theorem loopingMacroBitsUpper_succ (depth : Nat) :
    loopingMacroBitsUpper (depth + 1) =
      loopingMacroBitsUpper depth + (4 * depth + 11) := by
  simp [loopingMacroBitsUpper, Nat.add_mul, Nat.mul_add]
  omega

theorem loopingMacroBitsUpper_below_exp (depth : Nat) (large : 16 ≤ depth) :
    loopingMacroBitsUpper depth < 2 ^ (depth + 1) - 1 := by
  induction depth with
  | zero => omega
  | succ depth ih =>
      by_cases atThreshold : depth = 15
      · subst depth
        decide
      · have previousLarge : 16 ≤ depth := by omega
        have previous := ih previousLarge
        have growth := power_dominates_quadratic_increment depth previousLarge
        rw [loopingMacroBitsUpper_succ, Nat.pow_succ]
        omega

theorem loopingMacroDAG_compresses_from_depth16 (depth : Nat)
    (large : 16 ≤ depth) :
    sharedDAGBits (loopingMacroDAG depth) <
      NLisp.CertificateSize.certificateBits (loopingMacroRepeatedCertificate depth) := by
  have compressed := loopingMacroDAG_bits_le_quadratic depth
  have entryBound := loopingMacroEntryBits_le_1000
  have compressedUpper : sharedDAGBits (loopingMacroDAG depth) ≤
      loopingMacroBitsUpper depth := by
    unfold loopingMacroBitsUpper
    omega
  have treeLower := loopingMacroDAG_unfolded_bits_lower_bound depth
  have gap := loopingMacroBitsUpper_below_exp depth large
  omega

theorem doublingFamily_upper_below_exp (depth : Nat) (large : 16 ≤ depth) :
    doublingFamilyBitsUpper depth < 2 ^ (depth + 1) - 1 := by
  induction depth with
  | zero => omega
  | succ depth ih =>
      by_cases h : depth = 15
      · subst depth
        decide
      · have previousLarge : 16 ≤ depth := by omega
        have previous := ih previousLarge
        have growth := power_dominates_quadratic_increment depth previousLarge
        rw [doublingFamilyBitsUpper_succ, Nat.pow_succ]
        omega

theorem doublingFamily_compresses_from_depth16 (depth : Nat) (large : 16 ≤ depth) :
    sharedDAGBits (doublingDAG doublingFamilySeed depth) <
      NLisp.CertificateSize.certificateBits (doublingCertificate doublingFamilySeed depth) := by
  have compressed := doublingDAG_bits_le_quadratic doublingFamilySeed depth
  have seedBits := doublingFamilySeed_treeBits_le
  have compressedUpper :
      sharedDAGBits (doublingDAG doublingFamilySeed depth) ≤
        doublingFamilyBitsUpper depth := by
    simp only [doublingFamilyBitsUpper]
    omega
  have treeLower := NLisp.CertificateSize.certificateNodeCount_le_bits
    (doublingCertificate doublingFamilySeed depth)
  rw [doublingCertificate_nodeCount] at treeLower
  have gap := doublingFamily_upper_below_exp depth large
  omega

/-! ## A genuinely terminating macro example

The self-loop above is useful for stress-testing repeated references, but it
does not model a terminating expansion.  This separate one-step family uses
the same concrete syntax-rules representation and consumes the macro call by
replacing it with an inert atom.  It is deliberately kept small: it certifies
that the examples below the structural family are not relying on a cyclic
macro expansion.
-/

def terminatingMacroHead : Atom := ⟨"finish", none, 43⟩
def terminatingMacroResult : Tree := .atom ⟨"finished", some 0, 47⟩
def terminatingMacroCall : Tree := .list [.atom ⟨"finish", some 0, 43⟩]

def terminatingMacroRule : Tree :=
  .list [.list [.atom terminatingMacroHead], .atom terminatingMacroHead,
    .atom terminatingMacroHead, .atom ⟨"finished", none, 47⟩]

def terminatingMacroRules : List (Nat × Tree) := [(0, terminatingMacroRule)]
def terminatingMacroCertificate : Certificate :=
  .macroStep 0 2 43 43 terminatingMacroRule terminatingMacroCall terminatingMacroResult

theorem terminatingMacroStep_accepted :
    ExpansionCertificate.checkStep terminatingMacroRules 0 2 43 43
      terminatingMacroRule terminatingMacroCall terminatingMacroResult = true := by
  decide

theorem terminatingMacroStep_expands :
    CExpansion.Expands terminatingMacroRules terminatingMacroCall terminatingMacroResult := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound terminatingMacroStep_accepted
  exact .macroStep 0 2 43 43 terminatingMacroRule terminatingMacroCall template
    terminatingMacroResult holes member matched copied

theorem terminatingMacroCertificate_accepted :
    ExpansionCertificate.check terminatingMacroRules terminatingMacroCertificate = true := by
  simp [terminatingMacroCertificate, ExpansionCertificate.check,
    terminatingMacroStep_accepted]

theorem terminatingMacroOutput_is_inert :
    !((CMacroCopy.macroNames terminatingMacroRules).contains "finished") = true := by
  decide

theorem terminatingMacro_run_finishes_without_recursive_macro_calls :
    CExpansion.Expands terminatingMacroRules terminatingMacroCall terminatingMacroResult ∧
      ExpansionCertificate.check terminatingMacroRules terminatingMacroCertificate = true ∧
      !((CMacroCopy.macroNames terminatingMacroRules).contains "finished") = true :=
  ⟨terminatingMacroStep_expands, terminatingMacroCertificate_accepted,
    terminatingMacroOutput_is_inert⟩

/-! ## Small terminating duplicating macro fixture

This concrete three-level family of rules exercises actual branching output:
`m2` produces two `m1` calls, each `m1` produces two `m0` calls, and `m0`
produces an inert atom. It is a finite witness for terminating duplication;
the depth-parametric size bound and generated-binder variant remain future
work.
-/

private def branchingHead0 : Atom := ⟨"m0", none, 100⟩
private def branchingHead1 : Atom := ⟨"m1", none, 101⟩
private def branchingHead2 : Atom := ⟨"m2", none, 102⟩
private def branchingCall0 : Tree := .list [.atom {branchingHead0 with origin := some 0}]
private def branchingCall1 : Tree := .list [.atom {branchingHead1 with origin := some 0}]
private def branchingCall2 : Tree := .list [.atom {branchingHead2 with origin := some 0}]
private def branchingTemplateCall0 : Tree := .list [.atom branchingHead0]
private def branchingTemplateCall1 : Tree := .list [.atom branchingHead1]
private def branchingDone : Tree := .atom ⟨"done", some 0, 900⟩
private def branchingRule (head : Atom) (template : Tree) : Tree :=
  .list [.list [.atom head], .atom head, .atom head, template]
private def branchingRule0 : Tree := branchingRule branchingHead0
  (.atom ⟨"done", none, 900⟩)
private def branchingRule1 : Tree := branchingRule branchingHead1
  (.list [branchingTemplateCall0, branchingTemplateCall0])
private def branchingRule2 : Tree := branchingRule branchingHead2
  (.list [branchingTemplateCall1, branchingTemplateCall1])
private def terminatingBranchingRules : List (Nat × Tree) :=
  [(0, branchingRule0), (0, branchingRule1), (0, branchingRule2)]

theorem branchingStep0_accepted :
    ExpansionCertificate.checkStep terminatingBranchingRules 0 8 200 200
      branchingRule0 branchingCall0 branchingDone = true := by
  decide

theorem branchingStep1_accepted :
    ExpansionCertificate.checkStep terminatingBranchingRules 0 8 200 200
      branchingRule1 branchingCall1 (.list [branchingCall0, branchingCall0]) = true := by
  decide

theorem branchingStep2_accepted :
    ExpansionCertificate.checkStep terminatingBranchingRules 0 8 200 200
      branchingRule2 branchingCall2 (.list [branchingCall1, branchingCall1]) = true := by
  decide

private theorem branchingPair (rules : List (Nat × Tree)) {source target : Tree}
    (first : CExpansion.Expands rules source target)
    (second : CExpansion.Expands rules source target) :
    CExpansion.Expands rules (.list [source, source]) (.list [target, target]) := by
  exact .cons first (.cons second (.refl (.list [])))

private theorem branchingStep_expands
    (origin fuel fresh final : Nat) (rule input output : Tree)
    (accepted : ExpansionCertificate.checkStep terminatingBranchingRules origin fuel
      fresh final rule input output = true) :
    CExpansion.Expands terminatingBranchingRules input output := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  exact .macroStep origin fuel fresh final rule input template output holes
    member matched copied

def branchingExpanded0 : Tree := branchingDone
def branchingExpanded1 : Tree := .list [branchingExpanded0, branchingExpanded0]
def branchingExpanded2 : Tree := .list [branchingExpanded1, branchingExpanded1]

theorem terminatingBranchingMacro_expands_to_four_leaves :
    CExpansion.Expands terminatingBranchingRules branchingCall2 branchingExpanded2 := by
  have step2 := branchingStep_expands 0 8 200 200 branchingRule2 branchingCall2
    (.list [branchingCall1, branchingCall1]) branchingStep2_accepted
  have step1 := branchingStep_expands 0 8 200 200 branchingRule1 branchingCall1
    (.list [branchingCall0, branchingCall0]) branchingStep1_accepted
  have step0 := branchingStep_expands 0 8 200 200 branchingRule0 branchingCall0
    branchingDone branchingStep0_accepted
  have expand1 : CExpansion.Expands terminatingBranchingRules branchingCall1
      branchingExpanded1 := by
    exact .trans step1 (branchingPair terminatingBranchingRules step0 step0)
  exact .trans step2 (branchingPair terminatingBranchingRules expand1 expand1)

def terminatingBranchingDAG1 : SharedDAGCertificate :=
  ⟨[.macroStep 0 8 200 200 branchingRule0 branchingCall0 branchingDone,
    .macroStep 0 8 200 200 branchingRule1 branchingCall1
      (.list [branchingCall0, branchingCall0]),
    .congList [] [branchingCall0] 0,
    .congList [branchingDone] [] 0,
    .trans 1 2,
    .trans 4 3]⟩

theorem terminatingBranchingDAG1_accepted :
    checkSharedDAG terminatingBranchingRules terminatingBranchingDAG1 = true := by
  decide

theorem terminatingBranchingDAG1_unfolded_tree_accepted :
    ∃ certificate,
      unfoldSharedDAGCertificate terminatingBranchingDAG1 = some certificate ∧
      ExpansionCertificate.check terminatingBranchingRules certificate = true := by
  obtain ⟨_, _, treeCertificate, _verified, unfolded, _sourceEq, _targetEq, accepted⟩ :=
    checkSharedDAG_unfolded_legacy_check terminatingBranchingRules
      terminatingBranchingDAG1 terminatingBranchingDAG1_accepted
  exact ⟨treeCertificate, unfolded, accepted⟩

end NLisp.ProofSharing
