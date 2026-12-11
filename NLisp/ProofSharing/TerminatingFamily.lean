import NLisp.ProofSharing.SharingFamilies
import NLisp.MacroContractPreservation
import NLisp.TypeArguments

namespace NLisp.ProofSharing

set_option profiler true

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ExpansionCertificate

/-- Unbounded, pairwise-distinct macro names, represented without relying on
numeric string formatting lemmas. -/
def terminatingLevelName : Nat → String
  | 0 => "m"
  | n + 1 => terminatingLevelName n ++ "x"

def terminatingLevelHead (level : Nat) : Atom :=
  ⟨terminatingLevelName level, none, 100 + level⟩

def terminatingLevelCallTemplate (level : Nat) : Tree :=
  .list [.atom (terminatingLevelHead level)]

def terminatingLevelCall (level : Nat) : Tree :=
  .list [.atom {terminatingLevelHead level with origin := some 0}]

def terminatingLevelRule (level : Nat) : Tree :=
  .list [.list [.atom (terminatingLevelHead level)],
    .atom (terminatingLevelHead level), .atom (terminatingLevelHead level),
    match level with
    | 0 => .atom ⟨"done", none, 900⟩
    | n + 1 => .list [terminatingLevelCallTemplate n,
        terminatingLevelCallTemplate n]]

def terminatingRulesThrough (depth : Nat) : List (Nat × Tree) :=
  (List.range (depth + 1)).map (fun level => (0, terminatingLevelRule level))

def terminatingLevelOutput : Nat → Tree
  | 0 => .atom ⟨"done", some 0, 900⟩
  | n + 1 => .list [terminatingLevelCall n, terminatingLevelCall n]

def terminatingExpandedTree : Nat → Tree
  | 0 => .atom ⟨"done", some 0, 900⟩
  | n + 1 => .list [terminatingExpandedTree n, terminatingExpandedTree n]

/-- The macro family is syntactically decreasing: every rule above level zero
introduces only calls at the immediately preceding level. -/
theorem terminatingRule_mem (depth level : Nat) (within : level ≤ depth) :
    (0, terminatingLevelRule level) ∈ terminatingRulesThrough depth := by
  apply List.mem_map.mpr
  refine ⟨level, NLisp.Surface.below_member_range (by omega), rfl⟩

private theorem mem_filterMap_of_mem {α : Type} {β : Type} (f : α → Option β) :
    ∀ {xs : List α} {item : α} {value : β},
      item ∈ xs → f item = some value → value ∈ xs.filterMap f := by
  intro xs
  induction xs with
  | nil => intro item value member _; simp at member
  | cons head tail ih =>
      intro item value member mapped
      rcases List.mem_cons.mp member with same | inTail
      · subst item
        cases selected : f head with
        | none => simp [selected] at mapped
        | some selectedValue =>
            have sameValue : selectedValue = value :=
              Option.some.inj (selected.symm.trans mapped)
            subst value
            simp [List.filterMap, selected]
      · cases selected : f head with
        | none => simpa [List.filterMap, selected] using ih inTail mapped
        | some selectedValue =>
            simp only [List.filterMap, selected, List.mem_cons]
            exact Or.inr (ih inTail mapped)

theorem terminatingMacroName_mem (depth level : Nat) (within : level ≤ depth) :
    terminatingLevelName level ∈ CMacroCopy.macroNames (terminatingRulesThrough depth) := by
  change terminatingLevelName level ∈
    List.filterMap (fun (_, rule) => match rule with
      | .list [.list (.atom head :: _), _, _, _] => some head.name
      | _ => none) (terminatingRulesThrough depth)
  apply mem_filterMap_of_mem
    (fun (_, rule) => match rule with
      | .list [.list (.atom head :: _), _, _, _] => some head.name
      | _ => none)
    (terminatingRule_mem depth level within)
  cases level <;> rfl

private theorem copyMany_empty (macros : List String) (fuel origin fresh : Nat)
    (holes : Holes) (renames : Renames) :
    CMacroCopy.copyManyWithMacros macros (fuel + 1) origin holes renames fresh [] =
      some ([], fresh) := by
  rfl

theorem terminatingCopyCall (depth level : Nat) (within : level ≤ depth)
    (fuel fresh : Nat) :
    CMacroCopy.copyWithMacros (CMacroCopy.macroNames (terminatingRulesThrough depth))
      (fuel + 2) 0 [] [] fresh (terminatingLevelCallTemplate level) =
      some (terminatingLevelCall level, fresh) := by
  apply CMacroCopy.copyWithMacros_preserves_root_macro_call
    (macros := CMacroCopy.macroNames (terminatingRulesThrough depth))
    (fuel := fuel + 1) (origin := 0) (holes := []) (renames := []) (fresh := fresh)
    (final := fresh) (head := terminatingLevelHead level) (arguments := [])
    (copiedArguments := [])
  · unfold List.contains
    exact List.elem_eq_true_of_mem (terminatingMacroName_mem depth level within)
  · rfl
  · exact copyMany_empty _ fuel 0 fresh [] []

theorem terminatingLevelStep_accepted (depth level : Nat) (within : level ≤ depth)
    (fresh : Nat) :
    ExpansionCertificate.checkStep (terminatingRulesThrough depth) 0 5 fresh fresh
      (terminatingLevelRule level) (terminatingLevelCall level)
      (terminatingLevelOutput level) = true := by
  cases level with
  | zero =>
      have memRule := terminatingRule_mem depth 0 (by omega)
      have matched : CExpansion.matchRule (terminatingLevelRule 0)
          (terminatingLevelCall 0) =
            some ([], .atom ⟨"done", none, 900⟩) := by
        simp [CExpansion.matchRule, terminatingLevelRule, terminatingLevelHead,
          terminatingLevelCall, terminatingLevelName, CExpansion.holeEntries]
      have copied : CMacroCopy.copyWithMacros
          (CMacroCopy.macroNames (terminatingRulesThrough depth)) 5 0 [] [] fresh
          (.atom ⟨"done", none, 900⟩) = some (terminatingLevelOutput 0, fresh) := by
        simpa [terminatingLevelOutput, terminatingLevelName] using
          NLisp.MacroContractPreservation.copyWithMacros_literal_fuel_renames
            (CMacroCopy.macroNames (terminatingRulesThrough depth)) 4 0 [] [] fresh
            ⟨"done", none, 900⟩ (by simp [CMacroCopy.lookup]) rfl
      simp [ExpansionCertificate.checkStep, matched, memRule, copied]
  | succ level =>
      have memRule := terminatingRule_mem depth (level + 1) (by omega)
      have copyFirst := terminatingCopyCall depth level (by omega) 1 fresh
      have copySecond := terminatingCopyCall depth level (by omega) 0 fresh
      have copyTail : CMacroCopy.copyManyWithMacros
          (CMacroCopy.macroNames (terminatingRulesThrough depth)) 3 0 [] [] fresh
          [terminatingLevelCallTemplate level] =
          some ([terminatingLevelCall level], fresh) := by
        exact CMacroCopy.copyManyWithMacros_cons_build_succ
          (CMacroCopy.macroNames (terminatingRulesThrough depth)) 2 0 [] [] fresh
          (terminatingLevelCallTemplate level) [] (terminatingLevelCall level) []
          fresh fresh (by simpa using copySecond) (by exact copyMany_empty _ 1 0 fresh [] [])
      have copyPair : CMacroCopy.copyManyWithMacros
          (CMacroCopy.macroNames (terminatingRulesThrough depth)) 4 0 [] [] fresh
          [terminatingLevelCallTemplate level, terminatingLevelCallTemplate level] =
          some ([terminatingLevelCall level, terminatingLevelCall level], fresh) := by
        exact CMacroCopy.copyManyWithMacros_cons_build_succ
          (CMacroCopy.macroNames (terminatingRulesThrough depth)) 3 0 [] [] fresh
          (terminatingLevelCallTemplate level) [terminatingLevelCallTemplate level]
          (terminatingLevelCall level) [terminatingLevelCall level] fresh fresh
          (by simpa using copyFirst) copyTail
      have copyBody : CMacroCopy.copyWithMacros
          (CMacroCopy.macroNames (terminatingRulesThrough depth)) 5 0 [] [] fresh
          (.list [terminatingLevelCallTemplate level, terminatingLevelCallTemplate level]) =
          some (.list [terminatingLevelCall level, terminatingLevelCall level], fresh) := by
        rw [show CMacroCopy.copyWithMacros
            (CMacroCopy.macroNames (terminatingRulesThrough depth)) 5 0 [] [] fresh
            (.list [terminatingLevelCallTemplate level, terminatingLevelCallTemplate level]) =
            (CMacroCopy.operations
              (CMacroCopy.macroNames (terminatingRulesThrough depth)) 5).copy
              0 [] [] fresh
              (.list [terminatingLevelCallTemplate level, terminatingLevelCallTemplate level])
            by rfl]
        have headSafe : CMacroCopy.counterNeutralListHead
            (CMacroCopy.macroNames (terminatingRulesThrough depth))
            [terminatingLevelCallTemplate level, terminatingLevelCallTemplate level] = true := rfl
        rw [CMacroCopy.copyNeutralList_uses_copyMany _ 4 0 [] [] fresh _ headSafe]
        have copyPair' : (CMacroCopy.operations
            (CMacroCopy.macroNames (terminatingRulesThrough depth)) 4).copyMany
            0 [] [] fresh [terminatingLevelCallTemplate level,
              terminatingLevelCallTemplate level] =
            some ([terminatingLevelCall level, terminatingLevelCall level], fresh) := by
          simpa [CMacroCopy.copyManyWithMacros] using copyPair
        rw [copyPair']
        rfl
      have matched : CExpansion.matchRule (terminatingLevelRule (level + 1))
          (terminatingLevelCall (level + 1)) =
            some ([], .list [terminatingLevelCallTemplate level,
              terminatingLevelCallTemplate level]) := by
        simp [CExpansion.matchRule, terminatingLevelRule, terminatingLevelHead,
          terminatingLevelCall, terminatingLevelName, CExpansion.holeEntries]
      simp [ExpansionCertificate.checkStep, matched, memRule, copyBody,
        terminatingLevelOutput]

theorem terminatingLevelStep_expands (depth level : Nat) (within : level ≤ depth)
    (fresh : Nat) :
    CExpansion.Expands (terminatingRulesThrough depth)
      (terminatingLevelCall level) (terminatingLevelOutput level) := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound
      (terminatingLevelStep_accepted depth level within fresh)
  exact CExpansion.Expands.macroStep 0 5 fresh fresh
    (terminatingLevelRule level) (terminatingLevelCall level) template
    (terminatingLevelOutput level) holes member matched copied

/-- For any fixed rule environment containing all levels through `depth`, each
call terminates by expanding twice into the previous level. -/
theorem terminatingLevelExpansion (depth level : Nat) (within : level ≤ depth)
    (fresh : Nat) :
    CExpansion.Expands (terminatingRulesThrough depth)
      (terminatingLevelCall level) (terminatingExpandedTree level) := by
  induction level generalizing depth with
  | zero =>
      simpa [terminatingExpandedTree, terminatingLevelOutput] using
        terminatingLevelStep_expands depth 0 (by omega) fresh
  | succ level ih =>
      have rootStep := terminatingLevelStep_expands depth (level + 1) (by omega) fresh
      have lower : level ≤ depth := by omega
      have childExpansion := ih depth lower
      simpa [terminatingExpandedTree, terminatingLevelOutput] using
        CExpansion.Expands.trans rootStep
          (.cons childExpansion (.cons childExpansion (.refl (.list []))))

/-- A program with rules through level `d` has a terminating expansion from
its top-level macro call to a full binary tree of inert atoms. -/
theorem terminatingMacroFamily_expands (depth : Nat) :
    CExpansion.Expands (terminatingRulesThrough depth)
      (terminatingLevelCall depth) (terminatingExpandedTree depth) :=
  terminatingLevelExpansion depth depth (Nat.le_refl depth) 0

/-- Depth `d` expands to a full binary tree with `2^d` inert leaves. -/
noncomputable def terminatingInertLeafCount : Tree → Nat :=
  Tree.rec
    (motive_1 := fun _ => Nat)
    (motive_2 := fun _ => Nat)
    (fun atom => if atom.name = "done" then 1 else 0)
    (fun _ children => children)
    0
    (fun _ _ head tail => head + tail)

theorem terminatingExpandedTree_leafCount (depth : Nat) :
    terminatingInertLeafCount (terminatingExpandedTree depth) = 2 ^ depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      change terminatingInertLeafCount (terminatingExpandedTree depth) +
        (terminatingInertLeafCount (terminatingExpandedTree depth) + 0) =
          2 ^ (depth + 1)
      rw [ih]
      simp only [Nat.pow_succ]
      omega

theorem terminatingExpandedTree_leafCount_le_nodes :
    ∀ depth, terminatingInertLeafCount (terminatingExpandedTree depth) ≤
      NLisp.CMacroCopy.treeNodeCount (terminatingExpandedTree depth)
  | 0 => by decide
  | depth + 1 => by
      have ih := terminatingExpandedTree_leafCount_le_nodes depth
      change terminatingInertLeafCount
          (.list [terminatingExpandedTree depth, terminatingExpandedTree depth]) ≤
        NLisp.CMacroCopy.treeNodeCount
          (.list [terminatingExpandedTree depth, terminatingExpandedTree depth])
      have nodePairEq : NLisp.CMacroCopy.treeNodeCount
            (.list [terminatingExpandedTree depth, terminatingExpandedTree depth]) =
          NLisp.CMacroCopy.treeNodeCount (terminatingExpandedTree depth) +
            NLisp.CMacroCopy.treeNodeCount (terminatingExpandedTree depth) + 1 := by
        simp [NLisp.CMacroCopy.treeNodeCount_list,
          NLisp.CMacroCopy.treeListNodeCount, NLisp.CMacroCopy.treeNodeCount]
      change terminatingInertLeafCount (terminatingExpandedTree depth) +
          terminatingInertLeafCount (terminatingExpandedTree depth) ≤ _
      rw [nodePairEq]
      exact Nat.le_trans (Nat.add_le_add ih ih) (by omega)

private theorem terminating_mem_append_right {α : Type} (left right : List α)
    (item : α) (member : item ∈ right) : item ∈ left ++ right := by
  induction left with
  | nil => simpa using member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons]
      exact Or.inr ih

/-- A certificate table for the terminating branching family. Each level adds
one checked macro step and uses the already checked summary for the previous
level twice, once in each child position. The checker stores concrete tree
endpoints, so this is a correctness bridge and not yet a compressed-size
bound for the exponentially growing targets. -/
def terminatingFamilyDAGEntries : Nat → List SharedDAGEntry
  | 0 => [.macroStep 0 5 0 0 (terminatingLevelRule 0)
      (terminatingLevelCall 0) (terminatingLevelOutput 0)]
  | level + 1 => terminatingFamilyDAGEntries level ++
      [.macroStep 0 5 0 0 (terminatingLevelRule (level + 1))
          (terminatingLevelCall (level + 1)) (terminatingLevelOutput (level + 1)),
        .congList [] [terminatingLevelCall level] (5 * level),
        .congList [terminatingExpandedTree level] [] (5 * level),
        .trans (5 * level + 1) (5 * level + 2),
        .trans (5 * level + 4) (5 * level + 3)]

def terminatingFamilyDAG (depth : Nat) : SharedDAGCertificate :=
  ⟨terminatingFamilyDAGEntries depth⟩

private theorem terminatingFamily_reuses_previous_tree (depth : Nat) :
    SharedDAGEntry.congList [terminatingExpandedTree depth] [] (5 * depth) ∈
      terminatingFamilyDAGEntries (depth + 1) := by
  change _ ∈ terminatingFamilyDAGEntries depth ++ _
  exact terminating_mem_append_right _ _ _ (by simp)

private theorem sharedDAGEntry_member_le_fold
    (entries : List SharedDAGEntry) (entry : SharedDAGEntry)
    (member : entry ∈ entries) :
    sharedDAGEntryBits entry ≤
      entries.foldr (fun item rest => sharedDAGEntryBits item + rest) 1 := by
  induction entries with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.foldr]
      rcases List.mem_cons.mp member with same | inTail
      · subst head
        omega
      · have tailBound := ih inTail
        omega

private theorem reusedChildContext_charges_full_tree (tree : Tree) (index : Nat) :
    NLisp.CMacroCopy.treeNodeCount tree ≤
      sharedDAGEntryBits (.congList [tree] [] index) := by
  have treeListBound := NLisp.CertificateSize.treeListNodeCount_le_treeListBits [tree]
  change NLisp.CMacroCopy.treeNodeCount tree ≤ NLisp.CertificateSize.treeListBits [tree]
    at treeListBound
  simp only [sharedDAGEntryBits]
  omega

/-- Under the current concrete-endpoint encoding, the terminating branching
family's shared table still stores at least the full previous-level tree as
context payload. Thus this exact-environment DAG format cannot give a
polynomial-size certificate for this output family, despite reusing the prior
derivation summary. This lower bound motivates symbolic endpoints in the
generalized interface-aware checker. -/
theorem terminatingFamilyDAG_bits_ge_previous_tree (depth : Nat) :
    NLisp.CMacroCopy.treeNodeCount (terminatingExpandedTree depth) ≤
      sharedDAGBits (terminatingFamilyDAG (depth + 1)) := by
  have entryMember := terminatingFamily_reuses_previous_tree depth
  have payloadBound := reusedChildContext_charges_full_tree
    (terminatingExpandedTree depth) (5 * depth)
  have foldBound := sharedDAGEntry_member_le_fold
    (terminatingFamilyDAGEntries (depth + 1))
    (.congList [terminatingExpandedTree depth] [] (5 * depth)) entryMember
  change NLisp.CMacroCopy.treeNodeCount (terminatingExpandedTree depth) ≤
    NLisp.CertificateSize.naturalBits (terminatingFamilyDAGEntries (depth + 1)).length +
      (terminatingFamilyDAGEntries (depth + 1)).foldr
        (fun item rest => sharedDAGEntryBits item + rest) 1
  exact Nat.le_trans payloadBound
    (Nat.le_trans foldBound (Nat.le_add_left _ _))

theorem terminatingFamilyDAG_bits_ge_leaf_count (depth : Nat) :
    2 ^ depth ≤ sharedDAGBits (terminatingFamilyDAG (depth + 1)) := by
  have leafBound := terminatingExpandedTree_leafCount depth
  have treeBound := terminatingExpandedTree_leafCount_le_nodes depth
  exact Nat.le_trans (by simpa [leafBound] using treeBound)
    (terminatingFamilyDAG_bits_ge_previous_tree depth)

end NLisp.ProofSharing
