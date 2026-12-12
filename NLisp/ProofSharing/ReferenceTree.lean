import NLisp.ProofSharing.RuleTransport

/-! # Recursive reference-only bodies for C copier transport

This module defines the structural side conditions needed to extend the
existing flat and unary-nested reference theorems to arbitrary finite trees.
It deliberately records ordinary-list dispatch at every list node, so macro
calls and special-form dispatch are not silently treated as congruence.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.CExpansion
open NLisp.MacroContractPreservation

/-- A tree is safe for ordinary reference transport when every atom resolves
through the current rename environment and every list selects the ordinary
list-copy branch of the production copier. -/
noncomputable def ReferenceTreeSafe (macros : List String) (renames : Renames) :
    Tree → Prop :=
  Tree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => ∃ renamed, lookup atom.name renames = some renamed)
    (fun items children => counterNeutralListHead macros items = true ∧ children)
    True
    (fun _ _ head tail => head ∧ tail)

/-- The list-level companion of `ReferenceTreeSafe`. -/
noncomputable def ReferenceTreesSafe (macros : List String) (renames : Renames) :
    List Tree → Prop :=
  Tree.rec_1
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => ∃ renamed, lookup atom.name renames = some renamed)
    (fun items children => counterNeutralListHead macros items = true ∧ children)
    True
    (fun _ _ head tail => head ∧ tail)

/-- Source-side condition for arbitrary binder-generated reference bodies:
all atom names come from the copied pattern, and each list takes the ordinary
dispatch branch. -/
noncomputable def PatternReferenceTreeSafe (macros : List String)
    (sources : List Atom) : Tree → Prop :=
  Tree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => atom.name ∈ sources.map Atom.name)
    (fun items children => counterNeutralListHead macros items = true ∧ children)
    True
    (fun _ _ head tail => head ∧ tail)

noncomputable def PatternReferenceTreesSafe (macros : List String)
    (sources : List Atom) : List Tree → Prop :=
  Tree.rec_1
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun atom => atom.name ∈ sources.map Atom.name)
    (fun items children => counterNeutralListHead macros items = true ∧ children)
    True
    (fun _ _ head tail => head ∧ tail)

theorem patternReferenceSafe_implies_referenceSafe
    (macros : List String) (sources : List Atom) (renames : Renames)
    (trees : List Tree)
    (resolve : ∀ name, name ∈ sources.map Atom.name →
      ∃ renamed, lookup name renames = some renamed)
    (safe : PatternReferenceTreesSafe macros sources trees) :
    ReferenceTreesSafe macros renames trees := by
  let treeMotive := fun tree : Tree =>
    PatternReferenceTreeSafe macros sources tree → ReferenceTreeSafe macros renames tree
  let listMotive := fun items : List Tree =>
    PatternReferenceTreesSafe macros sources items → ReferenceTreesSafe macros renames items
  exact Tree.rec_1 (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun atom member => resolve atom.name member)
    (fun items childrenIH safe => by
      rcases safe with ⟨dispatch, childrenSafe⟩
      exact ⟨dispatch, childrenIH childrenSafe⟩)
    (by intro; trivial)
    (fun head tail headIH tailIH safe => by
      rcases safe with ⟨headSafe, tailSafe⟩
      exact ⟨headIH headSafe, tailIH tailSafe⟩)
    trees safe

theorem patternReferenceTreeSafe_implies_referenceTreeSafe
    (macros : List String) (sources : List Atom) (renames : Renames)
    (tree : Tree)
    (resolve : ∀ name, name ∈ sources.map Atom.name →
      ∃ renamed, lookup name renames = some renamed)
    (safe : PatternReferenceTreeSafe macros sources tree) :
    ReferenceTreeSafe macros renames tree := by
  let treeMotive := fun item : Tree =>
    PatternReferenceTreeSafe macros sources item → ReferenceTreeSafe macros renames item
  let listMotive := fun items : List Tree =>
    PatternReferenceTreesSafe macros sources items → ReferenceTreesSafe macros renames items
  exact Tree.rec (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun atom member => resolve atom.name member)
    (fun items childrenIH safe => by
      rcases safe with ⟨dispatch, childrenSafe⟩
      exact ⟨dispatch, childrenIH childrenSafe⟩)
    (fun _ => trivial)
    (fun head tail headIH tailIH safe => by
      rcases safe with ⟨headSafe, tailSafe⟩
      exact ⟨headIH headSafe, tailIH tailSafe⟩)
    tree safe

mutual
  inductive ReferenceCopyTree (macros : List String) (renames : Renames) :
      Tree → Tree → Prop where
    | atom (source renamed : Atom)
        (resolved : lookup source.name renames = some renamed) :
        ReferenceCopyTree macros renames (.atom source)
          (.atom ⟨renamed.name, source.origin, renamed.token⟩)
    | list (sources copies : List Tree)
        (dispatch : counterNeutralListHead macros sources = true)
        (children : ReferenceCopyTrees macros renames sources copies) :
        ReferenceCopyTree macros renames (.list sources) (.list copies)

  inductive ReferenceCopyTrees (macros : List String) (renames : Renames) :
      List Tree → List Tree → Prop where
    | nil : ReferenceCopyTrees macros renames [] []
    | cons (source target : Tree) (sources targets : List Tree)
        (head : ReferenceCopyTree macros renames source target)
        (tail : ReferenceCopyTrees macros renames sources targets) :
        ReferenceCopyTrees macros renames (source :: sources) (target :: targets)
end

mutual
  theorem ReferenceCopyTree.sourceSafe
      {macros : List String} {renames : Renames} {source target : Tree}
      (relation : ReferenceCopyTree macros renames source target) :
      ReferenceTreeSafe macros renames source := by
    cases relation with
    | atom source renamed resolved => exact ⟨renamed, resolved⟩
    | list sources targets dispatch children =>
        exact ⟨dispatch, ReferenceCopyTrees.sourcesSafe children⟩

  theorem ReferenceCopyTrees.sourcesSafe
      {macros : List String} {renames : Renames} {sources targets : List Tree}
      (relation : ReferenceCopyTrees macros renames sources targets) :
      ReferenceTreesSafe macros renames sources := by
    cases relation with
    | nil => trivial
    | cons source target sources targets head tail =>
        exact ⟨ReferenceCopyTree.sourceSafe head,
          ReferenceCopyTrees.sourcesSafe tail⟩
end

mutual
  /-- A reference-copy list relation preserves a selected child. -/
  theorem ReferenceCopyTrees.get?_correspondence
      {macros : List String} {renames : Renames}
      {sources targets : List Tree}
      (relation : ReferenceCopyTrees macros renames sources targets)
      (index : Nat) (source : Tree)
      (selected : sources.get? index = some source) :
      ∃ target, targets.get? index = some target ∧
        ReferenceCopyTree macros renames source target := by
    cases relation with
    | nil => simp at selected
    | cons sourceHead targetHead sourceTail targetTail headRelation tailRelation =>
        cases index with
        | zero =>
            simp only [List.get?] at selected
            have sourceEq := Option.some.inj selected
            subst source
            exact ⟨targetHead, by simp, headRelation⟩
        | succ index =>
            simp only [List.get?] at selected
            obtain ⟨target, targetSelected, childRelation⟩ :=
              ReferenceCopyTrees.get?_correspondence tailRelation index source selected
            exact ⟨target, by simpa using targetSelected, childRelation⟩

  /-- A reference-copy relation preserves a selected path and resolves the
  selected atom's name in the same environment. -/
  theorem ReferenceCopyTree.treeAtPath_correspondence
      {macros : List String} {renames : Renames}
      {source target : Tree} (relation : ReferenceCopyTree macros renames source target)
      (path : List Nat) (atom : Atom)
      (selected : NLisp.CExpansion.treeAtPath source path = some (.atom atom)) :
      ∃ renamed, lookup atom.name renames = some renamed ∧
        NLisp.CExpansion.treeAtPath target path =
          some (.atom ⟨renamed.name, atom.origin, renamed.token⟩) := by
    cases path with
    | nil =>
        cases relation with
        | atom sourceAtom renamed resolved =>
            simp only [NLisp.CExpansion.treeAtPath] at selected
            have sourceEq : sourceAtom = atom := by
              have equal := Option.some.inj selected
              exact Tree.atom.inj equal
            subst sourceAtom
            exact ⟨renamed, resolved, by simp [NLisp.CExpansion.treeAtPath]⟩
        | list sources targets dispatch children =>
            simp [NLisp.CExpansion.treeAtPath] at selected
    | cons index rest =>
        cases relation with
        | atom sourceAtom renamed resolved =>
            simp [NLisp.CExpansion.treeAtPath] at selected
        | list sources targets dispatch children =>
            simp only [NLisp.CExpansion.treeAtPath] at selected
            cases sourceSelected : sources.get? index with
            | none => simp [sourceSelected] at selected
            | some sourceChild =>
                simp [NLisp.CExpansion.treeAtPath, sourceSelected] at selected
                obtain ⟨targetChild, targetSelected, childRelation⟩ :=
                  ReferenceCopyTrees.get?_correspondence children index sourceChild
                    sourceSelected
                obtain ⟨renamed, nameResolved, pathSelected⟩ :=
                  ReferenceCopyTree.treeAtPath_correspondence childRelation rest atom selected
                refine ⟨renamed, nameResolved, ?_⟩
                simp [NLisp.CExpansion.treeAtPath, targetSelected, pathSelected]
end

def macroCallChain : List Atom → Tree → Tree
  | [], terminal => terminal
  | head :: tail, terminal =>
      .list [.atom head, macroCallChain tail terminal]

def macroCallChainOutput (origin : Nat) : List Atom → Tree → Tree
  | [], terminal => terminal
  | head :: tail, terminal =>
      .list [.atom { head with origin := some origin },
        macroCallChainOutput origin tail terminal]

/-- General atom trees are admissible when every list chooses ordinary
congruence. Atoms need no extra side condition: the copier's rename, hole, and
literal branches are exhaustive. -/
noncomputable def NeutralCopyTreeSafe (macros : List String) : Tree → Prop :=
  Tree.rec
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun _ => True)
    (fun items children => counterNeutralListHead macros items = true ∧ children)
    True
    (fun _ _ head tail => head ∧ tail)

noncomputable def NeutralCopyTreesSafe (macros : List String) : List Tree → Prop :=
  Tree.rec_1
    (motive_1 := fun _ => Prop)
    (motive_2 := fun _ => Prop)
    (fun _ => True)
    (fun items children => counterNeutralListHead macros items = true ∧ children)
    True
    (fun _ _ head tail => head ∧ tail)

theorem referenceTreeSafe_implies_neutralCopyTreeSafe
    (macros : List String) (renames : Renames) (tree : Tree)
    (safe : ReferenceTreeSafe macros renames tree) :
    NeutralCopyTreeSafe macros tree := by
  let treeMotive := fun item : Tree =>
    ReferenceTreeSafe macros renames item → NeutralCopyTreeSafe macros item
  let listMotive := fun items : List Tree =>
    ReferenceTreesSafe macros renames items → NeutralCopyTreesSafe macros items
  exact Tree.rec (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun _ _ => True.intro)
    (fun items childrenIH safe => by
      rcases safe with ⟨dispatch, childrenSafe⟩
      exact ⟨dispatch, childrenIH childrenSafe⟩)
    (by intro; trivial)
    (fun head tail headIH tailIH safe => by
      rcases safe with ⟨headSafe, tailSafe⟩
      exact ⟨headIH headSafe, tailIH tailSafe⟩)
    tree safe

mutual
  inductive CopierCopyTree (macros : List String) (holes : Holes)
      (renames : Renames) (origin : Nat) : Tree → Tree → Prop where
    | renamedAtom (source renamed : Atom)
        (found : lookup source.name renames = some renamed) :
        CopierCopyTree macros holes renames origin (.atom source)
          (.atom ⟨renamed.name, source.origin, renamed.token⟩)
    | holeAtom (source : Atom) (captured : Tree)
        (renameMiss : lookup source.name renames = none)
        (holeFound : lookup source.name holes = some captured) :
        CopierCopyTree macros holes renames origin (.atom source) captured
    | literalAtom (source : Atom)
        (renameMiss : lookup source.name renames = none)
        (holeMiss : lookup source.name holes = none) :
        CopierCopyTree macros holes renames origin (.atom source)
          (.atom { source with origin := some origin })
    | ordinaryList (sources copies : List Tree)
        (dispatch : counterNeutralListHead macros sources = true)
        (children : CopierCopyTrees macros holes renames origin sources copies) :
        CopierCopyTree macros holes renames origin (.list sources) (.list copies)
    | macroCall (head : Atom) (arguments copies : List Tree)
        (known : macros.contains head.name = true)
        (notSubstituted : (lookup head.name holes).isNone = true)
        (children : CopierCopyTrees macros holes renames origin arguments copies) :
        CopierCopyTree macros holes renames origin (.list (.atom head :: arguments))
          (.list (.atom { head with origin := some origin } :: copies))

  inductive CopierCopyTrees (macros : List String) (holes : Holes)
      (renames : Renames) (origin : Nat) : List Tree → List Tree → Prop where
    | nil : CopierCopyTrees macros holes renames origin [] []
    | cons (source target : Tree) (sources targets : List Tree)
        (head : CopierCopyTree macros holes renames origin source target)
        (tail : CopierCopyTrees macros holes renames origin sources targets) :
        CopierCopyTrees macros holes renames origin (source :: sources) (target :: targets)
end

mutual
  /-- A copier relation on a reference-safe tree is rename-only. -/
  theorem CopierCopyTree.referenceTree
      {macros : List String} {holes : Holes} {renames : Renames} {origin : Nat}
      {source target : Tree}
      (relation : CopierCopyTree macros holes renames origin source target)
      (safe : ReferenceTreeSafe macros renames source) :
      ReferenceCopyTree macros renames source target := by
    cases relation with
    | renamedAtom source renamed found =>
        exact ReferenceCopyTree.atom source renamed found
    | holeAtom source captured renameMiss holeFound =>
        rcases safe with ⟨renamed, renameFound⟩
        simp [renameFound] at renameMiss
    | literalAtom source renameMiss holeMiss =>
        rcases safe with ⟨renamed, renameFound⟩
        simp [renameFound] at renameMiss
    | ordinaryList sources targets dispatch children =>
        rcases safe with ⟨_safeDispatch, safeChildren⟩
        exact ReferenceCopyTree.list sources targets dispatch
          (CopierCopyTrees.referenceTrees children safeChildren)
    | macroCall head arguments targets known notSubstituted children =>
        change counterNeutralListHead macros (.atom head :: arguments) = true ∧ _ at safe
        simp [counterNeutralListHead, known] at safe

  theorem CopierCopyTrees.referenceTrees
      {macros : List String} {holes : Holes} {renames : Renames} {origin : Nat}
      {sources targets : List Tree}
      (relation : CopierCopyTrees macros holes renames origin sources targets)
      (safe : ReferenceTreesSafe macros renames sources) :
      ReferenceCopyTrees macros renames sources targets := by
    cases relation with
    | nil => exact ReferenceCopyTrees.nil
    | cons source target sources targets headRelation tailRelation =>
        rcases safe with ⟨headSafe, tailSafe⟩
        exact ReferenceCopyTrees.cons source target sources targets
          (CopierCopyTree.referenceTree headRelation headSafe)
          (CopierCopyTrees.referenceTrees tailRelation tailSafe)
end

/-- Specialized boundary evidence for a copied `let`: unlike the structural
tree relation, this record permits the body relation to use the extended
rename environment and carries the verified sequential binder profile. -/
structure CopierLetCopyEvidence (macros : List String) (holes : Holes)
    (renames : Renames) (origin : Nat) (head : Atom) (bindings : List Tree)
    (body output : Tree) where
  names : List String
  bindingCopies : List Tree
  localNames : Renames
  bodyCopy : Tree
  fuel : Nat
  fresh : Nat
  middle : Nat
  advance : Nat
  headIsLet : head.name = "let"
  headNotMacro : macros.contains "let" = false
  headNotHole : lookup "let" holes = none
  namesMatch : bindingNames bindings = some names
  namesDistinct : Lexical.distinctNames names = true
  profile : CounterAdvancingBindingsAt macros holes bindings advance
  bindingsCopied : copyBindingsWithMacros macros fuel origin holes renames renames
    fresh bindings = some (bindingCopies, localNames, middle)
  bodyRelation : CopierCopyTree macros holes localNames origin body bodyCopy
  outputShape : output = .list [.atom head, .list bindingCopies, bodyCopy]

/-- A reference that is the entire body of a copied `let` is resolved in the
actual extended rename environment. If that entry realizes an abstract
binding, the copied body is exactly its abstract realization. This is the
body-side half of the let interface bridge; associating a particular source
binding name with an interface offset remains a separate obligation. -/
theorem let_atom_body_reference_realizes_binding
    {macros : List String} {holes : Holes} {localNames : Renames} {origin : Nat}
    (instantiation : BindingInstantiation) (reference : Atom) (bodyCopy : Tree)
    (binding : AbstractBinding) (renameTarget : Atom)
    (relation : CopierCopyTree macros holes localNames origin (.atom reference) bodyCopy)
    (renameFound : lookup reference.name localNames = some renameTarget)
    (bindingRealized : instantiation.realize binding = renameTarget.token) :
    bodyCopy = .atom (realizeAtom instantiation
      ⟨renameTarget.name, reference.origin, binding⟩) := by
  cases relation with
  | renamedAtom source emitted found =>
      have emittedEq : emitted = renameTarget := Option.some.inj (found.symm.trans renameFound)
      subst emitted
      simp [realizeAtom, bindingRealized]
  | holeAtom source captured renameMiss holeFound =>
      simp [renameFound] at renameMiss
  | literalAtom source renameMiss holeMiss =>
      simp [renameFound] at renameMiss

/-- The same reference fact directly from a successful let-dispatch record. -/
theorem CopierLetCopyEvidence.atom_body_reference_realizes_binding
    {macros : List String} {holes : Holes} {renames : Renames} {origin : Nat}
    {head : Atom} {bindings : List Tree} {body output : Tree}
    (evidence : CopierLetCopyEvidence macros holes renames origin head bindings body output)
    (instantiation : BindingInstantiation) (reference : Atom)
    (binding : AbstractBinding) (renameTarget : Atom)
    (bodyIsReference : body = .atom reference)
    (renameFound : lookup reference.name evidence.localNames = some renameTarget)
    (bindingRealized : instantiation.realize binding = renameTarget.token) :
    evidence.bodyCopy = .atom (realizeAtom instantiation
      ⟨renameTarget.name, reference.origin, binding⟩) := by
  have relation : CopierCopyTree macros holes evidence.localNames origin
      (.atom reference) evidence.bodyCopy := by
    rw [← bodyIsReference]
    exact evidence.bodyRelation
  exact let_atom_body_reference_realizes_binding instantiation reference evidence.bodyCopy
    binding renameTarget relation renameFound bindingRealized

/-- Compose a checked atom-name let schedule with the actual final rename
environment and the copied-body relation. Every same-spelled body reference
to one of the distinct source binders is realized at that binder's generated
offset, including non-contiguous offsets caused by allocating initializers. -/
theorem CopierLetCopyEvidence.atom_body_reference_realizes_generated
    {macros : List String} {holes : Holes} {renames : Renames} {origin : Nat}
    {head : Atom} {bindings : List Tree} {body output : Tree}
    (evidence : CopierLetCopyEvidence macros holes renames origin head bindings body output)
    (checked : CheckedBindingSchedule macros holes bindings)
    {sources : List Atom}
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (instantiation : BindingInstantiation)
    (baseMatches : instantiation.freshBase = evidence.fresh)
    (reference : Atom) (bodyIsReference : body = .atom reference)
    (nameMember : reference.name ∈ sources.map Atom.name) :
    ∃ binder offset,
      lookup reference.name evidence.localNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      binder.token = instantiateGeneratedToken evidence.fresh offset ∧
      offset < checked.totalAdvance ∧
      evidence.bodyCopy = .atom (realizeAtom instantiation
        ⟨binder.name, reference.origin, .generated offset⟩) := by
  obtain ⟨binder, offset, renameFound, offsetMember, tokenEq, offsetBound⟩ :=
    copyBindingsWithMacros_atom_environment_generated_lookup macros evidence.fuel
      origin holes renames renames evidence.fresh bindings evidence.bindingCopies
      sources evidence.localNames evidence.middle checked rows distinct
      evidence.bindingsCopied reference.name nameMember
  have generatedRealized : instantiation.realize (.generated offset) = binder.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenEq.symm
  have copiedBody := evidence.atom_body_reference_realizes_binding instantiation
    reference (.generated offset) binder bodyIsReference renameFound generatedRealized
  exact ⟨binder, offset, renameFound, offsetMember, tokenEq, offsetBound, copiedBody⟩

/-- Lift the let binder/reference bridge from an atom-only body to any
reference occurrence at a syntax path. The body must be reference-safe in the
actual let-extended rename environment, so `CopierCopyTree.referenceTree`
preserves the selected path and lookup identity through arbitrary ordinary
list nesting. -/
theorem CopierLetCopyEvidence.body_path_reference_realizes_generated
    {macros : List String} {holes : Holes} {renames : Renames} {origin : Nat}
    {head : Atom} {bindings : List Tree} {body output : Tree}
    (evidence : CopierLetCopyEvidence macros holes renames origin head bindings body output)
    (checked : CheckedBindingSchedule macros holes bindings)
    {sources : List Atom}
    (rows : AtomBindingRows bindings sources)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (instantiation : BindingInstantiation)
    (baseMatches : instantiation.freshBase = evidence.fresh)
    (reference : Atom) (path : List Nat)
    (nameMember : reference.name ∈ sources.map Atom.name)
    (atPath : NLisp.CExpansion.treeAtPath body path = some (.atom reference))
    (bodySafe : ReferenceTreeSafe macros evidence.localNames body) :
    ∃ binder offset,
      lookup reference.name evidence.localNames = some binder ∧
      offset ∈ relativeBindingOffsets checked.schedule ∧
      binder.token = instantiateGeneratedToken evidence.fresh offset ∧
      offset < checked.totalAdvance ∧
      NLisp.CExpansion.treeAtPath evidence.bodyCopy path =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩)) := by
  obtain ⟨binder, offset, lookupGenerated, offsetMember, tokenEq, offsetBound⟩ :=
    copyBindingsWithMacros_atom_environment_generated_lookup macros evidence.fuel
      origin holes renames renames evidence.fresh bindings evidence.bindingCopies
      sources evidence.localNames evidence.middle checked rows distinct
      evidence.bindingsCopied reference.name nameMember
  have referenceRelation : ReferenceCopyTree macros evidence.localNames body
      evidence.bodyCopy :=
    CopierCopyTree.referenceTree evidence.bodyRelation bodySafe
  obtain ⟨renamed, lookupReference, copiedPath⟩ :=
    ReferenceCopyTree.treeAtPath_correspondence referenceRelation path reference atPath
  have sameBinder : renamed = binder :=
    Option.some.inj (lookupReference.symm.trans lookupGenerated)
  subst renamed
  have generatedRealized : instantiation.realize (.generated offset) = binder.token := by
    simpa [BindingInstantiation.realize, baseMatches] using tokenEq.symm
  refine ⟨binder, offset, lookupGenerated, offsetMember, tokenEq, offsetBound, ?_⟩
  simpa [realizeAtom, generatedRealized] using copiedPath

/-! A recursive admissibility predicate that permits both ordinary list
congruence and registered macro-call dispatch. Special-form dispatch is kept
out until its binder/freshness relations are included explicitly. -/
mutual
  inductive MacroAwareCopyTreeSafe (macros : List String) (holes : Holes) :
      Tree → Type where
    | atom (atom : Atom) : MacroAwareCopyTreeSafe macros holes (.atom atom)
    | ordinaryList (items : List Tree)
        (dispatch : counterNeutralListHead macros items = true)
        (children : MacroAwareCopyTreesSafe macros holes items) :
        MacroAwareCopyTreeSafe macros holes (.list items)
    | macroCall (head : Atom) (arguments : List Tree)
        (known : macros.contains head.name = true)
        (notSubstituted : (lookup head.name holes).isNone = true)
        (children : MacroAwareCopyTreesSafe macros holes arguments) :
        MacroAwareCopyTreeSafe macros holes (.list (.atom head :: arguments))

  inductive MacroAwareCopyTreesSafe (macros : List String) (holes : Holes) :
      List Tree → Type where
    | nil : MacroAwareCopyTreesSafe macros holes []
    | cons (head : Tree) (tail : List Tree)
        (headSafe : MacroAwareCopyTreeSafe macros holes head)
        (tailSafe : MacroAwareCopyTreesSafe macros holes tail) :
        MacroAwareCopyTreesSafe macros holes (head :: tail)
end

mutual
  def MacroAwareCopyTreeSafe.toRecursiveMacroCopySource
      (macros : List String) (holes : Holes) (tree : Tree)
      (safe : MacroAwareCopyTreeSafe macros holes tree) :
      RecursiveMacroCopySource macros holes tree := by
    cases safe with
    | atom atom => exact .atom atom
    | ordinaryList items dispatch children =>
        exact .neutralList items dispatch
          (MacroAwareCopyTreesSafe.toRecursiveMacroCopySources macros holes items children)
    | macroCall head arguments known notSubstituted children =>
        exact .macroCall head arguments known notSubstituted
          (MacroAwareCopyTreesSafe.toRecursiveMacroCopySources macros holes arguments children)

  def MacroAwareCopyTreesSafe.toRecursiveMacroCopySources
      (macros : List String) (holes : Holes) (trees : List Tree)
      (safe : MacroAwareCopyTreesSafe macros holes trees) :
      RecursiveMacroCopySources macros holes trees := by
    cases safe with
    | nil => exact .nil
    | cons head tail headSafe tailSafe =>
        exact .cons head tail
          (MacroAwareCopyTreeSafe.toRecursiveMacroCopySource macros holes head headSafe)
          (MacroAwareCopyTreesSafe.toRecursiveMacroCopySources macros holes tail tailSafe)
end

theorem MacroAwareCopyTreeSafe.deriveRecursiveMacroCopySource_succeeds
    (macros : List String) (holes : Holes) (tree : Tree)
    (safe : MacroAwareCopyTreeSafe macros holes tree) :
    (deriveRecursiveMacroCopySource macros holes tree).isSome = true := by
  exact RecursiveMacroCopySource.deriveSucceeds macros holes tree
    (MacroAwareCopyTreeSafe.toRecursiveMacroCopySource macros holes tree safe)

theorem copyWithMacros_dispatch_success_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (tree : Tree) (safe : MacroAwareCopyTreeSafe macros holes tree) :
    ∀ fresh fuel copied final,
      copyWithMacros macros fuel origin holes renames fresh tree =
        some (copied, final) →
      CopierCopyTree macros holes renames origin tree copied ∧ final = fresh := by
  let treeMotive := fun tree : Tree =>
    MacroAwareCopyTreeSafe macros holes tree →
      ∀ fresh fuel copied final,
        copyWithMacros macros fuel origin holes renames fresh tree =
          some (copied, final) →
        CopierCopyTree macros holes renames origin tree copied ∧ final = fresh
  let listMotive := fun items : List Tree =>
    ∀ pre suffix, items = pre ++ suffix →
      MacroAwareCopyTreesSafe macros holes suffix →
      ∀ fresh fuel copies final,
        copyManyWithMacros macros fuel origin holes renames fresh suffix =
          some (copies, final) →
        CopierCopyTrees macros holes renames origin suffix copies ∧ final = fresh
  have recurse := Tree.rec (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun atom _ => by
      intro fresh fuel copied final accepted
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          cases renameResult : lookup atom.name renames with
          | some renamed =>
              simp [copyWithMacros, operations, renameResult] at accepted
              rcases accepted with ⟨valueEq, counterEq⟩
              subst copied
              exact ⟨CopierCopyTree.renamedAtom atom renamed renameResult,
                counterEq.symm⟩
          | none =>
              cases holeResult : lookup atom.name holes with
              | some captured =>
                  simp [copyWithMacros, operations, renameResult, holeResult] at accepted
                  rcases accepted with ⟨valueEq, counterEq⟩
                  subst copied
                  exact ⟨CopierCopyTree.holeAtom atom captured renameResult holeResult,
                    counterEq.symm⟩
              | none =>
                  simp [copyWithMacros, operations, renameResult, holeResult] at accepted
                  rcases accepted with ⟨valueEq, counterEq⟩
                  subst copied
                  exact ⟨CopierCopyTree.literalAtom atom renameResult holeResult,
                    counterEq.symm⟩)
    (fun items childrenIH safe => by
      cases safe with
      | ordinaryList items dispatch childrenSafe =>
          intro fresh fuel copied final accepted
          cases fuel with
          | zero => simp [copyWithMacros, operations] at accepted
          | succ fuel =>
              have accepted' :
                  (operations macros (fuel + 1)).copy origin holes renames fresh
                      (.list items) = some (copied, final) := by
                simpa [copyWithMacros] using accepted
              rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
                items dispatch] at accepted'
              cases childResult : (operations macros fuel).copyMany origin holes renames fresh items
                with
              | none => simp [childResult] at accepted'
              | some result =>
                  rcases result with ⟨children, next⟩
                  simp [childResult] at accepted'
                  rcases accepted' with ⟨valueEq, finalEq⟩
                  have finalNext := finalEq
                  cases valueEq
                  have childCopied :
                      copyManyWithMacros macros fuel origin holes renames fresh items =
                        some (children, next) := by simpa [copyManyWithMacros] using childResult
                  obtain ⟨childrenRelation, nextEq⟩ :=
                    childrenIH [] items rfl childrenSafe fresh fuel children next childCopied
                  subst next
                  exact ⟨CopierCopyTree.ordinaryList items children dispatch childrenRelation,
                    finalNext.trans nextEq⟩
      | macroCall head arguments known notSubstituted childrenSafe =>
          intro fresh fuel copied final accepted
          cases fuel with
          | zero => simp [copyWithMacros, operations] at accepted
          | succ fuel =>
              have accepted' : copyWithMacros macros (fuel + 1) origin holes renames fresh
                  (.list (.atom head :: arguments)) = some (copied, final) := by
                simpa using accepted
              obtain ⟨copies, argumentsCopied, outputShape⟩ :=
                copyWithMacros_root_macro_call_parts macros fuel origin holes renames fresh final
                  head arguments copied known notSubstituted accepted'
              obtain ⟨childrenRelation, counter⟩ :=
                childrenIH [.atom head] arguments rfl childrenSafe fresh fuel
                  copies final argumentsCopied
              rw [outputShape]
              exact ⟨CopierCopyTree.macroCall head arguments copies known notSubstituted
                childrenRelation, counter⟩
        )
    (by
      intro pre suffix split suffixSafe fresh fuel copies final accepted
      cases pre with
      | nil =>
          simp at split
          subst suffix
          cases fuel with
          | zero => simp [copyManyWithMacros, operations] at accepted
          | succ fuel =>
              simp [copyManyWithMacros, operations] at accepted
              rcases accepted with ⟨valueEq, counterEq⟩
              subst copies
              exact ⟨CopierCopyTrees.nil, counterEq.symm⟩
      | cons p ps => simp at split)
    (fun head tail headIH tailIH => by
      intro pre suffix split suffixSafe fresh fuel copies final accepted
      cases pre with
      | nil =>
          simp at split
          subst suffix
          cases suffixSafe with
          | cons _ _ headSafe tailSafe =>
              cases fuel with
              | zero => simp [copyManyWithMacros, operations] at accepted
              | succ fuel =>
                  cases headResult : (operations macros fuel).copy origin holes renames fresh head with
                  | none => simp [copyManyWithMacros, operations, headResult] at accepted
                  | some result =>
                      rcases result with ⟨headCopy, middle⟩
                      cases tailResult : (operations macros fuel).copyMany origin holes renames middle tail
                        with
                      | none => simp [copyManyWithMacros, operations, headResult, tailResult] at accepted
                      | some result =>
                          rcases result with ⟨tailCopies, endCounter⟩
                          simp [copyManyWithMacros, operations, headResult, tailResult] at accepted
                          rcases accepted with ⟨valueEq, finalEq⟩
                          have finalEnd := finalEq
                          subst copies
                          have headCopied : copyWithMacros macros fuel origin holes renames fresh head =
                              some (headCopy, middle) := by simpa [copyWithMacros] using headResult
                          have tailCopied : copyManyWithMacros macros fuel origin holes renames middle tail =
                              some (tailCopies, endCounter) := by simpa [copyManyWithMacros] using tailResult
                          obtain ⟨headRelation, middleEq⟩ :=
                            headIH headSafe fresh fuel headCopy middle headCopied
                          subst middle
                          obtain ⟨tailRelation, endEq⟩ :=
                            tailIH [] tail rfl tailSafe fresh fuel tailCopies endCounter tailCopied
                          subst endCounter
                          exact ⟨CopierCopyTrees.cons head headCopy tail tailCopies
                            headRelation tailRelation, finalEnd.trans endEq⟩
      | cons p ps =>
          simp only [List.cons_append, List.nil_append] at split
          cases split with
          | refl =>
              exact tailIH ps suffix rfl suffixSafe fresh fuel copies final accepted)
    tree safe
  exact recurse

/-- Successful ordinary `let` dispatch factors into a checked binding-copy
schedule and a counter-neutral body relation. The schedule records the exact
fresh-counter advance and leaves the body under the resulting local rename
environment. -/
theorem copyWithMacros_let_dispatch_success_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (advance : Nat)
    (bodySafe : MacroAwareCopyTreeSafe macros holes body)
    (headIsLet : head.name = "let")
    (headNotMacro : macros.contains "let" = false)
    (headNotHole : (lookup "let" holes).isNone = true)
    (profile : CounterAdvancingBindingsAt macros holes bindings advance) :
    ∀ fuel fresh output final,
      copyWithMacros macros (fuel + 1) origin holes renames fresh
        (.list [.atom head, .list bindings, body]) = some (output, final) →
      ∃ evidence : CopierLetCopyEvidence macros holes renames origin head bindings body output,
        evidence.fuel = fuel ∧ evidence.fresh = fresh ∧
        evidence.advance = advance ∧ final = fresh + advance := by
  intro fuel fresh output final accepted
  have headNotMacroEq : macros.contains head.name = false := by
    simpa [headIsLet] using headNotMacro
  have headNotHoleText : lookup "let" holes = none := by
    cases letLookup : lookup "let" holes with
    | none => rfl
    | some captured => simp [letLookup] at headNotHole
  have headNotHoleForHead : (lookup head.name holes).isNone = true := by
    simpa [headIsLet] using headNotHole
  obtain ⟨names, namesMatch, namesDistinct, bindingCopies, localNames, middle, bodyCopy,
      bindingsCopied, bodyCopied, outputShape⟩ :=
    copyWithMacros_let_derived_decomposition macros fuel origin holes renames fresh final head
      bindings body output headIsLet headNotMacroEq headNotHoleForHead accepted
  have middleEq := copyBindingsWithMacros_advancingAt_counter macros fuel origin holes
    renames renames fresh bindings bindingCopies localNames middle advance profile bindingsCopied
  obtain ⟨bodyRelation, finalEq⟩ := copyWithMacros_dispatch_success_structure
    macros holes localNames origin body bodySafe middle fuel bodyCopy final bodyCopied
  have finalCounter : final = fresh + advance := finalEq.trans middleEq
  refine ⟨{
    names := names
    bindingCopies := bindingCopies
    localNames := localNames
    bodyCopy := bodyCopy
    fuel := fuel
    fresh := fresh
    middle := middle
    advance := advance
    headIsLet := headIsLet
    headNotMacro := headNotMacro
    headNotHole := headNotHoleText
    namesMatch := namesMatch
    namesDistinct := namesDistinct
    profile := profile
    bindingsCopied := bindingsCopied
    bodyRelation := bodyRelation
    outputShape := outputShape
  }, rfl, rfl, rfl, finalCounter⟩

theorem checkStep_success_let_dispatch_structure
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (head : Atom) (bindings : List Tree) (body : Tree)
    (advance : Nat)
    (matched : matchRule rule input =
      some ([], .list [.atom head, .list bindings, body]))
    (accepted : ExpansionCertificate.checkStep rules origin (fuel + 1) fresh final
      rule input output = true)
    (bodySafe : MacroAwareCopyTreeSafe (macroNames rules) [] body)
    (headIsLet : head.name = "let")
    (headNotMacro : (macroNames rules).contains "let" = false)
    (headNotHole : (lookup "let" ([] : Holes)).isNone = true)
    (profile : CounterAdvancingBindingsAt (macroNames rules) [] bindings advance) :
    (origin, rule) ∈ rules ∧
      ∃ evidence : CopierLetCopyEvidence (macroNames rules) [] [] origin head bindings body output,
        evidence.advance = advance ∧ final = fresh + advance := by
  obtain ⟨holes, template, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (holes, template) =
      (([] : Holes), .list [.atom head, .list bindings, body]) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  obtain ⟨evidence, _fuelEq, _freshEq, advanceEq, finalEq⟩ :=
    copyWithMacros_let_dispatch_success_structure (macroNames rules) [] [] origin head
      bindings body advance bodySafe headIsLet headNotMacro headNotHole
      (by exact profile) fuel fresh output final copied
  exact ⟨member, evidence, advanceEq, finalEq⟩

/-- If a let's generated-binder profile has also been materialized as a
`CheckedBindingSchedule`, its concrete copied binder tokens are exactly the
relative offsets recorded by the interface. The counter advance is derived
from both profile witnesses and the same successful binding-copy execution. -/
theorem CopierLetCopyEvidence.interface_offsets
    {macros : List String} {holes : Holes} {renames : Renames} {origin : Nat}
    {head : Atom} {bindings : List Tree} {body output : Tree}
    (evidence : CopierLetCopyEvidence macros holes renames origin head bindings body output)
    (checked : CheckedBindingSchedule macros holes bindings)
    (interface : BindingInterface)
    (wellFormed : checkInterfaceStructure interface = true)
    (recorded : interface.generated.binders.map GeneratedBinding.offset =
      relativeBindingOffsets checked.schedule)
    (counted : interface.generated.count = evidence.advance) :
    checkGeneratedOffsetEvidence interface
        (relativeBindingOffsets checked.schedule) checked.totalAdvance = true ∧
      bindingTokens evidence.bindingCopies =
        (relativeBindingOffsets checked.schedule).map
          (instantiateGeneratedToken evidence.fresh) := by
  have checkedProfile : CounterAdvancingBindingsAt macros holes bindings
      checked.totalAdvance :=
    checked.sources.counterAdvancingAt macros holes bindings checked.totalAdvance
  have checkedMiddle := copyBindingsWithMacros_advancingAt_counter macros evidence.fuel
    origin holes renames renames evidence.fresh bindings evidence.bindingCopies
    evidence.localNames evidence.middle checked.totalAdvance checkedProfile
    evidence.bindingsCopied
  have evidenceMiddle := copyBindingsWithMacros_advancingAt_counter macros evidence.fuel
    origin holes renames renames evidence.fresh bindings evidence.bindingCopies
    evidence.localNames evidence.middle evidence.advance evidence.profile
    evidence.bindingsCopied
  have advancesAgree : checked.totalAdvance = evidence.advance := by omega
  have countedChecked : interface.generated.count = checked.totalAdvance :=
    counted.trans advancesAgree.symm
  exact ⟨checked.offset_evidence interface wellFormed recorded countedChecked,
    checked.copy_token_offsets evidence.bindingsCopied⟩

/-- A one-case default `match` dispatch can be summarized by its scrutinee
copy and the existing case profile. The scrutinee is counter-neutral; the case
schedule accounts for every generated binder and initializer allocation. -/
theorem copyWithMacros_match_default_profiled_counter
    (macros : List String) (holes : Holes) (renames : Renames) (origin fresh fuel : Nat)
    (head : Atom) (scrutineeItems : List Tree) (caseBody output : Tree)
    (copiedScrutinee : Tree) (advance final : Nat)
    (headIsMatch : head.name = "match")
    (headNotMacro : macros.contains "match" = false)
    (headNotHole : (lookup "match" holes).isNone = true)
    (scrutineeCopied : copyWithMacros macros fuel origin holes renames fresh
      (.list scrutineeItems) = some (copiedScrutinee, fresh))
    (caseProfile : CounterAdvancingCasesAt macros holes [caseBody] advance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom head, .list scrutineeItems, caseBody]) = some (output, final)) :
    ∃ copiedCases,
      copyCasesWithMacros macros fuel origin holes renames fresh [caseBody] =
        some (copiedCases, fresh + advance) ∧
      output = .list (.atom head :: copiedScrutinee :: copiedCases) ∧
      final = fresh + advance := by
  obtain ⟨actualScrutinee, afterScrutinee, copiedCases, scrutineeParts,
      casesParts, outputShape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_default_parts macros fuel origin fresh final
      holes renames head scrutineeItems caseBody output headIsMatch
      (by simpa [headIsMatch] using headNotMacro)
      (by simpa [headIsMatch] using headNotHole)
      accepted
  have scrutineeEquality : (actualScrutinee, afterScrutinee) =
      (copiedScrutinee, fresh) := by
    apply Option.some.inj
    simpa [copyWithMacros] using scrutineeParts.symm.trans scrutineeCopied
  cases scrutineeEquality
  have caseAccepted : copyCasesWithMacros macros fuel origin holes renames fresh [caseBody] =
      some (copiedCases, final) := by
    simpa [copyCasesWithMacros] using casesParts
  have finalEquality := copyCasesWithMacros_advancingAt_counter macros fuel origin holes
    renames fresh [caseBody] copiedCases final advance caseProfile caseAccepted
  rw [finalEquality] at caseAccepted
  exact ⟨copiedCases, caseAccepted, outputShape, finalEquality⟩

/-- Checker bridge for a one-default-case `match` template. The rule match is
reused from `checkStep_sound`; only the scrutinee's counter-neutral copy and
the independently checked case profile are needed at this boundary. -/
theorem checkStep_success_match_default_profiled_counter
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (holes : Holes) (head : Atom)
    (scrutineeItems : List Tree) (caseBody : Tree)
    (copiedScrutinee : Tree) (advance : Nat)
    (matched : matchRule rule input = some
      (holes, .list [.atom head, .list scrutineeItems, caseBody]))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (headIsMatch : head.name = "match")
    (headNotMacro : (macroNames rules).contains "match" = false)
    (headNotHole : (lookup "match" holes).isNone = true)
    (scrutineeCopied : copyWithMacros (macroNames rules) (fuel - 1) origin holes [] fresh
      (.list scrutineeItems) = some (copiedScrutinee, fresh))
    (caseProfile : CounterAdvancingCasesAt (macroNames rules) holes [caseBody] advance)
    (fuelPositive : 0 < fuel) :
    (origin, rule) ∈ rules ∧
      ∃ copiedCases,
        copyCasesWithMacros (macroNames rules) (fuel - 1) origin holes [] fresh [caseBody] =
          some (copiedCases, fresh + advance) ∧
        output = .list (.atom head :: copiedScrutinee :: copiedCases) ∧
        final = fresh + advance := by
  obtain ⟨checkedHoles, checkedTemplate, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (checkedHoles, checkedTemplate) =
      (holes, .list [.atom head, .list scrutineeItems, caseBody]) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  have fuelShape : (fuel - 1) + 1 = fuel := Nat.sub_add_cancel fuelPositive
  rw [← fuelShape] at copied
  obtain ⟨copiedCases, casesCopied, outputShape, finalCounter⟩ :=
    copyWithMacros_match_default_profiled_counter (macroNames rules) holes [] origin fresh
      (fuel - 1) head scrutineeItems caseBody output copiedScrutinee advance final
      headIsMatch headNotMacro headNotHole scrutineeCopied caseProfile copied
  exact ⟨member, copiedCases, casesCopied, outputShape, finalCounter⟩

/-- The corresponding profile bridge for matches with two or more cases.
Case-pattern allocation and all case bodies are accounted for by the existing
`CounterAdvancingCasesAt` schedule. -/
theorem copyWithMacros_match_cases_profiled_counter
    (macros : List String) (holes : Holes) (renames : Renames) (origin fresh fuel : Nat)
    (head : Atom) (scrutineeItems : List Tree) (firstCase secondCase : Tree)
    (tail : List Tree) (output copiedScrutinee : Tree) (advance final : Nat)
    (headIsMatch : head.name = "match")
    (headNotMacro : macros.contains "match" = false)
    (headNotHole : (lookup "match" holes).isNone = true)
    (scrutineeCopied : copyWithMacros macros fuel origin holes renames fresh
      (.list scrutineeItems) = some (copiedScrutinee, fresh))
    (caseProfile : CounterAdvancingCasesAt macros holes (firstCase :: secondCase :: tail)
      advance)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)) =
        some (output, final)) :
    ∃ copiedCases,
      copyCasesWithMacros macros fuel origin holes renames fresh
        (firstCase :: secondCase :: tail) = some (copiedCases, fresh + advance) ∧
      output = .list (.atom head :: copiedScrutinee :: copiedCases) ∧
      final = fresh + advance := by
  obtain ⟨actualScrutinee, afterScrutinee, copiedCases, scrutineeParts,
      casesParts, outputShape⟩ :=
    NLisp.MacroTermination.copyWithMacros_match_cases_parts macros fuel origin fresh final
      holes renames head scrutineeItems firstCase secondCase tail output headIsMatch
      (by simpa [headIsMatch] using headNotMacro)
      (by simpa [headIsMatch] using headNotHole) accepted
  have scrutineeEquality : (actualScrutinee, afterScrutinee) =
      (copiedScrutinee, fresh) := by
    apply Option.some.inj
    simpa [copyWithMacros] using scrutineeParts.symm.trans scrutineeCopied
  cases scrutineeEquality
  have caseAccepted : copyCasesWithMacros macros fuel origin holes renames fresh
      (firstCase :: secondCase :: tail) = some (copiedCases, final) := by
    simpa [copyCasesWithMacros] using casesParts
  have finalEquality := copyCasesWithMacros_advancingAt_counter macros fuel origin holes
    renames fresh (firstCase :: secondCase :: tail) copiedCases final advance caseProfile
    caseAccepted
  rw [finalEquality] at caseAccepted
  exact ⟨copiedCases, caseAccepted, outputShape, finalEquality⟩

/-- Checker bridge for a multi-case `match` template with a profiled case
schedule. -/
theorem checkStep_success_match_cases_profiled_counter
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (holes : Holes) (head : Atom)
    (scrutineeItems : List Tree) (firstCase secondCase : Tree) (tail : List Tree)
    (copiedScrutinee : Tree) (advance : Nat)
    (matched : matchRule rule input = some (holes,
      .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (headIsMatch : head.name = "match")
    (headNotMacro : (macroNames rules).contains "match" = false)
    (headNotHole : (lookup "match" holes).isNone = true)
    (scrutineeCopied : copyWithMacros (macroNames rules) (fuel - 1) origin holes [] fresh
      (.list scrutineeItems) = some (copiedScrutinee, fresh))
    (caseProfile : CounterAdvancingCasesAt (macroNames rules) holes
      (firstCase :: secondCase :: tail) advance)
    (fuelPositive : 0 < fuel) :
    (origin, rule) ∈ rules ∧
      ∃ copiedCases,
        copyCasesWithMacros (macroNames rules) (fuel - 1) origin holes [] fresh
          (firstCase :: secondCase :: tail) = some (copiedCases, fresh + advance) ∧
        output = .list (.atom head :: copiedScrutinee :: copiedCases) ∧
        final = fresh + advance := by
  obtain ⟨checkedHoles, checkedTemplate, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (checkedHoles, checkedTemplate) =
      (holes, .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  have fuelShape : (fuel - 1) + 1 = fuel := Nat.sub_add_cancel fuelPositive
  rw [← fuelShape] at copied
  obtain ⟨copiedCases, casesCopied, outputShape, finalCounter⟩ :=
    copyWithMacros_match_cases_profiled_counter (macroNames rules) holes [] origin fresh
      (fuel - 1) head scrutineeItems firstCase secondCase tail output copiedScrutinee
      advance final headIsMatch headNotMacro headNotHole scrutineeCopied caseProfile copied
  exact ⟨member, copiedCases, casesCopied, outputShape, finalCounter⟩

theorem copyWithMacros_atom_structural
    (macros : List String) (holes : Holes) (renames : Renames)
    (origin fresh : Nat) (source : Atom) (fuel : Nat) (fuelEnough : 1 ≤ fuel) :
    ∃ copied, copyWithMacros macros fuel origin holes renames fresh (.atom source) =
      some (copied, fresh) ∧ CopierCopyTree macros holes renames origin
        (.atom source) copied := by
  cases renameResult : lookup source.name renames with
  | some renamed =>
      refine ⟨.atom ⟨renamed.name, source.origin, renamed.token⟩, ?_,
        CopierCopyTree.renamedAtom source renamed renameResult⟩
      cases fuel with
      | zero => omega
      | succ fuel => simp [copyWithMacros, operations, renameResult]
  | none =>
      cases holeResult : lookup source.name holes with
      | some captured =>
          refine ⟨captured, ?_, CopierCopyTree.holeAtom source captured renameResult holeResult⟩
          cases fuel with
          | zero => omega
          | succ fuel => simp [copyWithMacros, operations, renameResult, holeResult]
      | none =>
          refine ⟨.atom { source with origin := some origin }, ?_,
            CopierCopyTree.literalAtom source renameResult holeResult⟩
          cases fuel with
          | zero => omega
          | succ fuel => simp [copyWithMacros, operations, renameResult, holeResult]

/-! Fuel for the mutually recursive copier proof: twice the constructor count
is enough for one copy descent and the sequential list traversal. -/
noncomputable def referenceTreeFuel : Tree → Nat :=
  fun tree => 2 * treeNodeCount tree

noncomputable def referenceListFuel : List Tree → Nat :=
  fun trees => 2 * treeListNodeCount trees + 1

theorem referenceTreeFuel_list (trees : List Tree) :
    referenceTreeFuel (.list trees) = referenceListFuel trees + 1 := by
  simp [referenceTreeFuel, referenceListFuel, treeNodeCount_list]
  omega

theorem referenceListFuel_cons (head : Tree) (tail : List Tree) :
    referenceListFuel (head :: tail) =
      referenceTreeFuel head + referenceListFuel tail := by
  change 2 * (treeNodeCount head + treeListNodeCount tail) + 1 = _
  simp [referenceTreeFuel, referenceListFuel]
  omega

/-- General mixed literal/hole/rename atom trees copy through arbitrary
branching ordinary lists. The relation distinguishes the three atom branches
in the same priority order as `CMacroCopy.operations.copy`. -/
theorem copyManyWithMacros_tree_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (trees : List Tree) (safe : NeutralCopyTreesSafe macros trees) :
    ∀ fresh fuel, referenceListFuel trees ≤ fuel →
      ∃ copies, copyManyWithMacros macros fuel origin holes renames fresh trees =
        some (copies, fresh) ∧
        CopierCopyTrees macros holes renames origin trees copies := by
  let treeMotive := fun tree : Tree =>
    NeutralCopyTreeSafe macros tree →
      ∀ fresh fuel, referenceTreeFuel tree ≤ fuel →
        ∃ copied, copyWithMacros macros fuel origin holes renames fresh tree =
          some (copied, fresh) ∧ CopierCopyTree macros holes renames origin tree copied
  let listMotive := fun items : List Tree =>
    NeutralCopyTreesSafe macros items →
      ∀ fresh fuel, referenceListFuel items ≤ fuel →
        ∃ copies, copyManyWithMacros macros fuel origin holes renames fresh items =
          some (copies, fresh) ∧ CopierCopyTrees macros holes renames origin items copies
  intro fresh fuel fuelEnough
  have recursor := Tree.rec_1 (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun _ safe => by
      intro fresh fuel fuelEnough
      exact copyWithMacros_atom_structural macros holes renames origin fresh _ fuel
        (by simp [referenceTreeFuel, treeNodeCount] at fuelEnough ⊢; omega))
    (fun items childrenIH safe => by
      rcases safe with ⟨dispatch, childrenSafe⟩
      intro fresh fuel fuelEnough
      cases fuel with
      | zero =>
          simp [referenceTreeFuel, treeNodeCount_list] at fuelEnough
          omega
      | succ fuel =>
          have childrenBound : referenceListFuel items ≤ fuel := by
            rw [referenceTreeFuel_list] at fuelEnough
            omega
          obtain ⟨copies, childrenCopied, childrenRelation⟩ :=
            childrenIH childrenSafe fresh fuel childrenBound
          have childrenCopied' : (operations macros fuel).copyMany origin holes
              renames fresh items = some (copies, fresh) := by
            simpa [copyManyWithMacros] using childrenCopied
          have copied : copyWithMacros macros (fuel + 1) origin holes renames fresh
              (.list items) = some (.list copies, fresh) := by
            change (operations macros (fuel + 1)).copy origin holes renames fresh
              (.list items) = _
            rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
              items dispatch]
            simp [childrenCopied']
          exact ⟨.list copies, copied,
            CopierCopyTree.ordinaryList items copies dispatch childrenRelation⟩)
    (by
      intro safe fresh fuel fuelEnough
      cases fuel with
      | zero => simp [referenceListFuel, treeListNodeCount] at fuelEnough
      | succ fuel => exact ⟨[], by simp [copyManyWithMacros, operations],
          CopierCopyTrees.nil⟩)
    (fun head tail headIH tailIH safe => by
      rcases safe with ⟨headSafe, tailSafe⟩
      intro fresh fuel fuelEnough
      cases fuel with
      | zero => simp [referenceListFuel, treeListNodeCount] at fuelEnough
      | succ fuel =>
          rw [referenceListFuel_cons] at fuelEnough
          have headPos : 0 < referenceTreeFuel head := by
            cases head <;> simp [referenceTreeFuel, treeNodeCount, treeListNodeCount]
          have tailPos : 0 < referenceListFuel tail := by simp [referenceListFuel]
          have headBound : referenceTreeFuel head ≤ fuel := by omega
          have tailBound : referenceListFuel tail ≤ fuel := by omega
          obtain ⟨headCopy, headCopied, headRelation⟩ :=
            headIH headSafe fresh fuel headBound
          obtain ⟨tailCopies, tailCopied, tailRelation⟩ :=
            tailIH tailSafe fresh fuel tailBound
          refine ⟨headCopy :: tailCopies, ?_,
            CopierCopyTrees.cons head headCopy tail tailCopies headRelation tailRelation⟩
          have headCopied' : (operations macros fuel).copy origin holes renames fresh head =
              some (headCopy, fresh) := by simpa [copyWithMacros] using headCopied
          have tailCopied' : (operations macros fuel).copyMany origin holes renames fresh tail =
              some (tailCopies, fresh) := by simpa [copyManyWithMacros] using tailCopied
          change (do
            let (head', next) ← (operations macros fuel).copy origin holes renames fresh head
            let (tail', final) ← (operations macros fuel).copyMany origin holes renames next tail
            pure (head' :: tail', final)) = _
          simp [headCopied', tailCopied'])
    trees
  exact recursor safe fresh fuel fuelEnough

/-- Macro-aware counterpart of `copyWithMacros_tree_structure`. Under the
dispatch grammar that also admits registered, unsubstituted macro calls,
the production copier succeeds with a counter-neutral result and returns the
corresponding structural relation. This is the forward success direction
needed to transport accepted macro steps across binding realizations. -/
theorem copyWithMacros_macroAware_tree_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (tree : Tree) (safe : MacroAwareCopyTreeSafe macros holes tree) :
    ∀ fresh fuel, referenceTreeFuel tree ≤ fuel →
      ∃ copied, copyWithMacros macros fuel origin holes renames fresh tree =
        some (copied, fresh) ∧
        CopierCopyTree macros holes renames origin tree copied := by
  let treeMotive := fun tree : Tree =>
    MacroAwareCopyTreeSafe macros holes tree →
      ∀ fresh fuel, referenceTreeFuel tree ≤ fuel →
        ∃ copied, copyWithMacros macros fuel origin holes renames fresh tree =
          some (copied, fresh) ∧ CopierCopyTree macros holes renames origin tree copied
  let listMotive := fun items : List Tree =>
    ∀ pre suffix, items = pre ++ suffix →
      MacroAwareCopyTreesSafe macros holes suffix →
      ∀ fresh fuel, referenceListFuel suffix ≤ fuel →
        ∃ copies, copyManyWithMacros macros fuel origin holes renames fresh suffix =
          some (copies, fresh) ∧ CopierCopyTrees macros holes renames origin suffix copies
  have recursor := Tree.rec (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun atom _ => by
      intro fresh fuel fuelEnough
      exact copyWithMacros_atom_structural macros holes renames origin fresh atom fuel
        (by simp [referenceTreeFuel, treeNodeCount] at fuelEnough ⊢; omega))
    (fun items childrenIH safe => by
      intro fresh fuel fuelEnough
      cases safe with
      | ordinaryList items dispatch childrenSafe =>
          cases fuel with
          | zero => simp [referenceTreeFuel, treeNodeCount_list] at fuelEnough; omega
          | succ fuel =>
              have childrenBound : referenceListFuel items ≤ fuel := by
                rw [referenceTreeFuel_list] at fuelEnough
                omega
              obtain ⟨copies, childrenCopied, childrenRelation⟩ :=
                childrenIH [] items rfl childrenSafe fresh fuel childrenBound
              have childrenCopied' : (operations macros fuel).copyMany origin holes
                  renames fresh items = some (copies, fresh) := by
                simpa [copyManyWithMacros] using childrenCopied
              have copied : copyWithMacros macros (fuel + 1) origin holes renames fresh
                  (.list items) = some (.list copies, fresh) := by
                change (operations macros (fuel + 1)).copy origin holes renames fresh
                  (.list items) = _
                rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
                  items dispatch]
                simp [childrenCopied']
              exact ⟨.list copies, copied,
                CopierCopyTree.ordinaryList items copies dispatch childrenRelation⟩
      | macroCall head arguments known headNotHole childrenSafe =>
          cases fuel with
          | zero => simp [referenceTreeFuel, treeNodeCount_list] at fuelEnough; omega
          | succ fuel =>
              have argumentsBound : referenceListFuel arguments ≤ fuel := by
                rw [referenceTreeFuel_list, referenceListFuel_cons] at fuelEnough
                simp [referenceTreeFuel] at fuelEnough
                omega
              obtain ⟨copies, argumentsCopied, argumentsRelation⟩ :=
                childrenIH [.atom head] arguments rfl childrenSafe fresh fuel argumentsBound
              have copied : copyWithMacros macros (fuel + 1) origin holes renames fresh
                  (.list (.atom head :: arguments)) =
                    some (.list (.atom { head with origin := some origin } :: copies), fresh) :=
                copyWithMacros_preserves_root_macro_call macros fuel origin holes renames
                  fresh fresh head arguments copies known headNotHole argumentsCopied
              exact ⟨.list (.atom { head with origin := some origin } :: copies), copied,
                CopierCopyTree.macroCall head arguments copies known headNotHole
                  argumentsRelation⟩)
    (by
      intro pre suffix split suffixSafe fresh fuel fuelEnough
      cases pre with
      | nil =>
          simp at split
          subst suffix
          cases fuel with
          | zero => simp [referenceListFuel, treeListNodeCount] at fuelEnough
          | succ fuel => exact ⟨[], by simp [copyManyWithMacros, operations],
              CopierCopyTrees.nil⟩
      | cons p ps => simp at split)
    (fun head tail headIH tailIH => by
      intro pre suffix split suffixSafe fresh fuel fuelEnough
      cases pre with
      | nil =>
          simp at split
          subst suffix
          cases suffixSafe with
          | cons _ _ headSafe tailSafe =>
              cases fuel with
              | zero => simp [referenceListFuel, treeListNodeCount] at fuelEnough
              | succ fuel =>
                  rw [referenceListFuel_cons] at fuelEnough
                  have headPositive : 0 < referenceTreeFuel head := by
                    cases head <;> simp [referenceTreeFuel, treeNodeCount,
                      treeNodeCount_list]
                  have tailPositive : 0 < referenceListFuel tail := by
                    simp [referenceListFuel]
                  have headBound : referenceTreeFuel head ≤ fuel := by omega
                  have tailBound : referenceListFuel tail ≤ fuel := by omega
                  obtain ⟨headCopy, headCopied, headRelation⟩ :=
                    headIH headSafe fresh fuel headBound
                  obtain ⟨tailCopies, tailCopied, tailRelation⟩ :=
                    tailIH [] tail rfl tailSafe fresh fuel tailBound
                  refine ⟨headCopy :: tailCopies, ?_,
                    CopierCopyTrees.cons head headCopy tail tailCopies
                      headRelation tailRelation⟩
                  have headCopied' : (operations macros fuel).copy origin holes renames
                      fresh head = some (headCopy, fresh) := by
                    simpa [copyWithMacros] using headCopied
                  have tailCopied' : (operations macros fuel).copyMany origin holes renames
                      fresh tail = some (tailCopies, fresh) := by
                    simpa [copyManyWithMacros] using tailCopied
                  change (do
                    let (head', next) ← (operations macros fuel).copy origin holes renames
                      fresh head
                    let (tail', final) ← (operations macros fuel).copyMany origin holes
                      renames next tail
                    pure (head' :: tail', final)) = _
                  simp [headCopied', tailCopied']
      | cons p ps =>
          simp only [List.cons_append, List.nil_append] at split
          cases split with
          | refl => exact tailIH ps suffix rfl suffixSafe fresh fuel fuelEnough)
    tree safe
  exact recursor

/-- Single-tree version used at a macro-step boundary. It exposes the actual
copier output relation while keeping the ordinary-dispatch side condition
explicit. -/
theorem copyWithMacros_tree_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (tree : Tree) (safe : NeutralCopyTreeSafe macros tree) :
    ∀ fresh fuel, referenceTreeFuel tree ≤ fuel →
      ∃ copied, copyWithMacros macros fuel origin holes renames fresh tree =
        some (copied, fresh) ∧
        CopierCopyTree macros holes renames origin tree copied := by
  cases tree with
  | atom atom =>
      intro fresh fuel fuelEnough
      exact copyWithMacros_atom_structural macros holes renames origin fresh atom fuel
        (by simp [referenceTreeFuel, treeNodeCount] at fuelEnough ⊢; omega)
  | list items =>
      rcases safe with ⟨dispatch, childrenSafe⟩
      intro fresh fuel fuelEnough
      cases fuel with
      | zero =>
          simp [referenceTreeFuel, treeNodeCount_list] at fuelEnough
          omega
      | succ fuel =>
          have childrenBound : referenceListFuel items ≤ fuel := by
            rw [referenceTreeFuel_list] at fuelEnough
            omega
          obtain ⟨copies, childrenCopied, childrenRelation⟩ :=
            copyManyWithMacros_tree_structure macros holes renames origin items
              childrenSafe fresh fuel childrenBound
          have childrenCopied' : (operations macros fuel).copyMany origin holes
              renames fresh items = some (copies, fresh) := by
            simpa [copyManyWithMacros] using childrenCopied
          have copied : copyWithMacros macros (fuel + 1) origin holes renames fresh
              (.list items) = some (.list copies, fresh) := by
            change (operations macros (fuel + 1)).copy origin holes renames fresh
              (.list items) = _
            rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
              items dispatch]
            simp [childrenCopied']
          exact ⟨.list copies, copied,
            CopierCopyTree.ordinaryList items copies dispatch childrenRelation⟩

/-- Successful copying of an ordinary-dispatch tree implies the structural
copy relation, without requiring a precomputed fuel lower bound. The proof
also establishes that this restricted copier path consumes no fresh IDs. -/
theorem copyManyWithMacros_tree_success_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (trees : List Tree) (safe : NeutralCopyTreesSafe macros trees) :
    ∀ fresh fuel copies final,
      copyManyWithMacros macros fuel origin holes renames fresh trees =
        some (copies, final) →
      CopierCopyTrees macros holes renames origin trees copies ∧ final = fresh := by
  let treeMotive := fun tree : Tree =>
    NeutralCopyTreeSafe macros tree →
      ∀ fresh fuel copied final,
        copyWithMacros macros fuel origin holes renames fresh tree =
          some (copied, final) →
        CopierCopyTree macros holes renames origin tree copied ∧ final = fresh
  let listMotive := fun items : List Tree =>
    NeutralCopyTreesSafe macros items →
      ∀ fresh fuel copies final,
        copyManyWithMacros macros fuel origin holes renames fresh items =
          some (copies, final) →
        CopierCopyTrees macros holes renames origin items copies ∧ final = fresh
  have recurse := Tree.rec_1 (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun atom _ => by
      intro fresh fuel copied final accepted
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          cases renameResult : lookup atom.name renames with
          | some renamed =>
              simp [copyWithMacros, operations, renameResult] at accepted
              rcases accepted with ⟨valueEq, counterEq⟩
              subst copied
              exact ⟨CopierCopyTree.renamedAtom atom renamed renameResult, counterEq.symm⟩
          | none =>
              cases holeResult : lookup atom.name holes with
              | some captured =>
                  simp [copyWithMacros, operations, renameResult, holeResult] at accepted
                  rcases accepted with ⟨valueEq, counterEq⟩
                  subst copied
                  exact ⟨CopierCopyTree.holeAtom atom captured renameResult holeResult,
                    counterEq.symm⟩
              | none =>
                  simp [copyWithMacros, operations, renameResult, holeResult] at accepted
                  rcases accepted with ⟨valueEq, counterEq⟩
                  subst copied
                  exact ⟨CopierCopyTree.literalAtom atom renameResult holeResult,
                    counterEq.symm⟩)
    (fun items childrenIH safe => by
      rcases safe with ⟨dispatch, childrenSafe⟩
      intro fresh fuel copied final accepted
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          have accepted' :
              (operations macros (fuel + 1)).copy origin holes renames fresh
                  (.list items) = some (copied, final) := by
            simpa [copyWithMacros] using accepted
          rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
            items dispatch] at accepted'
          cases childResult : (operations macros fuel).copyMany origin holes renames fresh items
            with
          | none => simp [childResult] at accepted'
          | some result =>
              rcases result with ⟨children, next⟩
              simp [childResult] at accepted'
              rcases accepted' with ⟨valueEq, finalEq⟩
              have finalNext := finalEq
              cases valueEq
              have childCopied :
                  copyManyWithMacros macros fuel origin holes renames fresh items =
                    some (children, next) := by simpa [copyManyWithMacros] using childResult
              obtain ⟨childrenRelation, nextEq⟩ :=
                childrenIH childrenSafe fresh fuel children next childCopied
              subst next
              exact ⟨CopierCopyTree.ordinaryList items children dispatch childrenRelation,
                finalNext.trans nextEq⟩)
    (by
      intro safe fresh fuel copies final accepted
      cases fuel with
      | zero => simp [copyManyWithMacros, operations] at accepted
      | succ fuel =>
          simp [copyManyWithMacros, operations] at accepted
          rcases accepted with ⟨valueEq, counterEq⟩
          subst copies
          exact ⟨CopierCopyTrees.nil, counterEq.symm⟩)
    (fun head tail headIH tailIH safe => by
      rcases safe with ⟨headSafe, tailSafe⟩
      intro fresh fuel copies final accepted
      cases fuel with
      | zero => simp [copyManyWithMacros, operations] at accepted
      | succ fuel =>
          cases headResult : (operations macros fuel).copy origin holes renames fresh head with
          | none => simp [copyManyWithMacros, operations, headResult] at accepted
          | some result =>
              rcases result with ⟨headCopy, middle⟩
              cases tailResult : (operations macros fuel).copyMany origin holes renames middle tail
                with
              | none => simp [copyManyWithMacros, operations, headResult, tailResult] at accepted
              | some result =>
                  rcases result with ⟨tailCopies, endCounter⟩
                  simp [copyManyWithMacros, operations, headResult, tailResult] at accepted
                  rcases accepted with ⟨valueEq, finalEq⟩
                  have finalEnd := finalEq
                  subst copies
                  have headCopied :
                      copyWithMacros macros fuel origin holes renames fresh head =
                        some (headCopy, middle) := by
                    simpa [copyWithMacros] using headResult
                  have tailCopied :
                      copyManyWithMacros macros fuel origin holes renames middle tail =
                        some (tailCopies, endCounter) := by
                    simpa [copyManyWithMacros] using tailResult
                  obtain ⟨headRelation, middleEq⟩ :=
                    headIH headSafe fresh fuel headCopy middle headCopied
                  subst middle
                  obtain ⟨tailRelation, endEq⟩ :=
                    tailIH tailSafe fresh fuel tailCopies endCounter tailCopied
                  subst endCounter
                  exact ⟨CopierCopyTrees.cons head headCopy tail tailCopies
                    headRelation tailRelation, finalEnd.trans endEq⟩)
    trees safe
  exact recurse

theorem copyWithMacros_tree_success_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (tree : Tree) (safe : NeutralCopyTreeSafe macros tree) :
    ∀ fresh fuel copied final,
      copyWithMacros macros fuel origin holes renames fresh tree =
        some (copied, final) →
      CopierCopyTree macros holes renames origin tree copied ∧ final = fresh := by
  cases tree with
  | atom atom =>
      intro fresh fuel copied final accepted
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          cases renameResult : lookup atom.name renames with
          | some renamed =>
              simp [copyWithMacros, operations, renameResult] at accepted
              rcases accepted with ⟨valueEq, counterEq⟩
              subst copied
              exact ⟨CopierCopyTree.renamedAtom atom renamed renameResult,
                counterEq.symm⟩
          | none =>
              cases holeResult : lookup atom.name holes with
              | some captured =>
                  simp [copyWithMacros, operations, renameResult, holeResult] at accepted
                  rcases accepted with ⟨valueEq, counterEq⟩
                  subst copied
                  exact ⟨CopierCopyTree.holeAtom atom captured renameResult holeResult,
                    counterEq.symm⟩
              | none =>
                  simp [copyWithMacros, operations, renameResult, holeResult] at accepted
                  rcases accepted with ⟨valueEq, counterEq⟩
                  subst copied
                  exact ⟨CopierCopyTree.literalAtom atom renameResult holeResult,
                    counterEq.symm⟩
  | list items =>
      rcases safe with ⟨dispatch, childrenSafe⟩
      intro fresh fuel copied final accepted
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          have accepted' :
              (operations macros (fuel + 1)).copy origin holes renames fresh
                  (.list items) = some (copied, final) := by
            simpa [copyWithMacros] using accepted
          rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
            items dispatch] at accepted'
          cases childResult : (operations macros fuel).copyMany origin holes renames fresh items
            with
          | none => simp [childResult] at accepted'
          | some result =>
              rcases result with ⟨children, next⟩
              simp [childResult] at accepted'
              rcases accepted' with ⟨valueEq, finalEq⟩
              have finalNext := finalEq
              cases valueEq
              have childCopied :
                  copyManyWithMacros macros fuel origin holes renames fresh items =
                    some (children, next) := by simpa [copyManyWithMacros] using childResult
              obtain ⟨childrenRelation, nextEq⟩ :=
                copyManyWithMacros_tree_success_structure macros holes renames origin
                  items childrenSafe fresh fuel children next childCopied
              subst next
              exact ⟨CopierCopyTree.ordinaryList items children dispatch childrenRelation,
                finalNext.trans nextEq⟩

/-- Root macro-call copying preserves the macro head identity, updates only
its origin, and recursively relates copied arguments. Arguments may contain
arbitrary nested ordinary-dispatch trees. -/
theorem copyWithMacros_macro_call_success_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (head : Atom) (arguments : List Tree)
    (safe : NeutralCopyTreesSafe macros arguments)
    (known : macros.contains head.name = true)
    (notSubstituted : (lookup head.name holes).isNone = true) :
    ∀ fresh fuel output final,
      copyWithMacros macros (fuel + 1) origin holes renames fresh
        (.list (.atom head :: arguments)) = some (output, final) →
      CopierCopyTree macros holes renames origin
        (.list (.atom head :: arguments)) output ∧ final = fresh := by
  intro fresh fuel output final accepted
  obtain ⟨copies, argumentsCopied, outputShape⟩ :=
    copyWithMacros_root_macro_call_parts macros fuel origin holes renames fresh final
      head arguments output known notSubstituted accepted
  obtain ⟨children, counter⟩ := copyManyWithMacros_tree_success_structure
    macros holes renames origin arguments safe fresh fuel copies final argumentsCopied
  rw [outputShape]
  exact ⟨CopierCopyTree.macroCall head arguments copies known notSubstituted children,
    counter⟩

/-- A macro-call argument may itself be a macro call. This one-level nested
case composes the production root-call decomposition twice: the outer call
copies its singleton argument list, then the inner call copies its own
ordinary-dispatch arguments. -/
theorem copyWithMacros_macro_call_one_nested_argument
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (outerHead innerHead : Atom) (innerArguments : List Tree)
    (safeInnerArguments : NeutralCopyTreesSafe macros innerArguments)
    (outerKnown : macros.contains outerHead.name = true)
    (outerNotSubstituted : (lookup outerHead.name holes).isNone = true)
    (innerKnown : macros.contains innerHead.name = true)
    (innerNotSubstituted : (lookup innerHead.name holes).isNone = true) :
    ∀ fresh fuel output final,
      copyWithMacros macros (fuel + 3) origin holes renames fresh
        (.list (.atom outerHead :: [.list (.atom innerHead :: innerArguments)])) =
          some (output, final) →
      CopierCopyTree macros holes renames origin
        (.list (.atom outerHead :: [.list (.atom innerHead :: innerArguments)])) output ∧
        final = fresh := by
  intro fresh fuel output final accepted
  obtain ⟨copiedArguments, argumentsCopied, outputShape⟩ :=
    copyWithMacros_root_macro_call_parts macros (fuel + 2) origin holes renames
      fresh final outerHead [.list (.atom innerHead :: innerArguments)] output
      outerKnown outerNotSubstituted accepted
  obtain ⟨innerCopy, copiedTail, middle, innerCopyAccepted, tailAccepted, argumentsShape⟩ :=
    copyManyWithMacros_cons_parts_succ macros (fuel + 1) origin holes renames fresh
      (.list (.atom innerHead :: innerArguments)) [] copiedArguments final argumentsCopied
  have innerCopyAccepted' :
      copyWithMacros macros (fuel + 1) origin holes renames fresh
        (.list (.atom innerHead :: innerArguments)) = some (innerCopy, middle) := by
    simpa [copyWithMacros] using innerCopyAccepted
  obtain ⟨innerRelation, middleEq⟩ :=
    copyWithMacros_macro_call_success_structure macros holes renames origin innerHead
      innerArguments safeInnerArguments innerKnown innerNotSubstituted fresh fuel
      innerCopy middle innerCopyAccepted'
  have tailResult : copyManyWithMacros macros (fuel + 1) origin holes renames middle [] =
      some (copiedTail, final) := tailAccepted
  have tailEq : copiedTail = [] ∧ final = middle := by
    simp [copyManyWithMacros, operations] at tailResult
    exact ⟨tailResult.1.symm, tailResult.2.symm⟩
  have copiedArgumentsEq : copiedArguments = [innerCopy] := by
    rw [argumentsShape, tailEq.1]
  have finalEq : final = fresh := tailEq.2.trans middleEq
  have outputEq : output = .list
      (.atom {outerHead with origin := some origin} :: [innerCopy]) := by
    rw [outputShape, copiedArgumentsEq]
  rw [outputEq]
  exact ⟨CopierCopyTree.macroCall outerHead
      [.list (.atom innerHead :: innerArguments)] [innerCopy]
      outerKnown outerNotSubstituted
      (CopierCopyTrees.cons (.list (.atom innerHead :: innerArguments)) innerCopy [] []
        innerRelation CopierCopyTrees.nil), finalEq⟩

/-- Arbitrary finite chains of single-argument macro calls transport through
the production copier. The terminal tree may be any ordinary-dispatch tree;
each wrapper preserves its macro head token and updates its origin. -/
theorem copyWithMacros_macro_call_chain_success_structure
    (macros : List String) (holes : Holes) (renames : Renames) (origin : Nat)
    (heads : List Atom) (terminal : Tree)
    (safeTerminal : NeutralCopyTreeSafe macros terminal)
    (known : ∀ head, head ∈ heads → macros.contains head.name = true)
    (notSubstituted : ∀ head, head ∈ heads → (lookup head.name holes).isNone = true) :
    ∀ fresh fuel copied final,
      copyWithMacros macros (fuel + 2 * heads.length + 1) origin holes renames fresh
        (macroCallChain heads terminal) = some (copied, final) →
      ∃ terminalCopy,
        copied = macroCallChainOutput origin heads terminalCopy ∧
        CopierCopyTree macros holes renames origin (macroCallChain heads terminal)
          copied ∧ final = fresh := by
  intro fresh fuel copied final accepted
  revert fresh fuel copied final accepted
  induction heads with
  | nil =>
      intro fresh fuel copied final accepted
      have copiedResult := copyWithMacros_tree_success_structure macros holes renames
        origin terminal safeTerminal fresh (fuel + 1) copied final accepted
      exact ⟨copied, by rfl, copiedResult.1, copiedResult.2⟩
  | cons head tail ih =>
      intro fresh fuel copied final accepted
      have headKnown : macros.contains head.name = true := known head (by simp)
      have headNotSubstituted : (lookup head.name holes).isNone = true :=
        notSubstituted head (by simp)
      have knownTail : ∀ atom, atom ∈ tail → macros.contains atom.name = true := by
        intro atom member
        exact known atom (by simp [member])
      have notSubstitutedTail : ∀ atom, atom ∈ tail →
          (lookup atom.name holes).isNone = true := by
        intro atom member
        exact notSubstituted atom (by simp [member])
      let innerFuel := fuel + 2 * tail.length + 1
      have fuelShape : fuel + 2 * (head :: tail).length + 1 = innerFuel + 2 := by
        simp [innerFuel, List.length_cons]
        omega
      rw [fuelShape, macroCallChain] at accepted
      obtain ⟨copiedArguments, argumentsCopied, outputShape⟩ :=
        copyWithMacros_root_macro_call_parts macros (innerFuel + 1) origin holes renames
          fresh final head [macroCallChain tail terminal] copied
          headKnown headNotSubstituted accepted
      obtain ⟨innerCopy, copiedTail, middle, innerAccepted, tailAccepted, argumentsShape⟩ :=
        copyManyWithMacros_cons_parts_succ macros innerFuel origin holes renames fresh
          (macroCallChain tail terminal) [] copiedArguments final argumentsCopied
      have innerAccepted' :
          copyWithMacros macros innerFuel origin holes renames fresh
            (macroCallChain tail terminal) = some (innerCopy, middle) := by
        simpa [copyWithMacros] using innerAccepted
      obtain ⟨terminalCopy, innerOutputEq, innerRelation, middleEq⟩ :=
        ih knownTail notSubstitutedTail fresh fuel innerCopy middle innerAccepted'
      have tailResult : copyManyWithMacros macros innerFuel origin holes renames middle [] =
          some (copiedTail, final) := tailAccepted
      have tailEq : copiedTail = [] ∧ final = middle := by
        simp [copyManyWithMacros, operations] at tailResult
        exact ⟨tailResult.1.symm, tailResult.2.symm⟩
      have copiedArgumentsEq : copiedArguments = [innerCopy] := by
        rw [argumentsShape, tailEq.1]
      have outputEq : copied = .list
          (.atom {head with origin := some origin} :: [innerCopy]) := by
        rw [outputShape, copiedArgumentsEq]
      have finalEq : final = fresh := tailEq.2.trans middleEq
      rw [innerOutputEq] at innerRelation
      rw [outputEq, innerOutputEq]
      refine ⟨terminalCopy, rfl, ?_, finalEq⟩
      exact CopierCopyTree.macroCall head [macroCallChain tail terminal]
        [macroCallChainOutput origin tail terminalCopy] headKnown
        headNotSubstituted
        (CopierCopyTrees.cons (macroCallChain tail terminal)
          (macroCallChainOutput origin tail terminalCopy) [] []
          innerRelation CopierCopyTrees.nil)

/-- An accepted tree-certificate macro step whose template follows ordinary
list dispatch has an output satisfying the structural copy relation. This is
the bridge from the independent certificate checker to the concrete copier
lemmas used by proof-sharing transport. -/
theorem checkStep_success_copy_structure
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree)
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (safe : ∀ holes template,
      matchRule rule input = some (holes, template) →
        NeutralCopyTreeSafe (macroNames rules) template)
    :
    ∃ holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      CopierCopyTree (macroNames rules) holes [] origin template output ∧
      final = fresh := by
  obtain ⟨holes, template, member, matched, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  obtain ⟨relation, counter⟩ := copyWithMacros_tree_success_structure
    (macroNames rules) holes [] origin template (safe holes template matched)
    fresh fuel output final copied
  exact ⟨holes, template, member, matched, relation, counter⟩

/-- Checker-to-copier bridge for a matched template whose root is itself a
macro call. The match evidence fixes the copied template; registration and
non-substitution of its head ensure the production macro-call branch applies. -/
theorem checkStep_success_macro_call_structure
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (holes : Holes) (head : Atom)
    (arguments : List Tree)
    (matched : matchRule rule input =
      some (holes, .list (.atom head :: arguments)))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (fuelPositive : 0 < fuel)
    (safeArguments : NeutralCopyTreesSafe (macroNames rules) arguments)
    (known : (macroNames rules).contains head.name = true)
    (notSubstituted : (lookup head.name holes).isNone = true) :
    (origin, rule) ∈ rules ∧
      CopierCopyTree (macroNames rules) holes [] origin
        (.list (.atom head :: arguments)) output ∧ final = fresh := by
  obtain ⟨checkedHoles, template, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (checkedHoles, template) =
      (holes, .list (.atom head :: arguments)) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  have fuelEq : fuel - 1 + 1 = fuel := Nat.sub_add_cancel (by omega)
  rw [← fuelEq] at copied
  obtain ⟨relation, counter⟩ := copyWithMacros_macro_call_success_structure
    (macroNames rules) holes [] origin head arguments safeArguments known
    notSubstituted fresh (fuel - 1) output final copied
  exact ⟨member, relation, counter⟩

/-- Checker-to-copier bridge for any recursively mixed body consisting of
ordinary lists and registered, non-substituted macro calls. Unlike the
ordinary-only bridge, this supports nested and branching macro-call arguments. -/
theorem checkStep_success_dispatch_structure
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (safe : MacroAwareCopyTreeSafe (macroNames rules) holes template) :
    (origin, rule) ∈ rules ∧
      CopierCopyTree (macroNames rules) holes [] origin template output ∧
      final = fresh := by
  obtain ⟨checkedHoles, checkedTemplate, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (checkedHoles, checkedTemplate) = (holes, template) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  obtain ⟨relation, counter⟩ := copyWithMacros_dispatch_success_structure
    (macroNames rules) holes [] origin template safe fresh fuel output final copied
  exact ⟨member, relation, counter⟩

theorem checkStep_success_nested_macro_call_structure
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (holes : Holes) (outerHead innerHead : Atom)
    (innerArguments : List Tree)
    (matched : matchRule rule input = some (holes,
      .list (.atom outerHead :: [.list (.atom innerHead :: innerArguments)])))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (fuelEnough : 3 ≤ fuel)
    (safeInner : NeutralCopyTreesSafe (macroNames rules) innerArguments)
    (outerKnown : (macroNames rules).contains outerHead.name = true)
    (outerNotSubstituted : (lookup outerHead.name holes).isNone = true)
    (innerKnown : (macroNames rules).contains innerHead.name = true)
    (innerNotSubstituted : (lookup innerHead.name holes).isNone = true) :
    (origin, rule) ∈ rules ∧
      CopierCopyTree (macroNames rules) holes [] origin
        (.list (.atom outerHead :: [.list (.atom innerHead :: innerArguments)])) output ∧
      final = fresh := by
  obtain ⟨checkedHoles, template, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (checkedHoles, template) =
      (holes, .list (.atom outerHead :: [.list (.atom innerHead :: innerArguments)])) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  have fuelEq : fuel - 3 + 3 = fuel := Nat.sub_add_cancel (by omega)
  rw [← fuelEq] at copied
  obtain ⟨relation, counter⟩ := copyWithMacros_macro_call_one_nested_argument
    (macroNames rules) holes [] origin outerHead innerHead innerArguments safeInner
    outerKnown outerNotSubstituted innerKnown innerNotSubstituted fresh (fuel - 3)
    output final copied
  exact ⟨member, relation, counter⟩

/-- Checker bridge for an arbitrary finite single-argument macro-call chain
as the matched template. The fuel lower bound scales with the chain depth. -/
theorem checkStep_success_macro_call_chain_structure
    (rules : List (Nat × Tree)) (origin fuel fresh final : Nat)
    (rule input output : Tree) (holes : Holes) (heads : List Atom) (terminal : Tree)
    (matched : matchRule rule input = some (holes, macroCallChain heads terminal))
    (accepted : ExpansionCertificate.checkStep rules origin fuel fresh final
      rule input output = true)
    (fuelEnough : 2 * heads.length + 1 ≤ fuel)
    (safeTerminal : NeutralCopyTreeSafe (macroNames rules) terminal)
    (known : ∀ head, head ∈ heads → (macroNames rules).contains head.name = true)
    (notSubstituted : ∀ head, head ∈ heads →
      (lookup head.name holes).isNone = true) :
    (origin, rule) ∈ rules ∧
      ∃ terminalCopy,
        output = macroCallChainOutput origin heads terminalCopy ∧
        CopierCopyTree (macroNames rules) holes [] origin
          (macroCallChain heads terminal) output ∧ final = fresh := by
  obtain ⟨checkedHoles, template, member, checkedMatch, copied⟩ :=
    ExpansionCertificate.checkStep_sound accepted
  have payloadEq : (checkedHoles, template) = (holes, macroCallChain heads terminal) :=
    Option.some.inj (checkedMatch.symm.trans matched)
  cases payloadEq
  let chainCost := 2 * heads.length + 1
  have fuelEq : fuel - chainCost + chainCost = fuel := Nat.sub_add_cancel (by omega)
  rw [← fuelEq] at copied
  obtain ⟨terminalCopy, outputEq, relation, counter⟩ :=
    copyWithMacros_macro_call_chain_success_structure (macroNames rules) holes [] origin
      heads terminal safeTerminal known notSubstituted fresh (fuel - chainCost)
      output final copied
  exact ⟨member, terminalCopy, outputEq, relation, counter⟩

theorem copyWithMacros_reference_atom
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atom renamed : Atom)
    (fuelEnough : 1 ≤ fuel)
    (lookupFound : lookup atom.name renames = some renamed) :
    copyWithMacros macros fuel origin holes renames fresh (.atom atom) =
      some (.atom ⟨renamed.name, atom.origin, renamed.token⟩, fresh) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      simp [copyWithMacros, operations, lookupFound]

/-- Arbitrary finite branches of rename-resolved atom references copy by
ordinary congruence. Fuel is linear in constructor count, including the
sequential `copyMany` traversal. The recursive safety premise rejects macro
and special-form dispatch at every list node. The result is expressed through
a structural input/output relation to keep the proof independent of any
particular output-tree encoder. -/
theorem copyManyWithMacros_reference_trees
    (macros : List String) (renames : Renames) (trees : List Tree)
    (safe : ReferenceTreesSafe macros renames trees) :
    ∀ holes origin fresh fuel,
      referenceListFuel trees ≤ fuel →
      ∃ copies, copyManyWithMacros macros fuel origin holes renames fresh trees =
        some (copies, fresh) ∧
        ReferenceCopyTrees macros renames trees copies := by
  intro holes origin fresh fuel fuelEnough
  let treeMotive := fun tree : Tree =>
    ReferenceTreeSafe macros renames tree →
      ∀ holes origin fresh fuel,
        referenceTreeFuel tree ≤ fuel →
        ∃ copied, copyWithMacros macros fuel origin holes renames fresh tree =
          some (copied, fresh) ∧ ReferenceCopyTree macros renames tree copied
  let listMotive := fun items : List Tree =>
    ReferenceTreesSafe macros renames items →
      ∀ holes origin fresh fuel,
        referenceListFuel items ≤ fuel →
        ∃ copies, copyManyWithMacros macros fuel origin holes renames fresh items =
          some (copies, fresh) ∧
          ReferenceCopyTrees macros renames items copies
  have recursor := Tree.rec_1 (motive_1 := treeMotive) (motive_2 := listMotive)
    (fun atom safe => by
      rcases safe with ⟨renamed, lookupFound⟩
      intro holes origin fresh fuel fuelEnough
      have copied := copyWithMacros_reference_atom macros fuel origin fresh holes
        renames atom renamed (by
          simp [referenceTreeFuel, treeNodeCount] at fuelEnough ⊢
          omega)
        lookupFound
      exact ⟨.atom ⟨renamed.name, atom.origin, renamed.token⟩, copied,
        ReferenceCopyTree.atom atom renamed lookupFound⟩)
    (fun items childrenIH safe => by
      rcases safe with ⟨headSafe, childrenSafe⟩
      intro holes origin fresh fuel fuelEnough
      cases fuel with
      | zero =>
          simp [referenceTreeFuel, treeNodeCount_list] at fuelEnough
          omega
      | succ fuel =>
          have childrenBound : referenceListFuel items ≤ fuel := by
            rw [referenceTreeFuel_list] at fuelEnough
            omega
          obtain ⟨copies, childrenCopied, childrenRelation⟩ :=
            childrenIH childrenSafe holes origin fresh fuel childrenBound
          have childrenCopied' : (operations macros fuel).copyMany origin holes
              renames fresh items = some (copies, fresh) := by
            simpa [copyManyWithMacros] using childrenCopied
          have copied : copyWithMacros macros (fuel + 1) origin holes renames fresh
              (.list items) = some (.list copies, fresh) := by
            change (operations macros (fuel + 1)).copy origin holes renames fresh
              (.list items) = _
            rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
              items headSafe]
            simp [childrenCopied']
          exact ⟨.list copies, copied,
            ReferenceCopyTree.list items copies headSafe childrenRelation⟩)
    (by
      intro safe holes origin fresh fuel fuelEnough
      cases fuel with
      | zero => simp [referenceListFuel, treeListNodeCount] at fuelEnough
      | succ fuel =>
          refine ⟨[], ?_, ReferenceCopyTrees.nil⟩
          simp [copyManyWithMacros, operations])
    (fun head tail headIH tailIH safe => by
      rcases safe with ⟨headSafe, tailSafe⟩
      intro holes origin fresh fuel fuelEnough
      cases fuel with
      | zero => simp [referenceListFuel, treeListNodeCount] at fuelEnough
      | succ fuel =>
          rw [referenceListFuel_cons] at fuelEnough
          have headPos : 0 < referenceTreeFuel head := by
            cases head <;> simp [referenceTreeFuel, treeNodeCount, treeListNodeCount]
          have tailPos : 0 < referenceListFuel tail := by
            simp [referenceListFuel]
          have headBound : referenceTreeFuel head ≤ fuel := by
            omega
          have tailBound : referenceListFuel tail ≤ fuel := by
            omega
          obtain ⟨headCopy, headCopied, headRelation⟩ :=
            headIH headSafe holes origin fresh fuel headBound
          obtain ⟨tailCopies, tailCopied, tailRelation⟩ :=
            tailIH tailSafe holes origin fresh fuel tailBound
          refine ⟨headCopy :: tailCopies, ?_,
            ReferenceCopyTrees.cons head headCopy tail tailCopies headRelation tailRelation⟩
          have headCopied' : (operations macros fuel).copy origin holes renames fresh head =
              some (headCopy, fresh) := by
            simpa [copyWithMacros] using headCopied
          have tailCopied' : (operations macros fuel).copyMany origin holes renames fresh tail =
              some (tailCopies, fresh) := by
            simpa [copyManyWithMacros] using tailCopied
          change (do
            let (head', next) ← (operations macros fuel).copy origin holes renames fresh head
            let (tail', final) ← (operations macros fuel).copyMany origin holes renames next tail
            pure (head' :: tail', final)) = _
          simp [headCopied', tailCopied'])
    trees
  exact recursor safe holes origin fresh fuel fuelEnough

theorem copyWithMacros_reference_tree
    (macros : List String) (renames : Renames) (tree : Tree)
    (safe : ReferenceTreeSafe macros renames tree) :
    ∀ holes origin fresh fuel,
      referenceTreeFuel tree ≤ fuel →
      ∃ copied, copyWithMacros macros fuel origin holes renames fresh tree =
        some (copied, fresh) ∧ ReferenceCopyTree macros renames tree copied := by
  cases tree with
  | atom atom =>
      rcases safe with ⟨renamed, lookupFound⟩
      intro holes origin fresh fuel fuelEnough
      have copied := copyWithMacros_reference_atom macros fuel origin fresh holes
        renames atom renamed (by
          simp [referenceTreeFuel, treeNodeCount] at fuelEnough ⊢
          omega) lookupFound
      exact ⟨.atom ⟨renamed.name, atom.origin, renamed.token⟩, copied,
        ReferenceCopyTree.atom atom renamed lookupFound⟩
  | list items =>
      rcases safe with ⟨dispatch, childrenSafe⟩
      intro holes origin fresh fuel fuelEnough
      cases fuel with
      | zero =>
          simp [referenceTreeFuel, treeNodeCount_list] at fuelEnough
          omega
      | succ fuel =>
          have childrenBound : referenceListFuel items ≤ fuel := by
            rw [referenceTreeFuel_list] at fuelEnough
            omega
          obtain ⟨copies, childrenCopied, childrenRelation⟩ :=
            copyManyWithMacros_reference_trees macros renames items childrenSafe
              holes origin fresh fuel childrenBound
          have childrenCopied' : (operations macros fuel).copyMany origin holes
              renames fresh items = some (copies, fresh) := by
            simpa [copyManyWithMacros] using childrenCopied
          have copied : copyWithMacros macros (fuel + 1) origin holes renames fresh
              (.list items) = some (.list copies, fresh) := by
            change (operations macros (fuel + 1)).copy origin holes renames fresh
              (.list items) = _
            rw [copyNeutralList_uses_copyMany macros fuel origin holes renames fresh
              items dispatch]
            simp [childrenCopied']
          exact ⟨.list copies, copied,
            ReferenceCopyTree.list items copies dispatch childrenRelation⟩

/-- Arbitrary-length atom-pattern copying supplies the rename environment for
an arbitrary branching body tree whose references are all among the pattern
names. This composes the actual generated binder schedule with the generic
tree copier; every tree node is covered by `ReferenceCopyTree`. -/
theorem copyPatternWithMacros_atom_environment_reference_body
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (patternCopied : List Tree) (finalRenames : Renames) (body : Tree)
    (distinct : Lexical.distinctNames (sources.map Atom.name) = true)
    (bodySafe : PatternReferenceTreeSafe macros sources body)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + sources.length)) :
    ∃ copiedAtoms copiedBody,
      patternCopied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧
      copyWithMacros macros (referenceTreeFuel body) origin holes finalRenames
        (fresh + sources.length) body =
          some (copiedBody, fresh + sources.length) ∧
      ReferenceCopyTree macros finalRenames body copiedBody := by
  obtain ⟨copiedAtoms, patternShape, renameShape, lengthShape, _, lookupShape⟩ :=
    copyPatternWithMacros_atom_environment_lookup macros patternFuel holes renames
      fresh sources patternCopied finalRenames (fresh + sources.length) distinct accepted
  have resolves : ∀ name, name ∈ sources.map Atom.name →
      ∃ renamed, lookup name finalRenames = some renamed := by
    intro name member
    have lengthBound : sources.length ≤ copiedAtoms.length := by omega
    obtain ⟨copiedAtom, copiedAtomEq⟩ := patternBinderCopyLookup_some_of_name_mem
      name sources copiedAtoms lengthBound member
    have lookupResult := lookupShape name
    rw [copiedAtomEq] at lookupResult
    exact ⟨copiedAtom, by simpa [copiedAtomEq] using lookupResult⟩
  have targetSafe := patternReferenceTreeSafe_implies_referenceTreeSafe
    macros sources finalRenames body resolves bodySafe
  obtain ⟨copiedBody, bodyCopied, bodyRelation⟩ :=
    copyWithMacros_reference_tree macros finalRenames body targetSafe holes origin
      (fresh + sources.length) (referenceTreeFuel body) (by omega)
  exact ⟨copiedAtoms, copiedBody, patternShape, renameShape, lengthShape,
    bodyCopied, bodyRelation⟩

/-- Arbitrary-length atom patterns support shadowing as well: references in an
arbitrary branching body resolve through the actual rename-stack order, so a
later binder with the same spelling takes precedence. -/
theorem copyPatternWithMacros_atom_environment_reference_body_shadowing
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (patternCopied : List Tree) (finalRenames : Renames) (body : Tree)
    (bodySafe : PatternReferenceTreeSafe macros sources body)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + sources.length)) :
    ∃ copiedAtoms copiedBody,
      patternCopied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧
      copyWithMacros macros (referenceTreeFuel body) origin holes finalRenames
        (fresh + sources.length) body =
          some (copiedBody, fresh + sources.length) ∧
      ReferenceCopyTree macros finalRenames body copiedBody := by
  obtain ⟨copiedAtoms, patternShape, renameShape, lengthShape, _counter⟩ :=
    copyPatternWithMacros_atom_environment macros patternFuel holes renames
      fresh sources patternCopied finalRenames (fresh + sources.length) accepted
  have lookupShape : ∀ name,
      lookup name finalRenames =
        match patternBinderStackLookup name sources copiedAtoms with
        | some (binder, _offset) => some binder
        | none => lookup name renames := by
    intro name
    rw [renameShape, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq_stack]
    cases patternBinderStackLookup name sources copiedAtoms with
    | none => simp
    | some selected => cases selected with | mk binder offset => simp
  have resolves : ∀ name, name ∈ sources.map Atom.name →
      ∃ renamed, lookup name finalRenames = some renamed := by
    intro name member
    have copyLength : sources.length ≤ copiedAtoms.length := by omega
    obtain ⟨binder, offset, found, _offsetBound⟩ :=
      patternBinderStackLookup_some_of_name_mem name sources copiedAtoms
        copyLength member
    rw [lookupShape, found]
    exact ⟨binder, rfl⟩
  have targetSafe := patternReferenceTreeSafe_implies_referenceTreeSafe
    macros sources finalRenames body resolves bodySafe
  obtain ⟨copiedBody, bodyCopied, bodyRelation⟩ :=
    copyWithMacros_reference_tree macros finalRenames body targetSafe holes origin
      (fresh + sources.length) (referenceTreeFuel body) (by omega)
  exact ⟨copiedAtoms, copiedBody, patternShape, renameShape, lengthShape,
    bodyCopied, bodyRelation⟩

/-- A shadowing-selected pattern binder is the concrete rename target used by
the copier for a same-spelled reference in the copied body. This closes the
gap between the positional stack lookup and the output of the recursive body
copy; the emitted atom preserves the reference origin and the selected
generated binder's name/token. -/
theorem copyPatternWithMacros_atom_selected_reference_body_shadowing
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (patternCopies : List Atom) (patternCopied : List Tree)
    (finalRenames : Renames) (name : String) (selectedAtom : Atom)
    (localIndex : Nat) (reference : Atom)
    (selected : patternBinderStackLookup name sources patternCopies =
      some (selectedAtom, localIndex))
    (patternShape : patternCopied = patternCopies.map Tree.atom)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + sources.length))
    (referenceName : reference.name = name) :
    ∃ copiedBody,
      copyWithMacros macros (referenceTreeFuel (.atom reference)) origin holes
        finalRenames (fresh + sources.length) (.atom reference) =
          some (copiedBody, fresh + sources.length) ∧
      copiedBody = .atom ⟨selectedAtom.name, reference.origin, selectedAtom.token⟩ := by
  have atomMapInjective : ∀ left right : List Atom,
      left.map Tree.atom = right.map Tree.atom → left = right := by
    intro left
    induction left with
    | nil =>
        intro right equality
        cases right with
        | nil => rfl
        | cons head tail => simp at equality
    | cons head tail ih =>
        intro right equality
        cases right with
        | nil => simp at equality
        | cons other rest =>
            simp only [List.map_cons] at equality
            injection equality with headEq tailEq
            cases headEq
            have tailEquality := ih rest tailEq
            subst rest
            rfl
  have selectedNameMember : name ∈ sources.map Atom.name :=
    patternBinderStackLookup_some_implies_name_mem name sources patternCopies
      selectedAtom localIndex selected
  have bodySafe : PatternReferenceTreeSafe macros sources (.atom reference) := by
    simpa [PatternReferenceTreeSafe, referenceName] using selectedNameMember
  obtain ⟨copiedAtoms, copiedBody, copiedShape, renameShape, lengthShape,
      bodyCopied, bodyRelation⟩ :=
    copyPatternWithMacros_atom_environment_reference_body_shadowing
      macros patternFuel holes renames fresh origin sources patternCopied
      finalRenames (.atom reference)
      bodySafe
      accepted
  have copiedAtomsEq : copiedAtoms = patternCopies :=
    atomMapInjective copiedAtoms patternCopies (copiedShape.symm.trans patternShape)
  have lookupSelected : lookup name finalRenames = some selectedAtom := by
    rw [renameShape, copyMacroLookup_append, lookup_patternBinderRenamePairs_eq_stack,
      copiedAtomsEq]
    simp [selected]
  have lookupReference : lookup reference.name finalRenames = some selectedAtom := by
    rw [referenceName]
    exact lookupSelected
  have bodyRelation' : ReferenceCopyTree macros finalRenames
      (.atom reference) copiedBody := by
    simpa using bodyRelation
  have outputEq : copiedBody =
      .atom ⟨selectedAtom.name, reference.origin, selectedAtom.token⟩ := by
    cases bodyRelation' with
    | atom source renamed resolved =>
        have renamedEq : renamed = selectedAtom :=
          Option.some.inj (resolved.symm.trans lookupReference)
        subst renamed
        rfl
  exact ⟨copiedBody, bodyCopied, outputEq⟩

/-- Strengthen the body-reference bridge with the production token schedule:
the selected shadowing binder's emitted token is the generated identity at
its local pattern offset. This is the local fact needed to shift the token to
the flattened checked-match descriptor offset. -/
theorem copyPatternWithMacros_atom_selected_reference_body_token
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (patternCopies : List Atom) (patternCopied : List Tree)
    (finalRenames : Renames) (name : String) (selectedAtom : Atom)
    (localIndex : Nat) (reference : Atom)
    (selected : patternBinderStackLookup name sources patternCopies =
      some (selectedAtom, localIndex))
    (patternShape : patternCopied = patternCopies.map Tree.atom)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + sources.length))
    (referenceName : reference.name = name) :
    ∃ copiedBody,
      copyWithMacros macros (referenceTreeFuel (.atom reference)) origin holes
        finalRenames (fresh + sources.length) (.atom reference) =
          some (copiedBody, fresh + sources.length) ∧
      copiedBody = .atom ⟨selectedAtom.name, reference.origin, selectedAtom.token⟩ ∧
      selectedAtom.token = instantiateGeneratedToken fresh localIndex := by
  obtain ⟨copiedBody, bodyCopied, bodyShape⟩ :=
    copyPatternWithMacros_atom_selected_reference_body_shadowing
      macros patternFuel holes renames fresh origin sources patternCopies
      patternCopied finalRenames name selectedAtom localIndex reference selected
      patternShape accepted referenceName
  obtain ⟨copiedAtoms, copiedShape, _renameShape, copiedLength, _counter⟩ :=
    copyPatternWithMacros_atom_environment macros patternFuel holes renames fresh
      sources patternCopied finalRenames (fresh + sources.length) accepted
  have copiesLength : patternCopies.length = sources.length := by
    have mapLength := congrArg List.length (copiedShape.symm.trans patternShape)
    have atomLength : copiedAtoms.length = patternCopies.length := by
      simpa using mapLength
    exact atomLength.symm.trans copiedLength
  have tokenProfile : patternCopies.map Atom.token =
      NLisp.CMacroCopy.counterTokens fresh patternCopies.length := by
    calc
      patternCopies.map Atom.token =
          NLisp.CMacroCopy.patternTokens (patternCopies.map Tree.atom) :=
        (patternTokens_atom_map patternCopies).symm
      _ = NLisp.CMacroCopy.patternTokens patternCopied := by rw [patternShape]
      _ = (sequentialBinderOffsets (sources.map Tree.atom).length).map
            (instantiateGeneratedToken fresh) :=
        copyPatternWithMacros_profile_offsets macros patternFuel holes renames
          fresh (sources.map Tree.atom) patternCopied finalRenames
          (fresh + sources.length) accepted
      _ = NLisp.CMacroCopy.counterTokens fresh patternCopies.length := by
        rw [List.length_map, copiesLength]
        exact (counterTokens_eq_relativeOffsets fresh sources.length).symm
  have nameMember : name ∈ sources.map Atom.name :=
    patternBinderStackLookup_some_implies_name_mem name sources patternCopies
      selectedAtom localIndex selected
  obtain ⟨tokenBinder, tokenOffset, stackAt, _offsetBound, tokenEq⟩ :=
    patternBinderStackLookup_token_offset name sources patternCopies fresh
      copiesLength tokenProfile nameMember
  have selectedPair : (tokenBinder, tokenOffset) = (selectedAtom, localIndex) :=
    Option.some.inj (stackAt.symm.trans selected)
  have selectedBinder : tokenBinder = selectedAtom :=
    congrArg Prod.fst selectedPair
  have selectedOffset : tokenOffset = localIndex :=
    congrArg Prod.snd selectedPair
  subst tokenBinder
  subst tokenOffset
  exact ⟨copiedBody, bodyCopied, bodyShape, tokenEq⟩

/-- A selected pattern binder's token is preserved at any reference path in an
arbitrary safe body tree, including references nested below ordinary lists. -/
theorem copyPatternWithMacros_atom_selected_reference_path_token
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh origin : Nat) (sources : List Atom)
    (patternCopies : List Atom) (patternCopied : List Tree)
    (finalRenames : Renames) (body : Tree) (name : String)
    (selectedAtom reference : Atom) (localIndex : Nat) (path : List Nat)
    (selected : patternBinderStackLookup name sources patternCopies =
      some (selectedAtom, localIndex))
    (patternShape : patternCopied = patternCopies.map Tree.atom)
    (bodySafe : PatternReferenceTreeSafe macros sources body)
    (accepted : copyPatternWithMacros macros patternFuel holes renames fresh
      (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + sources.length))
    (referenceName : reference.name = name)
    (atPath : NLisp.CExpansion.treeAtPath body path = some (.atom reference)) :
    ∃ copiedBody,
      copyWithMacros macros (referenceTreeFuel body) origin holes finalRenames
        (fresh + sources.length) body = some (copiedBody, fresh + sources.length) ∧
      NLisp.CExpansion.treeAtPath copiedBody path =
        some (.atom ⟨selectedAtom.name, reference.origin,
          instantiateGeneratedToken fresh localIndex⟩) := by
  obtain ⟨_copiedAtoms, copiedBody, _shape, _renames, _length,
      bodyCopied, bodyRelation⟩ :=
    copyPatternWithMacros_atom_environment_reference_body_shadowing
      macros patternFuel holes renames fresh origin sources patternCopied
      finalRenames body bodySafe accepted
  obtain ⟨renamed, lookupSelected, copiedAtPath⟩ :=
    ReferenceCopyTree.treeAtPath_correspondence bodyRelation path reference atPath
  obtain ⟨_atomBody, _bodyCopied, _bodyShape, tokenSelected⟩ :=
    copyPatternWithMacros_atom_selected_reference_body_token
      macros patternFuel holes renames fresh origin sources patternCopies
      patternCopied finalRenames name selectedAtom localIndex reference selected
      patternShape accepted referenceName
  have atomMapInjective : ∀ left right : List Atom,
      left.map Tree.atom = right.map Tree.atom → left = right := by
    intro left
    induction left with
    | nil =>
        intro right equality
        cases right with
        | nil => rfl
        | cons head tail => simp at equality
    | cons head tail ih =>
        intro right equality
        cases right with
        | nil => simp at equality
        | cons other rest =>
            simp only [List.map_cons] at equality
            injection equality with headEq tailEq
            cases headEq
            have tailEquality := ih rest tailEq
            subst rest
            rfl
  have copiedAtomsEq : _copiedAtoms = patternCopies :=
    atomMapInjective _copiedAtoms patternCopies (_shape.symm.trans patternShape)
  have lookupBySelection : lookup name finalRenames = some selectedAtom := by
    rw [_renames, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq_stack, copiedAtomsEq]
    simp [selected]
  have renamedEq : renamed = selectedAtom := by
    have lookupResolved : lookup reference.name finalRenames = some selectedAtom := by
      rw [referenceName]
      exact lookupBySelection
    exact Option.some.inj (lookupSelected.symm.trans lookupResolved)
  subst renamed
  refine ⟨copiedBody, bodyCopied, ?_⟩
  simpa [tokenSelected] using copiedAtPath

/-- Shift the local body-reference token through counters consumed by earlier
match cases. If the checked schedule assigns this case base `fresh + shift`,
then a selected local binder at `localIndex` is emitted with the global token
at `shift + localIndex`. -/
theorem copyPatternWithMacros_atom_case_body_reference_shifted_token
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh shift origin : Nat) (sources : List Atom)
    (patternCopies : List Atom) (patternCopied : List Tree)
    (finalRenames : Renames) (name : String) (selectedAtom : Atom)
    (localIndex : Nat) (reference : Atom)
    (selected : patternBinderStackLookup name sources patternCopies =
      some (selectedAtom, localIndex))
    (patternShape : patternCopied = patternCopies.map Tree.atom)
    (accepted : copyPatternWithMacros macros patternFuel holes renames
      (fresh + shift) (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + shift + sources.length))
    (referenceName : reference.name = name) (globalOffset : Nat)
    (offsetMatches : globalOffset = shift + localIndex) :
    ∃ copiedBody,
      copyWithMacros macros (referenceTreeFuel (.atom reference)) origin holes
        finalRenames (fresh + shift + sources.length) (.atom reference) =
          some (copiedBody, fresh + shift + sources.length) ∧
      copiedBody = .atom ⟨selectedAtom.name, reference.origin,
        instantiateGeneratedToken fresh globalOffset⟩ := by
  obtain ⟨copiedBody, bodyCopied, bodyShape, localToken⟩ :=
    copyPatternWithMacros_atom_selected_reference_body_token
      macros patternFuel holes renames (fresh + shift) origin sources
      patternCopies patternCopied finalRenames name selectedAtom localIndex
      reference selected patternShape accepted referenceName
  have shiftedToken : selectedAtom.token =
      instantiateGeneratedToken fresh globalOffset := by
    calc
      selectedAtom.token = instantiateGeneratedToken (fresh + shift) localIndex :=
        localToken
      _ = instantiateGeneratedToken fresh (localIndex + shift) :=
        instantiateGeneratedToken_shift fresh shift localIndex
      _ = instantiateGeneratedToken fresh globalOffset := by
        rw [show localIndex + shift = globalOffset by omega]
  refine ⟨copiedBody, bodyCopied, ?_⟩
  rw [bodyShape, shiftedToken]

/-- Atom copying does not inspect the fuel value once one recursive step is
available. This lets a body atom extracted from a full case scan be compared
with the reference-tree copier, whose structural fuel is chosen separately. -/
theorem copyWithMacros_atom_fuel_irrelevant
    (macros : List String) (fuelLeft fuelRight origin : Nat)
    (holes : Holes) (renames : Renames) (fresh : Nat) (source : Atom)
    (leftEnough : 1 ≤ fuelLeft) (rightEnough : 1 ≤ fuelRight) :
    copyWithMacros macros fuelLeft origin holes renames fresh (.atom source) =
      copyWithMacros macros fuelRight origin holes renames fresh (.atom source) := by
  cases fuelLeft with
  | zero => omega
  | succ fuelLeft =>
      cases fuelRight with
      | zero => omega
      | succ fuelRight =>
          simp [copyWithMacros, operations]

/-- Successful pattern-name extraction certifies that the input row is exactly
an atom list, retaining the atom records as well as their spellings. -/
theorem patternNames_success_atom_list {trees : List Tree} {names : List String}
    (accepted : patternNames trees = some names) :
    ∃ atoms : List Atom, trees = atoms.map Tree.atom ∧
      names = atoms.map Atom.name := by
  induction trees generalizing names with
  | nil =>
      simp [patternNames] at accepted
      subst names
      exact ⟨[], rfl, rfl⟩
  | cons tree tail ih =>
      cases tree with
      | list items => simp [patternNames] at accepted
      | atom atom =>
          cases tailNames : patternNames tail with
          | none => simp [patternNames, tailNames] at accepted
          | some restNames =>
              simp [patternNames, tailNames] at accepted
              obtain ⟨restAtoms, treeShape, nameShape⟩ := ih tailNames
              refine ⟨atom :: restAtoms, ?_, ?_⟩
              · simp [treeShape]
              · simp only [List.map_cons]
                rw [← nameShape]
                exact accepted.symm

/-- Mapping atom lists into `Tree` is injective, so copied-tree row shapes can
be inverted back to the exact atom identities emitted by the pattern copier. -/
theorem treeAtomList_injective {left right : List Atom}
    (mappedEq : List.map Tree.atom left = List.map Tree.atom right) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons head tail => simp at mappedEq
  | cons head tail ih =>
      cases right with
      | nil => simp at mappedEq
      | cons other rest =>
          simp only [List.map_cons, List.cons.injEq] at mappedEq
          rcases mappedEq with ⟨headEq, tailEq⟩
          have atomEq : head = other := by
            cases headEq
            rfl
          subst other
          congr
          exact ih tailEq

/-- Lift the shifted reference-body token theorem to the fuel used by an
enclosing match-case scan. When its extracted body is an atom, positive-fuel
independence identifies the actual scanner result with the structural
reference-tree result. -/
theorem copyPatternWithMacros_atom_case_body_reference_shifted_token_at_fuel
    (macros : List String) (patternFuel : Nat) (holes : Holes)
    (renames : Renames) (fresh shift origin : Nat) (sources patternCopies : List Atom)
    (patternCopied : List Tree) (finalRenames : Renames) (name : String)
    (selectedAtom : Atom) (localIndex : Nat) (reference : Atom)
    (selected : patternBinderStackLookup name sources patternCopies =
      some (selectedAtom, localIndex))
    (patternShape : patternCopied = patternCopies.map Tree.atom)
    (patternAccepted : copyPatternWithMacros macros patternFuel holes renames
      (fresh + shift) (sources.map Tree.atom) =
        some (patternCopied, finalRenames, fresh + shift + sources.length))
    (referenceName : reference.name = name) (globalOffset : Nat)
    (offsetMatches : globalOffset = shift + localIndex)
    (bodyFuel : Nat) (copiedBody : Tree) (bodyFinal : Nat)
    (bodyFuelEnough : 1 ≤ bodyFuel)
    (bodyAccepted : copyWithMacros macros bodyFuel origin holes finalRenames
      (fresh + shift + sources.length) (.atom reference) =
        some (copiedBody, bodyFinal)) :
    copiedBody = .atom ⟨selectedAtom.name, reference.origin,
      instantiateGeneratedToken fresh globalOffset⟩ ∧
    bodyFinal = fresh + shift + sources.length := by
  obtain ⟨structuralBody, structuralAccepted, structuralShape⟩ :=
    copyPatternWithMacros_atom_case_body_reference_shifted_token macros patternFuel
      holes renames fresh shift origin sources patternCopies patternCopied
      finalRenames name selectedAtom localIndex reference selected patternShape
      patternAccepted referenceName globalOffset offsetMatches
  have structuralFuelEnough :
      1 ≤ referenceTreeFuel (.atom reference) := by
    simp [referenceTreeFuel, treeNodeCount]
  have fuelAgreement := copyWithMacros_atom_fuel_irrelevant macros bodyFuel
    (referenceTreeFuel (.atom reference)) origin holes finalRenames
    (fresh + shift + sources.length) reference bodyFuelEnough structuralFuelEnough
  have bodyAcceptedAtStructuralFuel := bodyAccepted
  rw [fuelAgreement] at bodyAcceptedAtStructuralFuel
  have outputsAgree : (copiedBody, bodyFinal) =
      (structuralBody, fresh + shift + sources.length) :=
    Option.some.inj (bodyAcceptedAtStructuralFuel.symm.trans structuralAccepted)
  constructor
  · calc
      copiedBody = structuralBody := congrArg Prod.fst outputsAgree
      _ = .atom ⟨selectedAtom.name, reference.origin,
          instantiateGeneratedToken fresh globalOffset⟩ := structuralShape
  · exact congrArg Prod.snd outputsAgree

/-- A successful full case scan exposes the pattern and body copier calls for
any nonempty-pattern case selected by the checked recursive schedule. The
local pattern copier starts at the root fresh counter plus the schedule's
source-derived case offset, so callers no longer need to supply a detached
per-case copy witness. -/
theorem copyCasesWithMacros_profile_extract_bound_pattern
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (outputs : List Tree) (caseIndex offsetBase patternLength : Nat)
    (accepted : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (offsetBaseEvidence : (matchCaseBinderOffsetBases sources).get? caseIndex =
      some offsetBase)
    (caseCountEvidence : (matchCaseBinderCounts sources).get? caseIndex =
      some patternLength)
    (patternNonempty : 0 < patternLength) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (patternFuel : Nat) (localNames : Renames)
        (copiedParameters : List Tree) (afterPattern : Nat) (copiedBody : Tree)
        (afterBody : Nat) (patternNameList : List String),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      patternLength = parameters.length ∧
      patternNames parameters = some patternNameList ∧
      copyPatternWithMacros macros patternFuel holes renames (fresh + offsetBase)
        parameters = some (copiedParameters, localNames, afterPattern) ∧
      copyWithMacros macros patternFuel origin holes localNames afterPattern body =
        some (copiedBody, afterBody) := by
  induction sources generalizing fuelBase origin fresh final renames outputs
      caseIndex offsetBase patternLength with
  | nil =>
      simp [matchCaseBinderCounts] at caseCountEvidence
  | emptyPattern body tail bodyAdvance tailAdvance bodyProfile tailSources ih =>
      cases caseIndex with
      | zero =>
          simp [matchCaseBinderCounts] at caseCountEvidence
          omega
      | succ index =>
          have tailCount : (matchCaseBinderCounts tailSources).get? index =
              some patternLength := by
            simpa [matchCaseBinderCounts] using caseCountEvidence
          have offsetMap := matchCaseBinderOffsetBases_emptyPattern_get?_tail
            (body := body) (tail := tail) (bodyAdvance := bodyAdvance)
            (tailAdvance := tailAdvance) (bodyProfile := bodyProfile)
            (tailSources := tailSources) index
          rw [offsetMap] at offsetBaseEvidence
          cases tailOffsetResult : (matchCaseBinderOffsetBases tailSources).get? index with
          | none => simp [tailOffsetResult] at offsetBaseEvidence
          | some tailOffset =>
              simp [tailOffsetResult] at offsetBaseEvidence
              have baseShift : offsetBase = tailOffset + bodyAdvance := by omega
              have acceptedHead : copyCasesWithMacros macros
                  (fuelBase + tail.length + 1) origin holes renames fresh
                  (.list [.list [], body] :: tail) = some (outputs, final) := by
                simpa [List.length, Nat.add_assoc] using accepted
              obtain ⟨copiedHeadBody, afterBody, copiedTail, bodyAccepted,
                  tailAccepted, headShape⟩ :=
                NLisp.MacroTermination.copyCasesWithMacros_default_parts macros
                  (fuelBase + tail.length) origin fresh final holes renames body tail
                  outputs acceptedHead
              have afterBodyEq : afterBody = fresh + bodyAdvance :=
                bodyProfile (fuelBase + tail.length) origin renames fresh
                  copiedHeadBody afterBody bodyAccepted
              have tailAccepted' : copyCasesWithMacros macros
                  (fuelBase + tail.length) origin holes renames afterBody tail =
                    some (copiedTail, final) := by
                simpa [copyCasesWithMacros] using tailAccepted
              obtain ⟨constructor, parameters, targetBody, patternFuel, localNames,
                  copiedParameters, afterPattern, copiedBody, targetAfterBody,
                  targetPatternNameList, caseAt, copiedCaseAt, lengthEq,
                  targetPatternNames, patternAccepted,
                  targetBodyAccepted⟩ :=
                ih (fuelBase := fuelBase) (origin := origin) (fresh := afterBody)
                  (final := final) (renames := renames) (outputs := copiedTail)
                  (caseIndex := index) (offsetBase := tailOffset)
                  (patternLength := patternLength) tailAccepted' tailOffsetResult
                  tailCount patternNonempty
              have freshEq : afterBody + tailOffset = fresh + offsetBase := by
                rw [afterBodyEq, baseShift]
                omega
              refine ⟨constructor, parameters, targetBody, patternFuel, localNames,
                copiedParameters, afterPattern, copiedBody, targetAfterBody,
                targetPatternNameList, ?_, ?_, lengthEq, targetPatternNames,
                ?_, targetBodyAccepted⟩
              · simpa using caseAt
              · simpa [headShape] using copiedCaseAt
              · rw [← freshEq]
                exact patternAccepted
  | boundPattern constructor parameters body tail bodyAdvance tailAdvance
      bodyProfile tailSources ih =>
      cases caseIndex with
      | zero =>
          have zeroBase : (matchCaseBinderOffsetBases
              (.boundPattern constructor parameters body tail bodyAdvance tailAdvance
                bodyProfile tailSources)).get? 0 = some 0 := by
            simp [matchCaseBinderOffsetBases]
          have baseEq : offsetBase = 0 :=
            (Option.some.inj (zeroBase.symm.trans offsetBaseEvidence)).symm
          have zeroCount : (matchCaseBinderCounts
              (.boundPattern constructor parameters body tail bodyAdvance tailAdvance
                bodyProfile tailSources)).get? 0 = some parameters.length := by
            simp [matchCaseBinderCounts]
          have patternLengthEq : patternLength = parameters.length :=
            Option.some.inj (caseCountEvidence.symm.trans zeroCount)
          have acceptedHead : copyCasesWithMacros macros
              (fuelBase + tail.length + 1) origin holes renames fresh
              (.list [.list (constructor :: parameters), body] :: tail) =
                some (outputs, final) := by
            simpa [List.length, Nat.add_assoc] using accepted
          have rows := NLisp.MacroTermination.copyCasesWithMacros_success_caseRows
            macros (fuelBase + tail.length + 1) origin holes renames fresh
            (.list [.list (constructor :: parameters), body] :: tail) outputs final
            acceptedHead
          cases rows with
          | pattern rowConstructor rowParameters rowBody rowTail rowNames namesMatch
              namesDistinct tailRows =>
              have namesMatch' : patternNames parameters = some rowNames := by
                simpa using namesMatch
              obtain ⟨copiedParameters, localNames, afterPattern, copiedBody,
                  afterBody, copiedTail, patternAccepted, bodyAccepted,
                  _tailAccepted, copiedShape⟩ :=
                NLisp.MacroTermination.copyCasesWithMacros_pattern_parts macros
                  (fuelBase + tail.length) origin fresh final holes renames constructor
                  parameters body tail outputs rowNames namesMatch' namesDistinct acceptedHead
              have patternAccepted' : copyPatternWithMacros macros
                  (fuelBase + tail.length) holes renames fresh parameters =
                    some (copiedParameters, localNames, afterPattern) := by
                simpa [copyPatternWithMacros] using patternAccepted
              refine ⟨constructor, parameters, body, fuelBase + tail.length,
                localNames, copiedParameters, afterPattern, copiedBody, afterBody,
                rowNames, ?_, ?_, patternLengthEq, namesMatch', ?_, bodyAccepted⟩
              · simp
              · simp [copiedShape]
              · simpa [baseEq] using patternAccepted'
      | succ index =>
          have tailCount : (matchCaseBinderCounts tailSources).get? index =
              some patternLength := by
            simpa [matchCaseBinderCounts] using caseCountEvidence
          have offsetMap := matchCaseBinderOffsetBases_get?_tail
            (constructor := constructor) (parameters := parameters) (body := body)
            (tail := tail) (bodyAdvance := bodyAdvance) (tailAdvance := tailAdvance)
            (bodyProfile := bodyProfile) (tailSources := tailSources) index
          rw [offsetMap] at offsetBaseEvidence
          cases tailOffsetResult : (matchCaseBinderOffsetBases tailSources).get? index with
          | none => simp [tailOffsetResult] at offsetBaseEvidence
          | some tailOffset =>
              simp [tailOffsetResult] at offsetBaseEvidence
              have baseShift : offsetBase = tailOffset + parameters.length + bodyAdvance := by
                omega
              have acceptedHead : copyCasesWithMacros macros
                  (fuelBase + tail.length + 1) origin holes renames fresh
                  (.list [.list (constructor :: parameters), body] :: tail) =
                    some (outputs, final) := by
                simpa [List.length, Nat.add_assoc] using accepted
              have rows := NLisp.MacroTermination.copyCasesWithMacros_success_caseRows
                macros (fuelBase + tail.length + 1) origin holes renames fresh
                (.list [.list (constructor :: parameters), body] :: tail) outputs final
                acceptedHead
              cases rows with
              | pattern rowConstructor rowParameters rowBody rowTail rowNames namesMatch
                  namesDistinct tailRows =>
                  have namesMatch' : patternNames parameters = some rowNames := by
                    simpa using namesMatch
                  obtain ⟨_copiedParameters, localNames, afterPattern, _copiedBody,
                      afterBody, copiedTail, patternAccepted, bodyAccepted,
                      tailAccepted, copiedHeadShape⟩ :=
                    NLisp.MacroTermination.copyCasesWithMacros_pattern_parts macros
                      (fuelBase + tail.length) origin fresh final holes renames
                      constructor parameters body tail outputs rowNames namesMatch'
                      namesDistinct acceptedHead
                  have patternAccepted' : copyPatternWithMacros macros
                      (fuelBase + tail.length) holes renames fresh parameters =
                        some (_copiedParameters, localNames, afterPattern) := by
                    simpa [copyPatternWithMacros] using patternAccepted
                  have afterPatternEq : afterPattern = fresh + parameters.length :=
                    copyPatternWithMacros_counter macros (fuelBase + tail.length) holes
                      renames fresh parameters _copiedParameters localNames afterPattern
                      patternAccepted'
                  have afterBodyEq : afterBody = fresh + parameters.length + bodyAdvance := by
                    calc
                      afterBody = afterPattern + bodyAdvance :=
                        bodyProfile (fuelBase + tail.length) origin localNames afterPattern
                          _copiedBody afterBody bodyAccepted
                      _ = fresh + parameters.length + bodyAdvance := by rw [afterPatternEq]
                  have tailAccepted' : copyCasesWithMacros macros
                      (fuelBase + tail.length) origin holes renames afterBody tail =
                        some (copiedTail, final) := by
                    simpa [copyCasesWithMacros] using tailAccepted
                  obtain ⟨targetConstructor, targetParameters, targetBody, patternFuel,
                      targetNames, targetCopies, targetAfterPattern, targetCopiedBody,
                      targetAfterBody, targetPatternNameList, targetCaseAt,
                      targetCopiedCaseAt, targetLengthEq, targetPatternNames,
                      targetPatternAccepted,
                      targetBodyAccepted⟩ :=
                    ih (fuelBase := fuelBase) (origin := origin) (fresh := afterBody)
                      (final := final) (renames := renames) (outputs := copiedTail)
                      (caseIndex := index) (offsetBase := tailOffset)
                      (patternLength := patternLength) tailAccepted' tailOffsetResult
                      tailCount patternNonempty
                  have freshEq : afterBody + tailOffset = fresh + offsetBase := by
                    rw [afterBodyEq, baseShift]
                    omega
                  refine ⟨targetConstructor, targetParameters, targetBody, patternFuel,
                    targetNames, targetCopies, targetAfterPattern, targetCopiedBody,
                    targetAfterBody, targetPatternNameList, ?_, ?_, targetLengthEq,
                    targetPatternNames, ?_, targetBodyAccepted⟩
                  · simpa using targetCaseAt
                  · simpa [copiedHeadShape] using targetCopiedCaseAt
                  · rw [← freshEq]
                    exact targetPatternAccepted

/-- The same extraction result, now exposing source and copied binder atoms.
This is the form consumed by shadowing lookup and typed generated-binding
transport; both atom lists are recovered from successful production copier
operations rather than supplied by the caller. -/
theorem copyCasesWithMacros_profile_extract_bound_pattern_atoms
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (outputs : List Tree) (caseIndex offsetBase patternLength : Nat)
    (accepted : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (offsetBaseEvidence : (matchCaseBinderOffsetBases sources).get? caseIndex =
      some offsetBase)
    (caseCountEvidence : (matchCaseBinderCounts sources).get? caseIndex =
      some patternLength)
    (patternNonempty : 0 < patternLength) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (patternFuel : Nat) (localNames : Renames)
        (copiedParameters : List Tree) (afterPattern : Nat) (copiedBody : Tree)
        (afterBody : Nat) (patternAtoms copiedAtoms : List Atom),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      patternLength = parameters.length ∧
      parameters = patternAtoms.map Tree.atom ∧
      copiedParameters = copiedAtoms.map Tree.atom ∧
      patternNames parameters = some (patternAtoms.map Atom.name) ∧
      localNames = patternBinderRenamePairs patternAtoms copiedAtoms ++ renames ∧
      copiedAtoms.length = patternAtoms.length ∧
      afterPattern = fresh + offsetBase + patternAtoms.length ∧
      copyPatternWithMacros macros patternFuel holes renames (fresh + offsetBase)
        parameters = some (copiedParameters, localNames, afterPattern) ∧
      copyWithMacros macros patternFuel origin holes localNames afterPattern body =
        some (copiedBody, afterBody) := by
  obtain ⟨constructor, parameters, body, patternFuel, localNames, copiedParameters,
      afterPattern, copiedBody, afterBody, patternNameList, caseAt, copiedCaseAt,
      lengthEq, namesAccepted, patternAccepted, bodyAccepted⟩ :=
    copyCasesWithMacros_profile_extract_bound_pattern sources fuelBase origin fresh
      final renames outputs caseIndex offsetBase patternLength accepted
      offsetBaseEvidence caseCountEvidence patternNonempty
  obtain ⟨patternAtoms, sourceShape, sourceNames⟩ :=
    patternNames_success_atom_list namesAccepted
  have patternAcceptedAtoms : copyPatternWithMacros macros patternFuel holes renames
      (fresh + offsetBase) (patternAtoms.map Tree.atom) =
        some (copiedParameters, localNames, afterPattern) := by
    rw [← sourceShape]
    exact patternAccepted
  obtain ⟨copiedAtoms, copiedShape, environmentShape, copiedLength, _counter⟩ :=
    copyPatternWithMacros_atom_environment macros patternFuel holes renames
      (fresh + offsetBase) patternAtoms copiedParameters localNames afterPattern
      patternAcceptedAtoms
  refine ⟨constructor, parameters, body, patternFuel, localNames, copiedParameters,
    afterPattern, copiedBody, afterBody, patternAtoms, copiedAtoms, caseAt,
    copiedCaseAt, lengthEq, sourceShape, copiedShape, ?_, environmentShape,
    copiedLength, ?_, patternAccepted, bodyAccepted⟩
  rw [← sourceNames]
  · exact namesAccepted
  · simpa [sourceShape] using _counter

/-- A selected atom reference in any nonempty case of a successful profiled
case scan is copied with the token assigned at the case's global schedule
offset. This packages whole-scan extraction, atom-list recovery, and the
scanner-fuel shifted-token theorem; callers provide only the binder selection
and the equality between the requested global offset and the case base plus
its local position. -/
theorem copyCasesWithMacros_profile_selected_body_atom_token
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (outputs : List Tree) (caseIndex offsetBase patternLength : Nat)
    (accepted : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (offsetBaseEvidence : (matchCaseBinderOffsetBases sources).get? caseIndex =
      some offsetBase)
    (caseCountEvidence : (matchCaseBinderCounts sources).get? caseIndex =
      some patternLength)
    (patternNonempty : 0 < patternLength) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (copiedParameters : List Tree) (afterPattern : Nat) (copiedBody : Tree)
        (afterBody : Nat) (patternAtoms copiedAtoms : List Atom),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      parameters = patternAtoms.map Tree.atom ∧
      copiedParameters = copiedAtoms.map Tree.atom ∧
      afterPattern = fresh + offsetBase + patternAtoms.length ∧
      (∀ (name : String) (selectedAtom reference : Atom) (localIndex globalOffset : Nat),
        patternBinderStackLookup name patternAtoms copiedAtoms =
          some (selectedAtom, localIndex) →
        reference.name = name → globalOffset = offsetBase + localIndex →
        body = .atom reference →
        copiedBody = .atom ⟨selectedAtom.name, reference.origin,
          instantiateGeneratedToken fresh globalOffset⟩ ∧
        afterBody = afterPattern) := by
  obtain ⟨constructor, parameters, body, patternFuel, localRenames,
      copiedParameters, afterPattern, copiedBody, afterBody, patternAtoms,
      copiedAtoms, caseAt, copiedCaseAt, _lengthEq, sourceShape, copiedShape,
      _names, _environment, _copiedLength, afterPatternEq, patternAccepted,
      bodyAccepted⟩ :=
    copyCasesWithMacros_profile_extract_bound_pattern_atoms sources fuelBase origin
      fresh final renames outputs caseIndex offsetBase patternLength accepted
      offsetBaseEvidence caseCountEvidence patternNonempty
  refine ⟨constructor, parameters, body, copiedParameters, afterPattern,
    copiedBody, afterBody, patternAtoms,
    copiedAtoms, caseAt, copiedCaseAt, sourceShape, copiedShape,
    afterPatternEq, ?_⟩
  intro name selectedAtom reference localIndex globalOffset selected referenceName
    offsetMatches bodyShape
  have positiveFuel : 1 ≤ patternFuel := by
    cases patternFuel with
    | zero =>
        have emptyParameters : parameters = [] := by
          simpa [copyPatternWithMacros, operations] using patternAccepted
        have : patternLength = 0 := by
          simpa [emptyParameters] using _lengthEq
        omega
    | succ fuel => omega
  have patternAcceptedAtoms : copyPatternWithMacros macros patternFuel holes renames
      (fresh + offsetBase) (patternAtoms.map Tree.atom) =
        some (copiedParameters, localRenames, afterPattern) := by
    rw [← sourceShape]
    exact patternAccepted
  rw [afterPatternEq] at patternAcceptedAtoms
  have bodyAcceptedAtom : copyWithMacros macros patternFuel origin holes
      localRenames afterPattern (.atom reference) = some (copiedBody, afterBody) := by
    rw [bodyShape] at bodyAccepted
    exact bodyAccepted
  rw [afterPatternEq] at bodyAcceptedAtom
  have tokenResult := copyPatternWithMacros_atom_case_body_reference_shifted_token_at_fuel
    macros patternFuel holes renames fresh offsetBase origin patternAtoms copiedAtoms
    copiedParameters localRenames name selectedAtom localIndex reference selected
    copiedShape patternAcceptedAtoms referenceName globalOffset offsetMatches
    patternFuel copiedBody afterBody positiveFuel bodyAcceptedAtom
  refine ⟨tokenResult.1, ?_⟩
  calc
    afterBody = fresh + offsetBase + patternAtoms.length := tokenResult.2
    _ = afterPattern := afterPatternEq.symm

/-- Case-scan variant for nested body references. The profile exposes the
actual case copy; reference-safe body evidence lets its successful copier
result retain a reference path through ordinary-list descent. -/
theorem copyCasesWithMacros_profile_selected_body_path_token
    {macros : List String} {holes : Holes} {cases : List Tree} {advance : Nat}
    (sources : NLisp.MacroContractPreservation.RecursiveMacroCopyProfileCaseSources
      macros holes cases advance)
    (fuelBase origin fresh final : Nat) (renames : Renames)
    (outputs : List Tree) (caseIndex offsetBase patternLength : Nat)
    (accepted : copyCasesWithMacros macros (fuelBase + cases.length) origin holes
      renames fresh cases = some (outputs, final))
    (offsetBaseEvidence : (matchCaseBinderOffsetBases sources).get? caseIndex =
      some offsetBase)
    (caseCountEvidence : (matchCaseBinderCounts sources).get? caseIndex =
      some patternLength)
    (patternNonempty : 0 < patternLength) :
    ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
        (copiedParameters : List Tree) (afterPattern : Nat) (copiedBody : Tree)
        (afterBody : Nat) (patternAtoms copiedAtoms : List Atom),
      cases.get? caseIndex = some (.list [.list (constructor :: parameters), body]) ∧
      outputs.get? caseIndex =
        some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
      parameters = patternAtoms.map Tree.atom ∧
      copiedParameters = copiedAtoms.map Tree.atom ∧
      afterPattern = fresh + offsetBase + patternAtoms.length ∧
      (∀ (name : String) (selectedAtom reference : Atom) (localIndex globalOffset : Nat)
          (path : List Nat),
        patternBinderStackLookup name patternAtoms copiedAtoms =
          some (selectedAtom, localIndex) →
        reference.name = name → globalOffset = offsetBase + localIndex →
        PatternReferenceTreeSafe macros patternAtoms body →
        NLisp.CExpansion.treeAtPath body path = some (.atom reference) →
        ∃ copiedAtPath : Tree,
          NLisp.CExpansion.treeAtPath copiedBody path =
            some (.atom ⟨selectedAtom.name, reference.origin,
              instantiateGeneratedToken fresh globalOffset⟩) ∧
          afterBody = afterPattern) := by
  obtain ⟨constructor, parameters, body, patternFuel, localRenames,
      copiedParameters, afterPattern, copiedBody, afterBody, patternAtoms,
      copiedAtoms, caseAt, copiedCaseAt, _lengthEq, sourceShape, copiedShape,
      _names, _environment, _copiedLength, afterPatternEq, patternAccepted,
      bodyAccepted⟩ :=
    copyCasesWithMacros_profile_extract_bound_pattern_atoms sources fuelBase origin
      fresh final renames outputs caseIndex offsetBase patternLength accepted
      offsetBaseEvidence caseCountEvidence patternNonempty
  refine ⟨constructor, parameters, body, copiedParameters, afterPattern,
    copiedBody, afterBody, patternAtoms, copiedAtoms, caseAt, copiedCaseAt,
    sourceShape, copiedShape, afterPatternEq, ?_⟩
  intro name selectedAtom reference localIndex globalOffset path selected
    referenceName offsetMatches bodySafe atPath
  have positiveFuel : 1 ≤ patternFuel := by
    cases patternFuel with
    | zero =>
        have emptyParameters : parameters = [] := by
          simpa [copyPatternWithMacros, operations] using patternAccepted
        have : patternLength = 0 := by
          simpa [emptyParameters] using _lengthEq
        omega
    | succ fuel => omega
  have patternAcceptedAtoms : copyPatternWithMacros macros patternFuel holes renames
      (fresh + offsetBase) (patternAtoms.map Tree.atom) =
        some (copiedParameters, localRenames, afterPattern) := by
    rw [← sourceShape]
    exact patternAccepted
  rw [afterPatternEq] at patternAcceptedAtoms bodyAccepted
  obtain ⟨environmentAtoms, _canonicalBody, environmentShape, renameShape,
      _environmentLength, _canonicalCopied, canonicalRelation⟩ :=
    copyPatternWithMacros_atom_environment_reference_body_shadowing
      macros patternFuel holes renames (fresh + offsetBase) origin patternAtoms
      copiedParameters localRenames body bodySafe patternAcceptedAtoms
  have bodyReferenceSafe : ReferenceTreeSafe macros localRenames body :=
    canonicalRelation.sourceSafe
  obtain ⟨scannedRelation, scannedCounter⟩ :=
    copyWithMacros_tree_success_structure macros holes localRenames origin body
      (referenceTreeSafe_implies_neutralCopyTreeSafe macros localRenames body
        bodyReferenceSafe)
      (fresh + offsetBase + patternAtoms.length) patternFuel copiedBody afterBody
      bodyAccepted
  have referenceRelation : ReferenceCopyTree macros localRenames body copiedBody :=
    CopierCopyTree.referenceTree scannedRelation
      bodyReferenceSafe
  obtain ⟨renamed, lookupReference, copiedPath⟩ :=
    ReferenceCopyTree.treeAtPath_correspondence referenceRelation path reference atPath
  have environmentAtomsEq : environmentAtoms = copiedAtoms := by
    have mapsEq : environmentAtoms.map Tree.atom = copiedAtoms.map Tree.atom := by
      calc
        environmentAtoms.map Tree.atom = copiedParameters := environmentShape.symm
        _ = copiedAtoms.map Tree.atom := copiedShape
    exact treeAtomList_injective mapsEq
  have lookupSelected : lookup name localRenames = some selectedAtom := by
    rw [renameShape, copyMacroLookup_append,
      lookup_patternBinderRenamePairs_eq_stack, environmentAtomsEq]
    simp [selected]
  have lookupReferenceSelected : lookup reference.name localRenames =
      some selectedAtom := by
    rw [referenceName]
    exact lookupSelected
  have renamedEq : renamed = selectedAtom :=
    Option.some.inj (lookupReference.symm.trans lookupReferenceSelected)
  have tokenLocal : selectedAtom.token =
      instantiateGeneratedToken (fresh + offsetBase) localIndex := by
    obtain ⟨_, _, _, token⟩ :=
      copyPatternWithMacros_atom_selected_reference_body_token
        macros patternFuel holes renames (fresh + offsetBase) origin patternAtoms
        copiedAtoms copiedParameters localRenames name selectedAtom localIndex
        reference selected copiedShape patternAcceptedAtoms referenceName
    exact token
  have tokenGlobal : selectedAtom.token = instantiateGeneratedToken fresh globalOffset := by
    calc
      selectedAtom.token = instantiateGeneratedToken (fresh + offsetBase) localIndex := tokenLocal
      _ = instantiateGeneratedToken fresh (localIndex + offsetBase) :=
        instantiateGeneratedToken_shift fresh offsetBase localIndex
      _ = instantiateGeneratedToken fresh globalOffset := by
        rw [show localIndex + offsetBase = globalOffset by omega]
  subst renamed
  refine ⟨.atom ⟨selectedAtom.name, reference.origin,
    instantiateGeneratedToken fresh globalOffset⟩, ?_, ?_⟩
  · simpa [tokenGlobal] using copiedPath
  · calc
      afterBody = fresh + offsetBase + patternAtoms.length := scannedCounter
      _ = afterPattern := afterPatternEq.symm

end NLisp.ProofSharing
