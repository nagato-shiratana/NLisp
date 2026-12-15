import NLisp.CExpansion
import NLisp.MacroTermination

/-!
  A small executable reference model for the part of C macro expansion used in
  the paper experiment.  It deliberately starts after decoding and typing.
  `CMacroCopy` is used for the hygienic copy operation; this file supplies the
  missing outer machine which repeatedly selects and expands a macro call.
-/
namespace NLisp.MacroReferenceModel

open CMacroCopy CExpansion MacroTermination

/- Atom origins are only useful for termination if they name a rule in the
   active program. Track that invariant independently of syntax shape so the
   atom-copy branches can establish it uniformly. -/
def RuleOwnerValid (rules : List (Nat × Tree)) (owner : Nat) : Prop :=
  ∃ rule, (owner, rule) ∈ rules

/-- Every registered macro rule comes from source syntax that reserves the
    generated-binder namespace. This is required by the checked-step frontier
    bridge: otherwise copying a binder can create a macro head that has no
    corresponding static call in the source template. -/
def SourceRulesValid (rules : List (Nat × Tree)) : Prop :=
  ∀ owner rule, (owner, rule) ∈ rules → sourceAtomsValid rule = true

/-- A termination graph is accepted only when it was extracted from the
    complete ordered rule table and every resulting edge passes the rank
    checker. Keeping both checks together prevents a local row or a rank list
    for a different edge table from being mistaken for the program graph. -/
structure CheckedMacroGraph (rules : List (Nat × Tree)) where
  graphFuel : Nat
  edges : List Edge
  ranks : List Nat
  rowsAccepted : graphRows graphFuel rules 0 rules = some edges
  ranksAccepted : checkRanks edges ranks = true

/-- The complete assumptions for a source-safe, rank-checked macro program.
    The ordered `rules` parameter is shared by source validation, graph
    extraction, and C-step execution, so a proof cannot silently mix tables. -/
structure CheckedMacroProgram (rules : List (Nat × Tree)) where
  sourceRulesValid : SourceRulesValid rules
  graph : CheckedMacroGraph rules

/-- Recover the rule's graph position from membership in the full ordered
    rules, then attach any template static call to its accepted edge and rank.
    Callers do not supply the parent rule's graph-row index or suffix. -/
theorem CheckedMacroGraph.staticCall_rank_edge
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (owner : Nat) (rule : Tree) (holes : List String) (template : Tree)
    (target : Nat) (member : (owner, rule) ∈ rules)
    (parsed : parameters rule = some (holes, template))
    (call : StaticCall rules holes template target) :
    ∃ index, (target, index) ∈ graph.edges ∧
      rank graph.ranks target < rank graph.ranks index ∧
      ∃ pre suffix, rules = pre ++ (owner, rule) :: suffix ∧ index = pre.length := by
  obtain ⟨index, edge, pre, suffix, split, indexEq⟩ :=
    graphRows_member_static_call_edge graph.graphFuel rules owner rule holes template
      target graph.edges member parsed call graph.rowsAccepted
  exact ⟨index, edge, checkRanks_decreases graph.ranksAccepted edge,
    pre, suffix, split, indexEq⟩

inductive AtomOccurs : Atom → Tree → Prop where
  | here (atom : Atom) : AtomOccurs atom (.atom atom)
  | inList {atom : Atom} {child : Tree} {items : List Tree} :
      child ∈ items → AtomOccurs atom child → AtomOccurs atom (.list items)

inductive AtomOccursInList (atom : Atom) : List Tree → Prop where
  | head {tree tail} : AtomOccurs atom tree → AtomOccursInList atom (tree :: tail)
  | tail {tree tail} : AtomOccursInList atom tail → AtomOccursInList atom (tree :: tail)

theorem AtomOccursInList.of_member {atom : Atom} {child : Tree} {items : List Tree}
    (member : child ∈ items) (occurs : AtomOccurs atom child) : AtomOccursInList atom items := by
  induction items generalizing child with
  | nil => simp at member
  | cons item tail ih =>
      simp only [List.mem_cons] at member
      rcases member with same | rest
      · subst item
        exact .head occurs
      · exact .tail (ih rest occurs)

theorem AtomOccursInList.exists_member {atom : Atom} {items : List Tree}
    (occurs : AtomOccursInList atom items) :
    ∃ child, child ∈ items ∧ AtomOccurs atom child := by
  induction occurs with
  | head treeOccurs => exact ⟨_, by simp, treeOccurs⟩
  | tail _ ih =>
      obtain ⟨child, member, childOccurs⟩ := ih
      exact ⟨child, List.mem_cons_of_mem _ member, childOccurs⟩

/-- Source validation reserves the generated-binder namespace throughout the
    syntax tree. This is the invariant needed to rule out a copied lexical
    binder accidentally becoming a registered macro head. -/
theorem sourceAtomsValid_no_generated_name (tree : Tree) :
    sourceAtomsValid tree = true → ∀ atom, AtomOccurs atom tree →
      hasGeneratedBinderNamePrefix atom.name = false := by
  refine Tree.rec
    (motive_1 := fun tree => sourceAtomsValid tree = true → ∀ atom,
      AtomOccurs atom tree → hasGeneratedBinderNamePrefix atom.name = false)
    (motive_2 := fun items => sourceAtomsValid (.list items) = true → ∀ (atom : Atom),
      AtomOccursInList atom items → hasGeneratedBinderNamePrefix atom.name = false)
    ?_ ?_ ?_ ?_ tree
  · intro current currentValid atom occurs
    cases occurs
    simp [sourceAtomsValid] at currentValid
    exact currentValid.2
  · intro items childrenValid itemsValid atom occurs
    cases occurs with
    | inList member nested =>
        exact childrenValid itemsValid atom (AtomOccursInList.of_member member nested)
  · intro _ atom occurs
    cases occurs
  · intro head tail headValid tailValid valid atom occurs
    simp [sourceAtomsValid] at valid
    cases occurs with
    | head inner => exact headValid valid.1 atom inner
    | tail inner => exact tailValid valid.2 atom inner

private theorem exists_of_mem_filterMap {α β : Type} (f : α → Option β) :
    ∀ {items : List α} {value : β}, value ∈ items.filterMap f →
      ∃ item, item ∈ items ∧ f item = some value := by
  intro items
  induction items with
  | nil =>
      intro value member
      simp [List.filterMap] at member
  | cons head tail ih =>
      intro value member
      cases selected : f head with
      | none =>
          simp only [List.filterMap, selected, List.mem_cons] at member
          obtain ⟨item, itemMem, itemValue⟩ := ih member
          exact ⟨item, List.mem_cons_of_mem _ itemMem, itemValue⟩
      | some first =>
          simp only [List.filterMap, selected, List.mem_cons] at member
          rcases member with same | later
          · subst value
            exact ⟨head, by simp, selected⟩
          · obtain ⟨item, itemMem, itemValue⟩ := ih later
            exact ⟨item, List.mem_cons_of_mem _ itemMem, itemValue⟩

/-- If every rule came from source-validated syntax, no registered macro head
    can collide with a generated lexical-binder name. -/
theorem valid_rules_macro_names_no_generated_prefix (rules : List (Nat × Tree))
    (valid : ∀ owner rule, (owner, rule) ∈ rules → sourceAtomsValid rule = true) :
    ∀ name, name ∈ CMacroCopy.macroNames rules →
      hasGeneratedBinderNamePrefix name = false := by
  intro name member
  let extract : (Nat × Tree) → Option String := fun (_, rule) =>
    match rule with
    | .list [.list (.atom head :: _), _, _, _] => some head.name
    | _ => none
  change name ∈ List.filterMap extract rules at member
  obtain ⟨⟨owner, rule⟩, ruleMem, selected⟩ :=
    exists_of_mem_filterMap extract member
  have selectedExtract : extract (owner, rule) = some name := by
    simpa [extract] using selected
  cases rule with
  | atom atom => simp [extract] at selectedExtract
  | list items =>
      cases items with
      | nil => simp [extract] at selectedExtract
      | cons first rest =>
          cases first with
          | atom atom => simp [extract] at selectedExtract
          | list signatureItems =>
              cases signatureItems with
              | nil => simp [extract] at selectedExtract
              | cons signatureHead parameters =>
                  cases signatureHead with
                  | list nested => simp [extract] at selectedExtract
                  | atom head =>
                      cases rest with
                      | nil => simp [extract] at selectedExtract
                      | cons macroName rest2 =>
                          cases rest2 with
                          | nil => simp [extract] at selectedExtract
                          | cons replacement rest3 =>
                              cases rest3 with
                              | nil => simp [extract] at selectedExtract
                              | cons extra rest4 =>
                                  cases rest4 with
                                  | nil =>
                                      let exactRule : Tree :=
                                        .list [.list (.atom head :: parameters),
                                          macroName, replacement, extra]
                                      have headOccurs : AtomOccurs head exactRule := by
                                        exact .inList
                                          (items := [.list (.atom head :: parameters),
                                            macroName, replacement, extra])
                                          (child := .list (.atom head :: parameters)) (by simp)
                                          (.inList (items := .atom head :: parameters)
                                            (child := .atom head) (by simp) (.here head))
                                      have validRule : sourceAtomsValid exactRule = true :=
                                        valid owner exactRule ruleMem
                                      have sourceNoGenerated :=
                                        sourceAtomsValid_no_generated_name exactRule
                                          validRule head headOccurs
                                      have nameEq : head.name = name := by
                                        change some head.name = some name at selectedExtract
                                        exact Option.some.inj selectedExtract
                                      rw [← nameEq]
                                      exact sourceNoGenerated
                                  | cons more rest5 => simp [extract] at selectedExtract

theorem CheckedMacroProgram.macroNames_reserved
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules) :
    ∀ name, name ∈ CMacroCopy.macroNames rules →
      hasGeneratedBinderNamePrefix name = false :=
  valid_rules_macro_names_no_generated_prefix rules program.sourceRulesValid

def AtomOriginValid (rules : List (Nat × Tree)) (atom : Atom) : Prop :=
  ∀ owner, atom.origin = some owner → RuleOwnerValid rules owner

def TreeOriginsValid (rules : List (Nat × Tree)) (tree : Tree) : Prop :=
  ∀ atom, AtomOccurs atom tree → AtomOriginValid rules atom

def TreeListOriginsValid (rules : List (Nat × Tree)) (trees : List Tree) : Prop :=
  ∀ tree, tree ∈ trees → TreeOriginsValid rules tree

theorem TreeListOriginsValid.list {rules : List (Nat × Tree)} {trees : List Tree}
    (valid : TreeListOriginsValid rules trees) : TreeOriginsValid rules (.list trees) := by
  intro atom occurs
  cases occurs with
  | inList member nested => exact valid _ member atom nested

theorem TreeListOriginsValid.cons {rules : List (Nat × Tree)}
    {head : Tree} {tail : List Tree}
    (headValid : TreeOriginsValid rules head)
    (tailValid : TreeListOriginsValid rules tail) :
    TreeListOriginsValid rules (head :: tail) := by
  intro tree member
  simp only [List.mem_cons] at member
  rcases member with same | inTail
  · cases same
    exact headValid
  · exact tailValid tree inTail

def HolesOriginsValid (rules : List (Nat × Tree)) (holes : Holes) : Prop :=
  ∀ name argument, lookup name holes = some argument → TreeOriginsValid rules argument

/-- Every value captured by `holeEntries` is one of the original call's
    argument trees. This lets a root expansion inherit argument-origin
    validity from the selected redex instead of assuming hole provenance. -/
theorem holeEntries_values_origins_valid (rules : List (Nat × Tree)) :
    ∀ (parameters arguments : List Tree) (holes : Holes),
      holeEntries parameters arguments = some holes →
      TreeListOriginsValid rules arguments → HolesOriginsValid rules holes := by
  intro parameters
  induction parameters with
  | nil =>
      intro arguments holes accepted argumentsValid
      cases arguments with
      | nil =>
          simp only [holeEntries] at accepted
          cases Option.some.inj accepted
          intro name argument found
          simp [lookup] at found
      | cons head tail => simp [holeEntries] at accepted
  | cons parameter tail ih =>
      intro arguments holes accepted argumentsValid
      cases parameter with
      | list items => cases arguments <;> simp [holeEntries] at accepted
      | atom parameterAtom =>
          cases arguments with
          | nil => simp [holeEntries] at accepted
          | cons argument arguments =>
              have recursiveAccepted :
                  (holeEntries tail arguments).map
                    (fun entries => (parameterAtom.name, argument) :: entries) =
                    some holes := by
                simpa [holeEntries] using accepted
              cases recursiveResult : holeEntries tail arguments with
              | none => simp [recursiveResult] at recursiveAccepted
              | some tailHoles =>
                  have holesEq : (parameterAtom.name, argument) :: tailHoles = holes := by
                    simpa [recursiveResult] using recursiveAccepted
                  subst holes
                  have tailValid := ih arguments tailHoles recursiveResult
                    (by
                      intro tree member
                      exact argumentsValid tree (List.mem_cons_of_mem _ member))
                  intro name value found
                  by_cases same : name = parameterAtom.name
                  · have valueEq : value = argument := by
                      simpa [lookup, same] using found.symm
                    subst value
                    exact argumentsValid argument (by simp)
                  · have foundTail : lookup name tailHoles = some value := by
                      simpa [lookup, same] using found
                    exact tailValid name value foundTail

/-- A successful rule match captures only subtrees of its input call, so a
    well-originated selected redex gives a well-originated hole environment. -/
theorem matchRule_holes_origins_valid {rules : List (Nat × Tree)}
    {rule input : Tree} {holes : Holes} {template : Tree}
    (matched : matchRule rule input = some (holes, template))
    (inputValid : TreeOriginsValid rules input) : HolesOriginsValid rules holes := by
  cases rule with
  | atom atom => simp [matchRule] at matched
  | list ruleItems =>
      cases ruleItems with
      | nil => simp [matchRule] at matched
      | cons header rest =>
          cases header with
          | atom atom => simp [matchRule] at matched
          | list headerItems =>
              cases headerItems with
              | nil => simp [matchRule] at matched
              | cons pattern parameters =>
                  cases pattern with
                  | list patternItems => simp [matchRule] at matched
                  | atom patternAtom =>
                      cases rest with
                      | nil => simp [matchRule] at matched
                      | cons ignoredFirst rest =>
                          cases rest with
                          | nil => simp [matchRule] at matched
                          | cons ignoredSecond rest =>
                              cases rest with
                              | nil => simp [matchRule] at matched
                              | cons ruleTemplate rest =>
                                  cases rest with
                                  | cons extra _ => simp [matchRule] at matched
                                  | nil =>
                                      cases input with
                                      | atom atom => simp [matchRule] at matched
                                      | list inputItems =>
                                          cases inputItems with
                                          | nil => simp [matchRule] at matched
                                          | cons inputHead arguments =>
                                              cases inputHead with
                                              | list items => simp [matchRule] at matched
                                              | atom called =>
                                                  by_cases same : patternAtom.name = called.name
                                                  · have entriesEq :
                                                        (holeEntries parameters arguments).map
                                                          (fun entries => (entries, ruleTemplate)) =
                                                          some (holes, template) := by
                                                      simpa only [matchRule, same, if_pos same]
                                                        using matched
                                                    cases entries : holeEntries parameters arguments with
                                                    | none => simp [entries] at entriesEq
                                                    | some foundHoles =>
                                                        have pairEq :
                                                            (foundHoles, ruleTemplate) =
                                                              (holes, template) := by
                                                          simpa [entries] using entriesEq
                                                        have holesEq : foundHoles = holes := by
                                                          simpa using congrArg Prod.fst pairEq
                                                        have argumentsValid :
                                                            TreeListOriginsValid rules arguments := by
                                                          intro tree member
                                                          intro atom occurs
                                                          exact inputValid atom
                                                            (.inList
                                                              (List.mem_cons_of_mem _ member)
                                                              occurs)
                                                        rw [← holesEq]
                                                        exact holeEntries_values_origins_valid rules
                                                          parameters arguments foundHoles entries
                                                          argumentsValid
                                                  · simp [matchRule, same] at matched

def RenamesOriginsValid (rules : List (Nat × Tree)) (renames : Renames) : Prop :=
  ∀ name atom, lookup name renames = some atom → AtomOriginValid rules atom

theorem AtomOriginValid.none (rules : List (Nat × Tree)) (atom : Atom)
    (originNone : atom.origin = none) : AtomOriginValid rules atom := by
  intro owner found
  simp [originNone] at found

theorem AtomOriginValid.of_origin_some (rules : List (Nat × Tree)) (atom : Atom)
    (owner : Nat) (originSome : atom.origin = some owner)
    (ownerValid : RuleOwnerValid rules owner) : AtomOriginValid rules atom := by
  intro other found
  have equal : other = owner := Option.some.inj (found.symm.trans originSome)
  subst other
  exact ownerValid

theorem TreeOriginsValid.emptyOrigin (rules : List (Nat × Tree)) (tree : Tree)
    (allNone : ∀ atom, AtomOccurs atom tree → atom.origin = none) :
    TreeOriginsValid rules tree := by
  intro atom occurs owner found
  have none := allNone atom occurs
  simp [none] at found

theorem TreeOriginsValid.subtree {rules : List (Nat × Tree)}
    {child parent : Tree} (edge : TreeChild child parent)
    (parentValid : TreeOriginsValid rules parent) : TreeOriginsValid rules child := by
  intro atom occurs
  cases edge with
  | listMember children member => exact parentValid atom (.inList member occurs)

/-- Freshening changes a binder's spelling and token but keeps its prior
    origin. This is the binder-side provenance fact needed by lambda, let,
    and match copy proofs. -/
theorem binder_atom_origin_preserved (holes : Holes) (renames : Renames)
    (fresh : Nat) (source : Atom) (copied : Tree) (names : Renames) (final : Nat)
    (accepted : binder holes renames fresh (.atom source) =
      some (copied, names, final)) :
    ∃ generated, copied = .atom generated ∧ generated.origin = source.origin := by
  unfold binder at accepted
  by_cases invalid : (!Lexical.identifier source.name ||
      (lookup source.name holes).isSome)
  · simp [invalid] at accepted
  · simp only [invalid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at accepted
    rcases accepted with ⟨copiedEq, _namesEq, _finalEq⟩
    subst copied
    exact ⟨⟨"#%nlisp" ++ toString (fresh + 1), source.origin,
      3 * (fresh + 1) + 2⟩, rfl, rfl⟩

theorem binder.origins_valid {rules : List (Nat × Tree)} (holes : Holes)
    (renames : Renames) (fresh : Nat) (source : Atom) (copied : Tree)
    (names : Renames) (final : Nat)
    (sourceValid : AtomOriginValid rules source)
    (renamesValid : RenamesOriginsValid rules renames)
    (accepted : binder holes renames fresh (.atom source) =
      some (copied, names, final)) :
    TreeOriginsValid rules copied ∧ RenamesOriginsValid rules names := by
  obtain ⟨generated, copiedShape, originPreserved⟩ :=
    binder_atom_origin_preserved holes renames fresh source copied names final accepted
  obtain ⟨generated', copiedShape', namesShape, _⟩ :=
    binder_atom_success_records_lookup holes renames fresh source copied names final accepted
  have generatedEq : generated' = generated :=
    Tree.atom.inj (copiedShape'.symm.trans copiedShape)
  subst generated'
  subst copied
  have generatedValid : AtomOriginValid rules generated := by
    intro owner found
    exact sourceValid owner (originPreserved.symm.trans found)
  constructor
  · intro atom occurs
    cases occurs with
    | here => exact generatedValid
  · rw [namesShape]
    intro name atom found
    by_cases same : name = source.name
    · subst name
      simp only [lookup, if_pos rfl] at found
      have atomEq : generated = atom := Option.some.inj found
      subst atom
      exact generatedValid
    · have foundTail : lookup name renames = some atom := by
        simpa [lookup, same] using found
      exact renamesValid name atom foundTail

/- Lambda parameters are copied structurally: their binder atoms are
   freshened, while their type trees are retained.  Prove the invariant for
   the whole operation so lambda copying does not need an assumed callback. -/
theorem copyParameters_origins_valid (macros : List String) :
    ∀ (fuel : Nat) (rules : List (Nat × Tree)) (holes : Holes) (renames : Renames)
      (fresh : Nat) (source copied : List Tree) (names : Renames) (final : Nat),
      TreeListOriginsValid rules source → HolesOriginsValid rules holes →
      RenamesOriginsValid rules renames →
      (operations macros fuel).copyParameters holes renames fresh source =
        some (copied, names, final) →
      TreeListOriginsValid rules copied ∧ RenamesOriginsValid rules names := by
  intro fuel
  induction fuel with
  | zero =>
      intro rules holes renames fresh source copied names final _ _ _ accepted
      simp [operations] at accepted
  | succ fuel ih =>
      intro rules holes renames fresh source copied names final sourceValid holesValid
        renamesValid accepted
      cases source with
      | nil =>
          simp [operations] at accepted
          rcases accepted with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [TreeListOriginsValid], renamesValid⟩
      | cons parameter tail =>
          cases parameter with
          | atom atom => simp [operations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [operations] at accepted
              | cons name remaining =>
                  cases remaining with
                  | nil => simp [operations] at accepted
                  | cons type extra =>
                      cases extra with
                      | cons extraHead extraTail => simp [operations] at accepted
                      | nil =>
                          have parameterValid : TreeOriginsValid rules (.list [name, type]) :=
                            sourceValid (.list [name, type]) (by simp)
                          have nameValid : TreeOriginsValid rules name :=
                            parameterValid.subtree (.listMember name [name, type] (by simp))
                          have typeValid : TreeOriginsValid rules type :=
                            parameterValid.subtree (.listMember type [name, type] (by simp))
                          cases name with
                          | atom binderAtom =>
                              simp only [operations] at accepted
                              generalize binderResult : binder holes renames fresh (.atom binderAtom) = binderOption at accepted
                              cases binderOption with
                              | none => simp [binderResult] at accepted
                              | some binderTuple =>
                                  rcases binderTuple with ⟨copiedName, nextNames, nextFresh⟩
                                  generalize tailResult : (operations macros fuel).copyParameters
                                      holes nextNames nextFresh tail = tailOption at accepted
                                  cases tailOption with
                                  | none => simp [binderResult, tailResult] at accepted
                                  | some tailTuple =>
                                      rcases tailTuple with ⟨copiedTail, finalNames, finalFresh⟩
                                      simp [binderResult, tailResult] at accepted
                                      rcases accepted with ⟨copiedEq, namesEq, finalEq⟩
                                      subst copied
                                      subst names
                                      subst final
                                      have binderAtomValid : AtomOriginValid rules binderAtom := by
                                        intro owner found
                                        exact (nameValid binderAtom (.here binderAtom)) owner found
                                      have binderFacts := binder.origins_valid holes renames fresh
                                        binderAtom copiedName nextNames nextFresh
                                        binderAtomValid renamesValid (by simpa [binderResult])
                                      have tailFacts := ih rules holes nextNames nextFresh tail
                                        copiedTail finalNames finalFresh
                                        (by
                                          intro tree member
                                          exact sourceValid tree (List.mem_cons_of_mem _ member))
                                        holesValid binderFacts.2 (by simpa [tailResult])
                                      constructor
                                      · apply TreeListOriginsValid.cons
                                        · exact TreeListOriginsValid.list
                                            (TreeListOriginsValid.cons binderFacts.1
                                              (TreeListOriginsValid.cons typeValid
                                                (by intro tree member; simp at member)))
                                        · exact tailFacts.1
                                      · exact tailFacts.2
                          | list _ => simp [operations, binder] at accepted

inductive CopyParametersShape : List Tree → List Tree → Prop where
  | nil : CopyParametersShape [] []
  | cons {sourceName copiedName : Atom} {annotation : Tree}
      {sourceTail copiedTail : List Tree} :
      CopyParametersShape sourceTail copiedTail →
      CopyParametersShape
        (.list [.atom sourceName, annotation] :: sourceTail)
        (.list [.atom copiedName, annotation] :: copiedTail)

/-- A successful binder-parameter copy preserves entry order and annotations.
    Each source name becomes one atom, and every annotation is retained
    exactly. -/
theorem copyParameters_success_shape (macros : List String) :
    ∀ (fuel : Nat) (holes : Holes) (renames : Renames) (fresh : Nat)
      (source copied : List Tree) (names : Renames) (final : Nat),
      (operations macros fuel).copyParameters holes renames fresh source =
        some (copied, names, final) → CopyParametersShape source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes renames fresh source copied names final accepted
      simp [operations] at accepted
  | succ fuel ih =>
      intro holes renames fresh source copied names final accepted
      cases source with
      | nil =>
          simp [operations] at accepted
          rcases accepted with ⟨rfl, rfl, rfl⟩
          exact .nil
      | cons parameter tail =>
          cases parameter with
          | atom atom => simp [operations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [operations] at accepted
              | cons name remaining =>
                  cases remaining with
                  | nil => simp [operations] at accepted
                  | cons annotation extra =>
                      cases extra with
                      | cons extraHead extraTail => simp [operations] at accepted
                      | nil =>
                          cases name with
                          | list nested => simp [operations, binder] at accepted
                          | atom sourceName =>
                              simp only [operations] at accepted
                              generalize binderResult : binder holes renames fresh
                                (.atom sourceName) = binderOption at accepted
                              cases binderOption with
                              | none => simp [binderResult] at accepted
                              | some binderTuple =>
                                  rcases binderTuple with ⟨copiedName, nextNames, nextFresh⟩
                                  generalize tailResult :
                                    (operations macros fuel).copyParameters holes nextNames
                                      nextFresh tail = tailOption at accepted
                                  cases tailOption with
                                  | none => simp [binderResult, tailResult] at accepted
                                  | some tailTuple =>
                                      rcases tailTuple with ⟨copiedTail, finalNames, finalFresh⟩
                                      simp [binderResult, tailResult] at accepted
                                      rcases accepted with ⟨copiedEq, namesEq, finalEq⟩
                                      subst copied
                                      subst names
                                      subst final
                                      obtain ⟨copiedAtom, copiedNameEq, _, _⟩ :=
                                        binder_success_counter holes renames fresh
                                          (.atom sourceName) copiedName nextNames nextFresh
                                          (by simpa [binderResult])
                                      have tailShape := ih holes nextNames nextFresh tail
                                        copiedTail finalNames finalFresh (by simpa using tailResult)
                                      rw [copiedNameEq]
                                      exact .cons tailShape

theorem copyPattern_origins_valid (macros : List String) :
    ∀ (fuel : Nat) (rules : List (Nat × Tree)) (holes : Holes)
      (renames : Renames) (fresh : Nat) (source copied : List Tree)
      (finalNames : Renames) (final : Nat),
      TreeListOriginsValid rules source → HolesOriginsValid rules holes →
      RenamesOriginsValid rules renames →
      copyPatternWithMacros macros fuel holes renames fresh source =
        some (copied, finalNames, final) →
      TreeListOriginsValid rules copied ∧ RenamesOriginsValid rules finalNames := by
  intro fuel
  induction fuel with
  | zero =>
      intro rules holes renames fresh source copied finalNames final
        _ _ _ accepted
      simp [copyPatternWithMacros, operations] at accepted
  | succ fuel ih =>
      intro rules holes renames fresh source copied finalNames final
        sourceValid holesValid renamesValid accepted
      cases source with
      | nil =>
          simp only [copyPatternWithMacros, operations] at accepted
          rcases Option.some.inj accepted with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [TreeListOriginsValid], renamesValid⟩
      | cons item tail =>
          cases item with
          | list items =>
              simp [copyPatternWithMacros, operations, binder] at accepted
          | atom sourceAtom =>
              simp only [copyPatternWithMacros, operations] at accepted
              generalize binderResult : binder holes renames fresh (.atom sourceAtom) =
                binderOption at accepted
              cases binderOption with
              | none => simp [binderResult] at accepted
              | some binderTuple =>
                  rcases binderTuple with ⟨copiedName, names, next⟩
                  generalize tailResult : (operations macros fuel).copyPattern
                      holes names next tail = tailOption at accepted
                  cases tailOption with
                  | none => simp [binderResult, tailResult] at accepted
                  | some tailTuple =>
                      rcases tailTuple with ⟨copiedTail, finalNames', finalFresh⟩
                      simp [binderResult, tailResult] at accepted
                      rcases accepted with ⟨rfl, rfl, rfl⟩
                      have headValid : TreeOriginsValid rules (.atom sourceAtom) :=
                        sourceValid _ (by simp)
                      have sourceAtomValid : AtomOriginValid rules sourceAtom :=
                        headValid sourceAtom (.here sourceAtom)
                      have binderFacts := binder.origins_valid holes renames fresh sourceAtom
                        copiedName names next sourceAtomValid renamesValid
                        (by simpa [binderResult])
                      have tailFacts := ih rules holes names next tail copiedTail
                        finalNames' finalFresh
                        (by
                          intro tree member
                          exact sourceValid tree (List.mem_cons_of_mem _ member))
                        holesValid binderFacts.2 (by simpa [tailResult])
                      exact ⟨TreeListOriginsValid.cons binderFacts.1 tailFacts.1,
                        tailFacts.2⟩

theorem copyCases_origins_valid (macros : List String) :
    ∀ (fuel : Nat) (rules : List (Nat × Tree)) (origin : Nat) (holes : Holes)
      (renames : Renames) (fresh : Nat) (source copied : List Tree) (final : Nat),
      TreeListOriginsValid rules source → HolesOriginsValid rules holes →
      RenamesOriginsValid rules renames → RuleOwnerValid rules origin →
      (∀ bodyRenames, RenamesOriginsValid rules bodyRenames →
        ∀ input childFuel childFresh copiedBody childFinal,
        TreeOriginsValid rules input →
        copyWithMacros macros childFuel origin holes bodyRenames childFresh input =
          some (copiedBody, childFinal) → TreeOriginsValid rules copiedBody) →
      copyCasesWithMacros macros fuel origin holes renames fresh source =
        some (copied, final) → TreeListOriginsValid rules copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro rules origin holes renames fresh source copied final _ _ _ _ _ accepted
      simp [copyCasesWithMacros, operations] at accepted
  | succ fuel ih =>
      intro rules origin holes renames fresh source copied final sourceValid holesValid
        renamesValid originValid copyValid accepted
      cases source with
      | nil =>
          simp only [copyCasesWithMacros, operations] at accepted
          rcases Option.some.inj accepted with ⟨rfl, rfl⟩
          simp [TreeListOriginsValid]
      | cons caseTree tail =>
          cases caseTree with
          | atom atom =>
              simp [copyCasesWithMacros, operations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [copyCasesWithMacros, operations] at accepted
              | cons patternTree rest =>
                  cases patternTree with
                  | atom atom => simp [copyCasesWithMacros, operations] at accepted
                  | list pattern =>
                      cases rest with
                      | nil => simp [copyCasesWithMacros, operations] at accepted
                      | cons body extra =>
                          cases extra with
                          | cons extraHead extraTail =>
                              simp [copyCasesWithMacros, operations] at accepted
                          | nil =>
                              have caseValid : TreeOriginsValid rules
                                  (.list [.list pattern, body]) :=
                                sourceValid _ (by simp)
                              have patternTreeValid : TreeOriginsValid rules (.list pattern) :=
                                caseValid.subtree (.listMember (.list pattern) _ (by simp))
                              have patternValid : TreeOriginsValid rules (.list pattern) :=
                                patternTreeValid
                              have bodyValid : TreeOriginsValid rules body :=
                                caseValid.subtree (.listMember body _ (by simp))
                              cases pattern with
                              | nil =>
                                  simp only [copyCasesWithMacros, operations] at accepted
                                  generalize bodyResult : (operations macros fuel).copy
                                      origin holes renames fresh body = bodyOption at accepted
                                  cases bodyOption with
                                  | none => simp [bodyResult] at accepted
                                  | some bodyPair =>
                                      rcases bodyPair with ⟨copiedBody, next⟩
                                      generalize tailResult : (operations macros fuel).copyCases
                                          origin holes renames next tail = tailOption at accepted
                                      cases tailOption with
                                      | none => simp [bodyResult, tailResult] at accepted
                                      | some tailPair =>
                                          rcases tailPair with ⟨copiedTail, finalFresh⟩
                                          simp [bodyResult, tailResult] at accepted
                                          rcases accepted with ⟨rfl, rfl⟩
                                          have copiedBodyValid := copyValid renames renamesValid
                                            body fuel fresh copiedBody next bodyValid
                                            (by simpa [copyWithMacros] using bodyResult)
                                          have tailValid := ih rules origin holes renames next tail
                                            copiedTail finalFresh
                                            (by
                                              intro item member
                                              exact sourceValid item
                                                (List.mem_cons_of_mem _ member))
                                            holesValid renamesValid originValid copyValid
                                            (by simpa [tailResult])
                                          have emptyPatternValid :
                                              TreeOriginsValid rules (.list []) := by
                                            intro atom occurs
                                            cases occurs with
                                            | inList member _ => simp at member
                                          have copiedCaseValid : TreeOriginsValid rules
                                              (.list [.list [], copiedBody]) :=
                                            (TreeListOriginsValid.cons emptyPatternValid
                                              (TreeListOriginsValid.cons copiedBodyValid
                                                (by intro item member; simp at member))).list
                                          exact TreeListOriginsValid.cons copiedCaseValid tailValid
                              | cons constructor parameters =>
                                  simp only [copyCasesWithMacros, operations] at accepted
                                  generalize patternNamesResult : patternNames parameters =
                                    patternNamesOption at accepted
                                  cases patternNamesOption with
                                  | none => simp [patternNamesResult] at accepted
                                  | some originalNames =>
                                      generalize distinctResult : Lexical.distinctNames
                                          originalNames = distinct at accepted
                                      cases distinct with
                                      | false => simp [patternNamesResult, distinctResult] at accepted
                                      | true =>
                                          generalize patternResult :
                                            (operations macros fuel).copyPattern holes renames
                                              fresh parameters = patternOption at accepted
                                          cases patternOption with
                                          | none => simp [patternNamesResult, distinctResult,
                                              patternResult] at accepted
                                          | some patternPair =>
                                              rcases patternPair with
                                                ⟨copiedParameters, localNames, next⟩
                                              generalize bodyResult :
                                                (operations macros fuel).copy origin holes
                                                  localNames next body = bodyOption at accepted
                                              cases bodyOption with
                                              | none => simp [patternNamesResult, distinctResult,
                                                  patternResult, bodyResult] at accepted
                                              | some bodyPair =>
                                                  rcases bodyPair with ⟨copiedBody, afterBody⟩
                                                  generalize tailResult :
                                                    (operations macros fuel).copyCases origin holes
                                                      renames afterBody tail = tailOption at accepted
                                                  cases tailOption with
                                                  | none => simp [patternNamesResult, distinctResult,
                                                      patternResult, bodyResult, tailResult]
                                                      at accepted
                                                  | some tailPair =>
                                                      rcases tailPair with ⟨copiedTail, finalFresh⟩
                                                      simp [patternNamesResult, distinctResult,
                                                        patternResult, bodyResult, tailResult]
                                                        at accepted
                                                      rcases accepted with ⟨rfl, rfl⟩
                                                      have constructorValid :
                                                          TreeOriginsValid rules constructor :=
                                                        patternTreeValid.subtree
                                                          (.listMember constructor
                                                            (constructor :: parameters) (by simp))
                                                      have parametersValid :
                                                          TreeListOriginsValid rules parameters := by
                                                        intro item member
                                                        exact patternTreeValid.subtree
                                                          (.listMember item _
                                                            (List.mem_cons_of_mem _ member))
                                                      have patternFacts := copyPattern_origins_valid
                                                        macros fuel rules holes renames fresh
                                                        parameters copiedParameters localNames next
                                                        parametersValid holesValid renamesValid
                                                        (by simpa [copyPatternWithMacros] using
                                                          patternResult)
                                                      have bodyCopiedValid := copyValid
                                                        localNames patternFacts.2 body fuel next
                                                        copiedBody afterBody bodyValid
                                                        (by simpa [copyWithMacros] using bodyResult)
                                                      have tailValid := ih rules origin holes renames
                                                        afterBody tail copiedTail finalFresh
                                                        (by
                                                          intro item member
                                                          exact sourceValid item
                                                            (List.mem_cons_of_mem _ member))
                                                        holesValid renamesValid originValid
                                                        copyValid (by simpa [tailResult])
                                                      have copiedPatternValid :
                                                          TreeOriginsValid rules
                                                            (.list (constructor :: copiedParameters)) :=
                                                        (TreeListOriginsValid.cons constructorValid
                                                          patternFacts.1).list
                                                      have copiedCaseValid : TreeOriginsValid rules
                                                          (.list [.list (constructor :: copiedParameters),
                                                            copiedBody]) :=
                                                        (TreeListOriginsValid.cons copiedPatternValid
                                                          (TreeListOriginsValid.cons bodyCopiedValid
                                                            (by intro item member; simp at member))).list
                                                      exact TreeListOriginsValid.cons copiedCaseValid
                                                        tailValid

theorem copyBindingEntry_origins_valid {rules : List (Nat × Tree)}
    (macros : List String) (fuel : Nat) (origin : Nat) (holes : Holes)
    (outside names : Renames) (fresh : Nat)
    (binderAtom : Atom) (type value copiedName copiedValue : Tree)
    (names' : Renames) (next afterValue : Nat)
    (binderValid : AtomOriginValid rules binderAtom)
    (typeValid : TreeOriginsValid rules type)
    (valueValid : TreeOriginsValid rules value)
    (namesValid : RenamesOriginsValid rules names)
    (binderAccepted : binder holes names fresh (.atom binderAtom) =
      some (copiedName, names', next))
    (copyAccepted : copyWithMacros macros fuel origin holes outside next value =
      some (copiedValue, afterValue))
    (valueCopiedValid : TreeOriginsValid rules value →
      copyWithMacros macros fuel origin holes outside next value =
        some (copiedValue, afterValue) →
      TreeOriginsValid rules copiedValue) :
    TreeOriginsValid rules (.list [.list [copiedName, type], copiedValue]) ∧
      RenamesOriginsValid rules names' := by
  have binderFacts := binder.origins_valid holes names fresh binderAtom copiedName
    names' next binderValid namesValid binderAccepted
  have copiedValueValid := valueCopiedValid valueValid copyAccepted
  have copiedBindingNames : TreeOriginsValid rules (.list [copiedName, type]) :=
    (TreeListOriginsValid.cons binderFacts.1
      (TreeListOriginsValid.cons typeValid (by intro tree member; simp at member))).list
  exact ⟨(TreeListOriginsValid.cons copiedBindingNames
      (TreeListOriginsValid.cons copiedValueValid (by intro tree member; simp at member))).list,
    binderFacts.2⟩

inductive BindingListShape : List Tree → Prop where
  | nil : BindingListShape []
  | cons (name : Atom) (type value : Tree) (tail : List Tree) :
      BindingListShape tail →
      BindingListShape (.list [.list [.atom name, type], value] :: tail)

theorem copyBindings_origins_valid (macros : List String) :
    ∀ (fuel : Nat) (rules : List (Nat × Tree)) (origin : Nat) (holes : Holes)
      (outside names : Renames) (fresh : Nat) (source copied : List Tree)
      (finalNames : Renames) (final : Nat),
      BindingListShape source → TreeListOriginsValid rules source →
      HolesOriginsValid rules holes → RenamesOriginsValid rules outside →
      RenamesOriginsValid rules names → RuleOwnerValid rules origin →
      (∀ input childCopyFuel childFresh copiedValue childFinal,
        TreeOriginsValid rules input →
        copyWithMacros macros childCopyFuel origin holes outside childFresh input =
          some (copiedValue, childFinal) → TreeOriginsValid rules copiedValue) →
      (operations macros fuel).copyBindings origin holes outside names fresh source =
        some (copied, finalNames, final) →
      TreeListOriginsValid rules copied ∧ RenamesOriginsValid rules finalNames := by
  intro fuel
  induction fuel with
  | zero =>
      intro rules origin holes outside names fresh source copied finalNames final
        _ _ _ _ _ _ _ accepted
      change none = some (copied, finalNames, final) at accepted
      cases accepted
  | succ fuel ih =>
      intro rules origin holes outside names fresh source copied finalNames final
        shape sourceValid holesValid outsideValid namesValid originValid valueValid accepted
      cases shape with
      | nil =>
          simp only [operations] at accepted
          rcases Option.some.inj accepted with ⟨rfl, rfl, rfl⟩
          exact ⟨by simp [TreeListOriginsValid], namesValid⟩
      | @cons binderAtom type value tail tailShape =>
          have entryValid : TreeOriginsValid rules
              (.list [.list [.atom binderAtom, type], value]) :=
            sourceValid _ (by simp)
          have binderAtomValid : AtomOriginValid rules binderAtom := by
            intro owner found
            have binderTreeValid := entryValid.subtree
              (.listMember (.list [.atom binderAtom, type]) _ (by simp))
            have binderValid := binderTreeValid.subtree
              (.listMember (.atom binderAtom) _ (by simp))
            exact (binderValid binderAtom (.here binderAtom)) owner found
          have typeValid : TreeOriginsValid rules type := by
            have binderTreeValid := entryValid.subtree
              (.listMember (.list [.atom binderAtom, type]) _ (by simp))
            exact binderTreeValid.subtree (.listMember type _ (by simp))
          have valueTreeValid : TreeOriginsValid rules value :=
            entryValid.subtree (.listMember value _ (by simp))
          simp only [operations] at accepted
          generalize binderResult : binder holes names fresh (.atom binderAtom) = binderOption at accepted
          cases binderOption with
          | none => simp [binderResult] at accepted
          | some binderTuple =>
              rcases binderTuple with ⟨copiedName, names', next⟩
              generalize valueResult : (operations macros fuel).copy origin holes outside next
                  value = valueOption at accepted
              cases valueOption with
              | none => simp [binderResult, valueResult] at accepted
              | some valueTuple =>
                  rcases valueTuple with ⟨copiedValue, afterValue⟩
                  generalize tailResult : (operations macros fuel).copyBindings origin holes
                    outside names' afterValue tail = tailOption at accepted
                  cases tailOption with
                  | none => simp [binderResult, valueResult, tailResult] at accepted
                  | some tailTuple =>
                      rcases tailTuple with ⟨copiedTail, endNames, endFresh⟩
                      simp [binderResult, valueResult, tailResult] at accepted
                      rcases accepted with ⟨copiedEq, namesEq, finalEq⟩
                      subst copied
                      subst finalNames
                      subst final
                      have binderAccepted : binder holes names fresh (.atom binderAtom) =
                          some (copiedName, names', next) := by simpa [binderResult]
                      have copyAccepted : copyWithMacros macros fuel origin holes outside
                          next value = some (copiedValue, afterValue) := by
                        simpa [copyWithMacros] using valueResult
                      have headFacts := copyBindingEntry_origins_valid macros fuel
                        origin holes outside names fresh binderAtom type value copiedName
                        copiedValue names' next afterValue binderAtomValid typeValid valueTreeValid
                        namesValid binderAccepted copyAccepted
                        (by
                          intro inputValid acceptedValue
                          exact valueValid value fuel next copiedValue afterValue
                            inputValid acceptedValue)
                      have tailFacts := ih rules origin holes outside names' afterValue tail
                        copiedTail endNames endFresh tailShape
                        (by
                          intro tree member
                          exact sourceValid tree (List.mem_cons_of_mem _ member))
                        holesValid outsideValid headFacts.2 originValid
                        valueValid
                        tailResult
                      constructor
                      · exact TreeListOriginsValid.cons headFacts.1 tailFacts.1
                      · exact tailFacts.2

/- The atom's numeric `origin` field is useful metadata, but it is not by
   itself a provenance proof: hole substitution returns an arbitrary prior
   tree unchanged. This relation records which copy branch produced an atom
   source occurrence, keeping inherited trees distinct from template atoms. -/
inductive AtomCopyProvenance (copyOrigin : Nat) (holes : Holes) (renames : Renames)
    (source : Atom) : Tree → Prop where
  | renamed (replacement : Atom) :
      lookup source.name renames = some replacement →
      AtomCopyProvenance copyOrigin holes renames source
        (.atom ⟨replacement.name, source.origin, replacement.token⟩)
  | inherited (argument : Tree) :
      lookup source.name renames = none → lookup source.name holes = some argument →
      AtomCopyProvenance copyOrigin holes renames source argument
  | templateAtom :
      lookup source.name renames = none → lookup source.name holes = none →
      AtomCopyProvenance copyOrigin holes renames source
        (.atom { source with origin := some copyOrigin })

/-- The origin relevant to a macro-call head. `initial` identifies source
    syntax; `generatedBy owner` identifies a literal atom copied from that
    rule's template. A hole-substituted atom keeps the origin of the argument
    tree, which can be an earlier owner or initial syntax. -/
inductive CallOrigin where
  | initial
  | generatedBy (owner : Nat)
  deriving DecidableEq, Repr

def callOriginOf (head : Atom) : CallOrigin :=
  match head.origin with
  | none => .initial
  | some owner => .generatedBy owner

/-- Proof-level lineage for one call occurrence. `CallOrigin` is the compact
    marker stored on atoms; `CallLineage` also records copy steps that cannot
    be written into that marker. In particular, a call substituted through a
    hole keeps its visible origin while acquiring the rule that copied the
    hole as its immediate parent. Repeated hole uses may share this lineage;
    their distinct syntax positions remain represented by their tree paths. -/
inductive CallLineage where
  | initial
  | literal (owner : Nat) (previous : CallOrigin)
  | throughHole (owner : Nat) (source : CallLineage)
  | expandedBy (owner : Nat) (source : CallLineage)
  deriving DecidableEq, Repr

/-- The atom marker exposes the original/template source, while the full
    lineage retains intervening hole-copy owners. -/
def CallLineage.visibleOrigin : CallLineage → CallOrigin
  | .initial => .initial
  | .literal owner _ => .generatedBy owner
  | .throughHole _ source => source.visibleOrigin
  | .expandedBy _ source => source.visibleOrigin

def CallLineage.immediateOwner : CallLineage → Option Nat
  | .initial => none
  | .literal owner _ => some owner
  | .throughHole owner _ => some owner
  | .expandedBy owner _ => some owner

theorem AtomCopyProvenance.inherited_call_lineage
    {copyOrigin : Nat} {holes : Holes} {renames : Renames} {source : Atom}
    {copied : Tree} (provenance : AtomCopyProvenance copyOrigin holes renames source copied)
    {head : Atom} {arguments : List Tree}
    (callShape : copied = .list (.atom head :: arguments))
    (sourceLineage : CallLineage)
    (visible : sourceLineage.visibleOrigin = callOriginOf head) :
    ∃ lineage : CallLineage,
      lineage = CallLineage.throughHole copyOrigin sourceLineage ∧
      copied = .list (.atom head :: arguments) ∧
      CallLineage.visibleOrigin lineage = callOriginOf head := by
  cases provenance with
  | renamed replacement renamed => simp at callShape
  | @inherited _ renameMiss holeHit =>
      subst copied
      exact ⟨CallLineage.throughHole copyOrigin sourceLineage, rfl, rfl, visible⟩
  | templateAtom renameMiss holeMiss => simp at callShape

/-- Every atom-copy branch has an explicit call-origin effect: renaming keeps
    the source head's origin, hole substitution returns the argument unchanged,
    and a literal template atom is attributed to the current copying rule. -/
theorem AtomCopyProvenance.call_origin_effect {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source : Atom} {copied : Tree}
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied) :
    (∃ outputHead, copied = .atom outputHead ∧
      callOriginOf outputHead = callOriginOf source) ∨
    (∃ argument, copied = argument ∧
      lookup source.name holes = some argument) ∨
    (∃ outputHead, copied = .atom outputHead ∧
      callOriginOf outputHead = .generatedBy copyOrigin) := by
  cases provenance with
  | renamed replacement found =>
      exact Or.inl ⟨⟨replacement.name, source.origin, replacement.token⟩, rfl, rfl⟩
  | inherited _ _ _ =>
      exact Or.inr (Or.inl ⟨copied, rfl, by assumption⟩)
  | templateAtom _ _ =>
      exact Or.inr (Or.inr ⟨{ source with origin := some copyOrigin }, rfl, by
        simp [callOriginOf]⟩)

theorem AtomCopyProvenance.origin_valid {copyOrigin : Nat} {rules : List (Nat × Tree)}
    {holes : Holes} {renames : Renames} {source : Atom} {copied : Tree}
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied)
    (sourceValid : AtomOriginValid rules source)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin) :
    TreeOriginsValid rules copied := by
  cases provenance with
  | renamed replacement found =>
      intro atom occurs
      cases occurs with
      | here =>
          intro owner originFound
          exact sourceValid owner (by simpa using originFound)
  | inherited _ renameMiss holeHit =>
      exact holesValid source.name _ holeHit
  | templateAtom renameMiss holeMiss =>
      intro atom occurs
      cases occurs with
      | here =>
          intro owner originFound
          have ownerEq : owner = copyOrigin := (Option.some.inj originFound).symm
          subst owner
          exact copyOriginValid

theorem AtomCopyProvenance.inherited_of_list {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source : Atom} {copied : Tree}
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied)
    (isList : ∃ items, copied = .list items) :
    ∃ argument, copied = argument ∧ lookup source.name renames = none ∧
      lookup source.name holes = some argument := by
  cases provenance with
  | renamed replacement renameFound => rcases isList with ⟨items, impossible⟩; cases impossible
  | inherited _ renameMiss holeHit => exact ⟨copied, rfl, renameMiss, holeHit⟩
  | templateAtom renameMiss holeMiss => rcases isList with ⟨items, impossible⟩; cases impossible

theorem AtomCopyProvenance.output_eq_of_holeHit {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source : Atom} {copied argument : Tree}
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied)
    (renameMiss : lookup source.name renames = none)
    (holeHit : lookup source.name holes = some argument) :
    copied = argument := by
  cases provenance with
  | renamed replacement found => rw [renameMiss] at found; contradiction
  | inherited captured _ found => exact Option.some.inj (found.symm.trans holeHit)
  | templateAtom _ holeMiss =>
      have key := lookup_some_implies_mem_keys source.name holes argument holeHit
      have absent : source.name ∉ holes.map Prod.fst := by
        intro member
        have present := lookup_isSome_of_mem_keys source.name holes member
        rw [holeMiss] at present
        simp at present
      exact False.elim (absent key)

/-- A copied atom used as a call head maps its target back to the source
    atom: literal template atoms keep their signature, while hole atoms use
    the conservative same-arity candidate set. -/
theorem AtomCopyProvenance.root_call_lifts {rules : List (Nat × Tree)}
    {copyOrigin : Nat} {holes : Holes} {source : Atom} {copied : Tree}
    {outputHead : Atom} {arguments : List Tree} {target : Nat}
    (provenance : AtomCopyProvenance copyOrigin holes [] source copied)
    (copiedShape : copied = .atom outputHead)
    (arityMember : target ∈ targetsOfArity arguments.length 0 rules)
    (signatureMember : target ∈
      targetsOfSignature outputHead.name arguments.length 0 rules) :
    StaticCall rules (holes.map Prod.fst)
      (.list (.atom source :: arguments)) target := by
  cases provenance with
  | renamed replacement found => simp [lookup] at found
  | inherited argument _ holeHit =>
      have sourceKey : source.name ∈ holes.map Prod.fst :=
        lookup_some_implies_mem_keys source.name holes _ holeHit
      exact .substitutedHead sourceKey arityMember
  | templateAtom _ holeMiss =>
      have headEq : outputHead = {source with origin := some copyOrigin} := by
        injection copiedShape with headEq
        exact headEq.symm
      have sourceNotHole : source.name ∉ holes.map Prod.fst := by
        intro member
        have present := lookup_isSome_of_mem_keys source.name holes member
        rw [holeMiss] at present
        simp at present
      have sourceSignature : target ∈
          targetsOfSignature source.name arguments.length 0 rules := by
        simpa [headEq] using signatureMember
      exact .direct sourceNotHole sourceSignature

/-- The same root-call recovery works under lexical renaming provided a
    freshly renamed identifier cannot name a macro candidate. This condition
    is needed for lambda and let bodies, where `copy` carries a binder rename
    environment into recursively copied expressions. -/
theorem AtomCopyProvenance.root_call_lifts_avoiding_renamed
    {rules : List (Nat × Tree)} {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source : Atom} {copied : Tree}
    {outputHead : Atom} {arguments : List Tree} {target : Nat}
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied)
    (copiedShape : copied = .atom outputHead)
    (arityMember : target ∈ targetsOfArity arguments.length 0 rules)
    (signatureMember : target ∈
      targetsOfSignature outputHead.name arguments.length 0 rules)
    (noRenamedCandidates : ∀ replacement,
      lookup source.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = []) :
    StaticCall rules (holes.map Prod.fst)
      (.list (.atom source :: arguments)) target := by
  cases provenance with
  | renamed replacement found =>
      have headEq : outputHead.name = replacement.name := by
        have atomEq :
            { name := replacement.name, origin := source.origin,
              token := replacement.token } = outputHead := by
          injection copiedShape
        exact (congrArg Atom.name atomEq).symm
      have noCandidates := noRenamedCandidates replacement found arguments.length
      have impossible : False := by
        have noTarget : target ∈ [] := by
          simpa [headEq, noCandidates] using signatureMember
        simp at noTarget
      exact False.elim impossible
  | @inherited _ renameMiss holeHit =>
      have sourceKey : source.name ∈ holes.map Prod.fst :=
        lookup_some_implies_mem_keys source.name holes _ holeHit
      exact .substitutedHead sourceKey arityMember
  | templateAtom renameMiss holeMiss =>
      have headEq : outputHead = {source with origin := some copyOrigin} := by
        injection copiedShape with headEq
        exact headEq.symm
      have sourceNotHole : source.name ∉ holes.map Prod.fst := by
        intro member
        have present := lookup_isSome_of_mem_keys source.name holes member
        rw [holeMiss] at present
        simp at present
      have sourceSignature : target ∈
          targetsOfSignature source.name arguments.length 0 rules := by
        simpa [headEq] using signatureMember
      exact .direct sourceNotHole sourceSignature

theorem copyWithMacros_atom_has_provenance (macros : List String) (fuel copyOrigin fresh : Nat)
    (holes : Holes) (renames : Renames) (source : Atom) (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.atom source) = some (copied, final)) :
    AtomCopyProvenance copyOrigin holes renames source copied := by
  cases renameLookup : lookup source.name renames with
  | some replacement =>
      have result : .atom ⟨replacement.name, source.origin, replacement.token⟩ = copied ∧
          fresh = final := by
        simpa [copyWithMacros, operations, renameLookup] using accepted
      exact result.1 ▸ AtomCopyProvenance.renamed replacement renameLookup
  | none =>
      cases holeLookup : lookup source.name holes with
      | some argument =>
          have result : argument = copied ∧ fresh = final := by
            simpa [copyWithMacros, operations, renameLookup, holeLookup] using accepted
          exact result.1 ▸ AtomCopyProvenance.inherited argument renameLookup holeLookup
      | none =>
          have result : .atom { source with origin := some copyOrigin } = copied ∧
              fresh = final := by
            simpa [copyWithMacros, operations, renameLookup, holeLookup] using accepted
          exact result.1 ▸ AtomCopyProvenance.templateAtom renameLookup holeLookup

theorem copyWithMacros_atom_origins_valid (macros : List String)
    (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (source : Atom) (copied : Tree) (final : Nat)
    (sourceValid : AtomOriginValid rules source)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.atom source) = some (copied, final)) :
    TreeOriginsValid rules copied := by
  exact (copyWithMacros_atom_has_provenance macros fuel copyOrigin fresh holes renames
    source copied final accepted).origin_valid sourceValid holesValid copyOriginValid

theorem copyWithMacros_hole_atom_is_inherited (macros : List String)
    (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames) (source : Atom)
    (argument : Tree)
    (renameMiss : lookup source.name renames = none)
    (holeHit : lookup source.name holes = some argument) :
    AtomCopyProvenance copyOrigin holes renames source argument := by
  apply copyWithMacros_atom_has_provenance macros 0 copyOrigin fresh holes renames source
    argument fresh
  simp [copyWithMacros, operations, renameMiss, holeHit]

theorem copyWithMacros_atom_of_provenance (macros : List String) (fuel copyOrigin fresh : Nat)
    (holes : Holes) (renames : Renames) (source : Atom) (copied : Tree)
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied) :
    copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh (.atom source) =
      some (copied, fresh) := by
  cases provenance with
  | renamed replacement found => simp [copyWithMacros, operations, found]
  | @inherited argument renameMiss holeHit =>
      simp [copyWithMacros, operations, renameMiss, holeHit]
  | templateAtom renameMiss holeMiss =>
      simp [copyWithMacros, operations, renameMiss, holeMiss]

/- A macro call written directly in a template receives the template rule's
   index on its head. Hole substitution is excluded here: that branch returns
   the argument tree unchanged and therefore preserves its earlier origin. -/
theorem copyWithMacros_template_macro_call_head_origin
    (macros : List String) (fuel copyOrigin fresh : Nat)
    (holes : Holes) (renames : Renames) (head : Atom) (arguments : List Tree)
    (output : Tree) (final : Nat)
    (isMacro : macros.contains head.name = true)
    (notHole : lookup head.name holes = none)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list (.atom head :: arguments)) = some (output, final)) :
    ∃ copiedArguments,
      output = .list (.atom { head with origin := some copyOrigin } :: copiedArguments) := by
  cases copied : (operations macros fuel).copyMany copyOrigin holes renames fresh arguments with
  | none => simp [copyWithMacros, operations, isMacro, notHole, copied] at accepted
  | some result =>
      rcases result with ⟨copiedArguments, copiedFresh⟩
      have accepted' :
          some (.list (.atom { head with origin := some copyOrigin } :: copiedArguments),
            copiedFresh) = some (output, final) := by
        simpa [copyWithMacros, operations, isMacro, notHole, copied] using accepted
      have outputEq := congrArg Prod.fst (Option.some.inj accepted')
      exact ⟨copiedArguments, outputEq.symm⟩

theorem copyWithMacros_template_macro_call_parts
    (macros : List String) (fuel copyOrigin fresh final : Nat)
    (holes : Holes) (renames : Renames) (head : Atom) (arguments : List Tree)
    (output : Tree)
    (isMacro : macros.contains head.name = true)
    (notHole : lookup head.name holes = none)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list (.atom head :: arguments)) = some (output, final)) :
    ∃ copiedArguments,
      copyManyWithMacros macros fuel copyOrigin holes renames fresh arguments =
        some (copiedArguments, final) ∧
      output = .list (.atom { head with origin := some copyOrigin } :: copiedArguments) := by
  cases copied : (operations macros fuel).copyMany copyOrigin holes renames fresh arguments with
  | none => simp [copyWithMacros, operations, isMacro, notHole, copied] at accepted
  | some result =>
      rcases result with ⟨copiedArguments, copiedFresh⟩
      have accepted' :
          some (.list (.atom { head with origin := some copyOrigin } :: copiedArguments),
            copiedFresh) = some (output, final) := by
        simpa [copyWithMacros, operations, isMacro, notHole, copied] using accepted
      have resultEq := Option.some.inj accepted'
      injection resultEq with outputEq finalEq
      subst final
      exact ⟨copiedArguments, by simpa [copyManyWithMacros] using copied,
        outputEq.symm⟩

/-- A literal macro call selected at any ordinary-list depth keeps an explicit
    parent-template origin after copying. The selected occurrence witness is
    exact, so duplicated holes and matching siblings cannot change its origin. -/
theorem literal_call_site_copied_template_head_origin
    (macros : List String) (copyFuel origin : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (arguments items copied : List Tree)
    (cost fresh final : Nat)
    (site : MacroTermination.LiteralCallSite macros head arguments items cost)
    (known : macros.contains head.name = true)
    (headNotHole : head.name ∉ holes.map Prod.fst)
    (lookupNone : (lookup head.name holes).isNone = true)
    (copiedItems : copyManyWithMacros macros (copyFuel + cost) origin holes renames
      fresh items = some (copied, final)) :
    ∃ copiedCall callFresh callFinal copiedArguments sourcePath path,
      copyWithMacros macros (copyFuel + 1) origin holes renames callFresh
        (.list (.atom head :: arguments)) = some (copiedCall, callFinal) ∧
      TreeSubtree copiedCall (.list copied) ∧
      MacroTermination.CopyPath (.list items) sourcePath
        (.list (.atom head :: arguments)) ∧
      MacroTermination.CopyPath (.list copied) path copiedCall ∧
      path = sourcePath ∧
      copiedCall = .list (.atom { head with origin := some origin } :: copiedArguments) := by
  obtain ⟨copiedCall, callFresh, callFinal, sourcePath, path, callAccepted, located,
      sourceLocation, exactLocation, pathEq⟩ :=
    MacroTermination.literal_call_site_copy_exposes_call macros holes renames origin copyFuel
      fresh final head arguments items copied cost site known headNotHole lookupNone copiedItems
  have headNotSubstituted : lookup head.name holes = none := by
    cases lookupResult : lookup head.name holes with
    | none => rfl
    | some value => simp [lookupResult] at lookupNone
  obtain ⟨copiedArguments, copiedShape⟩ :=
    copyWithMacros_template_macro_call_head_origin macros copyFuel origin callFresh holes
      renames head arguments copiedCall callFinal known headNotSubstituted callAccepted
  exact ⟨copiedCall, callFresh, callFinal, copiedArguments, sourcePath, path,
    callAccepted, located, sourceLocation, exactLocation, pathEq, copiedShape⟩

/-- Bundle the two facts needed to relate an actual copied call to the template
that created it: its copied head records the parent owner, and its runtime
match is covered by a StaticCall at the selected source occurrence. -/
theorem literal_call_site_lineage_to_static_call
    (rules : List (Nat × Tree)) (macros : List String)
    (templateHoles : List String) (copyHoles : Holes) (renames : Renames)
    (origin childOrigin copyFuel fresh final : Nat) (head : Atom)
    (arguments items copied : List Tree) (cost : Nat)
    (site : MacroTermination.LiteralCallSite macros head arguments items cost)
    (childRule : Tree) (known : macros.contains head.name = true)
    (headNotHole : head.name ∉ copyHoles.map Prod.fst)
    (notHole : head.name ∉ templateHoles)
    (lookupNone : (lookup head.name copyHoles).isNone = true)
    (outerCopied : copyManyWithMacros macros (copyFuel + cost) origin copyHoles renames
      fresh items = some (copied, final))
    (childMember : (childOrigin, childRule) ∈ rules)
    (childMatchesAtSite : ∀ copiedCall callFresh callFinal,
      copyWithMacros macros (copyFuel + 1) origin copyHoles renames callFresh
        (.list (.atom head :: arguments)) = some (copiedCall, callFinal) →
      TreeSubtree copiedCall (.list copied) →
      ∃ childHoles childTemplate,
        matchRule childRule copiedCall = some (childHoles, childTemplate)) :
    ∃ copiedCall callFresh callFinal copiedArguments target sourcePath path lineage,
      copyWithMacros macros (copyFuel + 1) origin copyHoles renames callFresh
        (.list (.atom head :: arguments)) = some (copiedCall, callFinal) ∧
      TreeSubtree copiedCall (.list copied) ∧
      MacroTermination.CopyPath (.list items) sourcePath
        (.list (.atom head :: arguments)) ∧
      MacroTermination.CopyPath (.list copied) path copiedCall ∧
      path = sourcePath ∧
      copiedCall = .list (.atom {head with origin := some origin} :: copiedArguments) ∧
      lineage = CallLineage.literal origin (callOriginOf head) ∧
      CallLineage.visibleOrigin lineage =
        callOriginOf {head with origin := some origin} ∧
      StaticCall rules templateHoles (.list items) target := by
  obtain ⟨copiedCall, callFresh, callFinal, copiedArguments, sourcePath, path,
      callAccepted, located, sourceLocated, exactLocation, pathEq, headOrigin⟩ :=
    literal_call_site_copied_template_head_origin macros copyFuel origin
    copyHoles renames head arguments items copied cost fresh final site known headNotHole
    lookupNone outerCopied
  obtain ⟨target, sourceCall⟩ :=
    MacroTermination.literal_call_site_copy_and_match_to_static_call rules macros
      templateHoles copyHoles renames origin childOrigin copyFuel fresh final head arguments
      items copied cost site childRule known notHole
      lookupNone outerCopied childMember childMatchesAtSite
  refine ⟨copiedCall, callFresh, callFinal, copiedArguments, target, sourcePath, path,
    CallLineage.literal origin (callOriginOf head), callAccepted, located,
    sourceLocated, exactLocation, pathEq, headOrigin, rfl, ?_, sourceCall⟩
  simp [CallLineage.visibleOrigin, callOriginOf]

/-- Turn the exact copied-call lineage into the checked parent-to-child graph
edge and its accepted rank decrease. -/
theorem literal_call_site_lineage_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (index owner childOrigin origin copyFuel fresh final : Nat)
    (rule : Tree) (tail : List (Nat × Tree)) (templateHoles : List String)
    (template : Tree) (copyHoles : Holes) (renames : Renames)
    (head : Atom) (arguments items copied : List Tree) (cost : Nat)
    (templateContains : TreeSubtree (.list items) template)
    (site : MacroTermination.LiteralCallSite (macroNames rules) head arguments items cost)
    (childRule : Tree) (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : head.name ∉ copyHoles.map Prod.fst)
    (notHole : head.name ∉ templateHoles)
    (lookupNone : (lookup head.name copyHoles).isNone = true)
    (outerCopied : copyManyWithMacros (macroNames rules) (copyFuel + cost) origin copyHoles
      renames fresh items = some (copied, final))
    (childMember : (childOrigin, childRule) ∈ rules)
    (childMatchesAtSite : ∀ copiedCall callFresh callFinal,
      copyWithMacros (macroNames rules) (copyFuel + 1) origin copyHoles renames callFresh
        (.list (.atom head :: arguments)) = some (copiedCall, callFinal) →
      TreeSubtree copiedCall (.list copied) →
      ∃ childHoles childTemplate,
        matchRule childRule copiedCall = some (childHoles, childTemplate))
    (parsed : parameters rule = some (templateHoles, template))
    (dependencyCheck : calls graphFuel rules templateHoles template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ target, (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  obtain ⟨_copiedCall, _callFresh, _callFinal, _copiedArguments, target, _sourcePath,
      _path, _lineage, _callAccepted, _located, _sourceLocated, _exactLocation, _pathEq,
      _headOrigin, _lineageEq, _visibleOrigin, sourceCall⟩ :=
    literal_call_site_lineage_to_static_call rules (macroNames rules) templateHoles copyHoles
      renames origin childOrigin copyFuel fresh final head arguments items copied cost site
      childRule known headNotHole notHole lookupNone outerCopied childMember childMatchesAtSite
  have sourceCallInTemplate : StaticCall rules templateHoles template target :=
    templateContains.liftStaticCall sourceCall
  have edge := MacroTermination.graphRows_static_call_edge graphFuel rules index owner rule tail
    templateHoles template target edges parsed dependencyCheck sourceCallInTemplate graphAccepted
  exact ⟨target, edge, checkRanks_decreases ranksAccepted edge⟩

theorem copyWithMacros_literal_macro_call_static_calls
    (macros : List String) (fuel copyOrigin fresh : Nat)
    (rules : List (Nat × Tree)) (holes : Holes) (renames : Renames)
    (head : Atom) (arguments : List Tree) (output : Tree) (final target : Nat)
    (known : macros.contains head.name = true)
    (headNotSubstituted : (lookup head.name holes).isNone = true)
    (targetMember : target ∈ targetsOfSignature head.name arguments.length 0 rules)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list (.atom head :: arguments)) = some (output, final)) :
    ∃ copiedArguments,
      output = .list (.atom {head with origin := some copyOrigin} :: copiedArguments) ∧
      StaticCall rules (holes.map Prod.fst) (.list (.atom head :: arguments)) target ∧
      StaticCall rules (holes.map Prod.fst) output target := by
  obtain ⟨copiedArguments, argumentsAccepted, outputEq⟩ :=
    copyWithMacros_root_macro_call_parts macros fuel copyOrigin holes renames fresh final
      head arguments output known headNotSubstituted accepted
  have argumentsLength := copyManyWithMacros_preserves_length macros fuel copyOrigin holes
    renames fresh arguments copiedArguments final argumentsAccepted
  have headNotHole : head.name ∉ holes.map Prod.fst := by
    intro member
    have found := lookup_isSome_of_mem_keys head.name holes member
    cases result : lookup head.name holes with
    | none => simp [result] at found
    | some argument => simp [result] at headNotSubstituted
  have inputCall : StaticCall rules (holes.map Prod.fst)
      (.list (.atom head :: arguments)) target :=
    .direct headNotHole targetMember
  have outputCall : StaticCall rules (holes.map Prod.fst) output target := by
    rw [outputEq]
    apply StaticCall.direct
    · exact headNotHole
    · simpa [argumentsLength] using targetMember
  exact ⟨copiedArguments, outputEq, inputCall, outputCall⟩

theorem targetsOfSignature_subset_targetsOfArity (name : String) (arity start : Nat)
    (rules : List (Nat × Tree)) :
    ∀ target, target ∈ targetsOfSignature name arity start rules →
      target ∈ targetsOfArity arity start rules := by
  induction rules generalizing start with
  | nil => intro target member; simp [targetsOfSignature] at member
  | cons entry tail ih =>
      rcases entry with ⟨owner, rule⟩
      intro target member
      by_cases sigEq : signature rule = some (name, arity)
      · have splitMember : target = start ∨
            target ∈ targetsOfSignature name arity (start + 1) tail := by
          simpa [targetsOfSignature, sigEq] using member
        rcases splitMember with same | inTail
        · subst target
          simp [targetsOfArity, sigEq]
        · have tailMember := ih (start + 1) _ inTail
          simpa [targetsOfSignature, targetsOfArity, sigEq] using Or.inr tailMember
      · have inTail : target ∈ targetsOfSignature name arity (start + 1) tail := by
          simpa [targetsOfSignature, sigEq] using member
        have tailMember := ih (start + 1) target inTail
        by_cases arityEq : (signature rule).map Prod.snd = some arity
        · simpa [targetsOfArity, arityEq] using Or.inr tailMember
        · simpa [targetsOfArity, arityEq] using tailMember

/-- A zero-argument call whose head is a formal hole is copied as the atom
    supplied for that hole. Any resulting runtime candidate is therefore in
    the conservative same-arity candidate set emitted for the source hole
    head. -/
theorem copyWithMacros_zero_arg_hole_head_static_call
    (macros : List String) (fuel copyOrigin fresh : Nat)
    (rules : List (Nat × Tree)) (holes : Holes) (renames : Renames)
    (holeHead actualHead : Atom) (output : Tree) (final target : Nat)
    (neutralHead : counterNeutralListHead macros [.atom holeHead] = true)
    (renameMiss : lookup holeHead.name renames = none)
    (holeHit : lookup holeHead.name holes = some (.atom actualHead))
    (accepted : copyWithMacros macros (fuel + 2) copyOrigin holes renames fresh
      (.list [.atom holeHead]) = some (output, final))
    (outputCall : StaticCall rules [] output target) :
    output = .list [.atom actualHead] ∧
      StaticCall rules (holes.map Prod.fst) (.list [.atom holeHead]) target := by
  have copiedHead : copyManyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      [.atom holeHead] = some ([.atom actualHead], fresh) := by
    cases fuel with
    | zero =>
        have impossible : (operations macros 2).copy copyOrigin holes renames fresh
            (.list [.atom holeHead]) = some (output, final) := by
          simpa [copyWithMacros] using accepted
        rw [copyNeutralList_uses_copyMany macros 1 copyOrigin holes renames fresh
          [.atom holeHead] neutralHead] at impossible
        simp [copyManyWithMacros, operations] at impossible
    | succ fuel =>
        simp [copyManyWithMacros, operations, renameMiss, holeHit]
  have accepted' : (operations macros (fuel + 2)).copy copyOrigin holes renames fresh
      (.list [.atom holeHead]) = some (output, final) := by
    simpa [copyWithMacros] using accepted
  rw [copyNeutralList_uses_copyMany macros (fuel + 1) copyOrigin holes renames fresh
    [.atom holeHead] neutralHead] at accepted'
  simp only [copyManyWithMacros] at copiedHead
  simp [copiedHead] at accepted'
  rcases accepted' with ⟨rfl, rfl⟩
  have actualCall : StaticCall rules [] (.list [.atom actualHead]) target := by
    simpa using outputCall
  have headIsHole : holeHead.name ∈ holes.map Prod.fst :=
    lookup_some_implies_mem_keys holeHead.name holes (.atom actualHead) holeHit
  constructor
  · rfl
  · cases actualCall with
    | direct _ targetMember =>
        exact .substitutedHead headIsHole
          (targetsOfSignature_subset_targetsOfArity actualHead.name 0 0 rules target targetMember)
    | substitutedHead impossible _ => simp at impossible
    | @nested items child _ childMember inner =>
        have childEq : child = .atom actualHead := by
          simpa using childMember
        subst child
        cases inner with
        | substitutedExpression impossible _ => simp at impossible

inductive AtomListCopies (copyOrigin : Nat) (holes : Holes) (renames : Renames) :
    List Tree → List Tree → Prop where
  | nil : AtomListCopies copyOrigin holes renames [] []
  | cons (head : Atom) (copiedHead : Tree) (tail copiedTail : List Tree) :
      AtomCopyProvenance copyOrigin holes renames head copiedHead →
      AtomListCopies copyOrigin holes renames tail copiedTail →
      AtomListCopies copyOrigin holes renames (.atom head :: tail) (copiedHead :: copiedTail)

theorem AtomListCopies.length_eq {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied) :
    source.length = copied.length := by
  induction copies with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp [ih]

theorem AtomListCopies.output_origins_valid {copyOrigin : Nat} {rules : List (Nat × Tree)}
    {holes : Holes} {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (sourceValid : ∀ head, .atom head ∈ source → AtomOriginValid rules head)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin) :
    TreeListOriginsValid rules copied := by
  induction copies with
  | nil => simp [TreeListOriginsValid]
  | @cons head copiedHead tail copiedTail headProvenance tailProvenance ih =>
      intro tree member
      simp only [List.mem_cons] at member
      rcases member with same | inTail
      · subst tree
        exact headProvenance.origin_valid (sourceValid head (by simp)) holesValid copyOriginValid
      · have tailSourceValid : ∀ atom, .atom atom ∈ tail → AtomOriginValid rules atom := by
          intro atom atomMember
          exact sourceValid atom (List.mem_cons_of_mem _ atomMember)
        exact ih tailSourceValid tree inTail

theorem copyMany_atom_list_provenance (macros : List String) (copyOrigin fresh : Nat)
    (holes : Holes) (renames : Renames) {source copied : List Tree}
    (provenance : AtomListCopies copyOrigin holes renames source copied) :
    copyManyWithMacros macros (source.length + 1) copyOrigin holes renames fresh source =
      some (copied, fresh) := by
  induction provenance with
  | nil => simp [copyManyWithMacros, operations]
  | @cons head copiedHead tail copiedTail headProvenance tailProvenance ih =>
      have headCopied : copyWithMacros macros (tail.length + 1) copyOrigin holes renames fresh
          (.atom head) = some (copiedHead, fresh) :=
        copyWithMacros_atom_of_provenance macros tail.length copyOrigin fresh holes renames
          head copiedHead headProvenance
      have headCopied' : (operations macros (tail.length + 1)).copy copyOrigin holes renames
          fresh (.atom head) = some (copiedHead, fresh) := by
        simpa [copyWithMacros] using headCopied
      have tailCopied' : (operations macros (tail.length + 1)).copyMany copyOrigin holes renames
          fresh tail = some (copiedTail, fresh) := by
        simpa [copyManyWithMacros] using ih
      change (operations macros (tail.length + 2)).copyMany copyOrigin holes renames fresh
        (.atom head :: tail) = some (copiedHead :: copiedTail, fresh)
      change ((operations macros (tail.length + 1)).copy copyOrigin holes renames fresh
          (.atom head)).bind (fun pair =>
            ((operations macros (tail.length + 1)).copyMany copyOrigin holes renames pair.2 tail).bind
              (fun tailPair => some (pair.1 :: tailPair.1, tailPair.2))) = _
      simp [headCopied', tailCopied']

theorem copyManyWithMacros_origins_valid_of_element_copies (macros : List String) :
    ∀ (fuel copyOrigin : Nat) (rules : List (Nat × Tree)) (holes : Holes)
      (renames : Renames) (fresh : Nat) (source copied : List Tree) (final : Nat),
      (∀ tree, tree ∈ source → ∀ childFuel childFresh childOutput childFinal,
        copyWithMacros macros childFuel copyOrigin holes renames childFresh tree =
          some (childOutput, childFinal) → TreeOriginsValid rules childOutput) →
      copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
        some (copied, final) → TreeListOriginsValid rules copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro copyOrigin rules holes renames fresh source copied final _ accepted
      simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      intro copyOrigin rules holes renames fresh source copied final copyValid accepted
      cases source with
      | nil =>
          simp [copyManyWithMacros, operations] at accepted
          rcases accepted with ⟨rfl, rfl⟩
          simp [TreeListOriginsValid]
      | cons head tail =>
          obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted, shape⟩ :=
            copyManyWithMacros_cons_parts_succ macros fuel copyOrigin holes renames fresh
              head tail copied final accepted
          have headValid : TreeOriginsValid rules copiedHead := by
            cases fuel with
            | zero => simp [operations] at headAccepted
            | succ fuel =>
                apply copyValid head (by simp) (fuel + 1) fresh copiedHead middle
                simpa [copyWithMacros] using headAccepted
          have tailValid : TreeListOriginsValid rules copiedTail :=
            ih copyOrigin rules holes renames middle tail copiedTail final
              (by
                intro tree member childFuel childFresh childOutput childFinal childAccepted
                exact copyValid tree (List.mem_cons_of_mem _ member) childFuel childFresh
                  childOutput childFinal childAccepted)
              tailAccepted
          rw [shape]
          exact TreeListOriginsValid.cons headValid tailValid

theorem copyMany_atom_list_success_has_provenance (macros : List String)
    (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final)) :
    AtomListCopies copyOrigin holes renames source copied := by
  induction source generalizing copied final fresh with
  | nil =>
      simp [copyManyWithMacros, operations] at accepted
      rcases accepted with ⟨rfl, rfl⟩
      exact .nil
  | cons item tail ih =>
      obtain ⟨head, itemEq⟩ := allAtoms item (by simp)
      subst item
      have tailAtoms : ∀ tree, tree ∈ tail → ∃ atom, tree = .atom atom := by
        intro tree member
        exact allAtoms tree (List.mem_cons_of_mem _ member)
      obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted, shape⟩ :=
        copyManyWithMacros_cons_parts_succ macros (tail.length + 1) copyOrigin holes renames
          fresh (.atom head) tail copied final (by simpa using accepted)
      have headProvenance : AtomCopyProvenance copyOrigin holes renames head copiedHead := by
        apply copyWithMacros_atom_has_provenance macros (tail.length + 1) copyOrigin fresh
          holes renames head copiedHead middle
        simpa [copyWithMacros] using headAccepted
      have tailProvenance : AtomListCopies copyOrigin holes renames tail copiedTail :=
        ih (copied := copiedTail) (final := final) (fresh := middle) tailAtoms tailAccepted
      rw [shape]
      exact .cons head copiedHead tail copiedTail headProvenance tailProvenance

theorem copyMany_atom_list_success_has_provenance_any_fuel (macros : List String) :
    ∀ (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
      (source copied : List Tree) (final : Nat),
      (∀ tree, tree ∈ source → ∃ atom, tree = .atom atom) →
      copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
        some (copied, final) →
      AtomListCopies copyOrigin holes renames source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro copyOrigin fresh holes renames source copied final _ accepted
      simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      intro copyOrigin fresh holes renames source copied final allAtoms accepted
      cases source with
      | nil =>
          simp [copyManyWithMacros, operations] at accepted
          rcases accepted with ⟨rfl, rfl⟩
          exact .nil
      | cons item tail =>
          obtain ⟨head, itemEq⟩ := allAtoms item (by simp)
          subst item
          have tailAtoms : ∀ tree, tree ∈ tail → ∃ atom, tree = .atom atom := by
            intro tree member
            exact allAtoms tree (List.mem_cons_of_mem _ member)
          obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted, shape⟩ :=
            copyManyWithMacros_cons_parts_succ macros fuel copyOrigin holes renames fresh
              (.atom head) tail copied final accepted
          have headProvenance :
              AtomCopyProvenance copyOrigin holes renames head copiedHead := by
            cases fuel with
            | zero => simp [operations] at headAccepted
            | succ fuel =>
                apply copyWithMacros_atom_has_provenance macros fuel copyOrigin fresh
                  holes renames head copiedHead middle
                simpa [copyWithMacros] using headAccepted
          have tailProvenance : AtomListCopies copyOrigin holes renames tail copiedTail :=
            ih copyOrigin middle holes renames tail copiedTail final tailAtoms tailAccepted
          rw [shape]
          exact .cons head copiedHead tail copiedTail headProvenance tailProvenance

theorem copyMany_atom_list_success_origins_valid (macros : List String)
    (copyOrigin fresh : Nat) (rules : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (sourceValid : ∀ atom, .atom atom ∈ source → AtomOriginValid rules atom)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final)) :
    TreeListOriginsValid rules copied := by
  have copies := copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes
    renames source copied final allAtoms accepted
  exact copies.output_origins_valid sourceValid holesValid copyOriginValid

theorem copyMany_atom_list_success_origins_valid_any_fuel (macros : List String)
    (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (sourceValid : ∀ atom, .atom atom ∈ source → AtomOriginValid rules atom)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin)
    (accepted : copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    TreeListOriginsValid rules copied := by
  have copies := copyMany_atom_list_success_has_provenance_any_fuel macros fuel copyOrigin
    fresh holes renames source copied final allAtoms accepted
  exact copies.output_origins_valid sourceValid holesValid copyOriginValid

theorem copyWithMacros_neutral_atom_list_origins_valid (macros : List String)
    (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree)) (holes : Holes)
    (renames : Renames) (source copied : List Tree) (final : Nat)
    (headSafe : counterNeutralListHead macros source = true)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (sourceValid : ∀ atom, .atom atom ∈ source → AtomOriginValid rules atom)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list source) = some (.list copied, final)) :
    TreeOriginsValid rules (.list copied) := by
  have accepted' : (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
      (.list source) = some (.list copied, final) := by
    simpa [copyWithMacros] using accepted
  rw [copyNeutralList_uses_copyMany macros fuel copyOrigin holes renames fresh source headSafe]
    at accepted'
  cases copiedMany : (operations macros fuel).copyMany copyOrigin holes renames fresh source with
  | none => simp [copiedMany] at accepted'
  | some result =>
      rcases result with ⟨items, next⟩
      have resultEq : (items, next) = (copied, final) := by
        simpa [copiedMany] using accepted'
      have itemsEq : items = copied := by simpa using congrArg Prod.fst resultEq
      have itemsValid := copyMany_atom_list_success_origins_valid_any_fuel macros fuel
        copyOrigin fresh rules holes renames source items next allAtoms sourceValid
        holesValid copyOriginValid (by simpa [copyManyWithMacros] using copiedMany)
      rw [← itemsEq]
      exact itemsValid.list

theorem copyWithMacros_neutral_list_origins_valid_of_copyMany (macros : List String)
    (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree)) (holes : Holes)
    (renames : Renames) (source copied : List Tree) (final : Nat)
    (headSafe : counterNeutralListHead macros source = true)
    (copyManyOutputValid : ∀ copiedItems,
      copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
        some (copiedItems, final) → TreeListOriginsValid rules copiedItems)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list source) = some (.list copied, final)) :
    TreeOriginsValid rules (.list copied) := by
  have accepted' : (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
      (.list source) = some (.list copied, final) := by
    simpa [copyWithMacros] using accepted
  rw [copyNeutralList_uses_copyMany macros fuel copyOrigin holes renames fresh source headSafe]
    at accepted'
  cases copiedMany : (operations macros fuel).copyMany copyOrigin holes renames fresh source with
  | none => simp [copiedMany] at accepted'
  | some result =>
      rcases result with ⟨items, next⟩
      have resultEq : (items, next) = (copied, final) := by
        simpa [copiedMany] using accepted'
      have itemsEq : items = copied := by simpa using congrArg Prod.fst resultEq
      have finalEq : next = final := by simpa using congrArg Prod.snd resultEq
      have manyAccepted : copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
          some (items, final) := by
        simpa [copyManyWithMacros, finalEq] using copiedMany
      have itemsValid := copyManyOutputValid items manyAccepted
      rw [← itemsEq]
      exact itemsValid.list

/-- Origin validity composes through every recursively nested neutral tree,
    rather than only through flat atom lists. `CounterNeutralTree` excludes
    the root dispatch forms (macro calls, lambda, let, and match), so each
    successful list copy is exactly the ordinary recursive `copyMany` path.
    This is the structural origin-preservation case used by provenance proofs
    for arbitrarily nested ordinary syntax. -/
theorem copyWithMacros_counterNeutralTree_origins_valid (macros : List String)
    (value : Tree) (safe : CounterNeutralTree macros value) :
    ∀ (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree)) (holes : Holes)
      (renames : Renames) (copied : Tree) (final : Nat),
      TreeOriginsValid rules value → HolesOriginsValid rules holes →
      RuleOwnerValid rules copyOrigin →
      copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh value =
        some (copied, final) → TreeOriginsValid rules copied := by
  refine CounterNeutralTree.rec
    (motive_1 := fun value _ => ∀ (fuel copyOrigin fresh : Nat)
      (rules : List (Nat × Tree)) (holes : Holes) (renames : Renames)
      (copied : Tree) (final : Nat), TreeOriginsValid rules value →
      HolesOriginsValid rules holes → RuleOwnerValid rules copyOrigin →
      copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh value =
        some (copied, final) → TreeOriginsValid rules copied)
    (motive_2 := fun trees _ => ∀ (fuel copyOrigin fresh : Nat)
      (rules : List (Nat × Tree)) (holes : Holes) (renames : Renames)
      (copied : List Tree) (final : Nat), TreeListOriginsValid rules trees →
      HolesOriginsValid rules holes → RuleOwnerValid rules copyOrigin →
      copyManyWithMacros macros (fuel + 1) copyOrigin holes renames fresh trees =
        some (copied, final) → TreeListOriginsValid rules copied)
    ?_ ?_ ?_ ?_ safe
  · intro atom fuel copyOrigin fresh rules holes renames copied final sourceValid
      holesValid originValid accepted
    exact copyWithMacros_atom_origins_valid macros fuel copyOrigin fresh rules holes renames
      atom copied final (sourceValid atom (AtomOccurs.here atom)) holesValid originValid accepted
  · intro items headSafe children childrenIH fuel copyOrigin fresh rules holes renames
      copied final sourceValid holesValid originValid accepted
    cases fuel with
    | zero =>
        have accepted' : (operations macros 1).copy copyOrigin holes renames fresh
            (.list items) = some (copied, final) := by
          simpa [copyWithMacros] using accepted
        rw [copyNeutralList_uses_copyMany macros 0 copyOrigin holes renames fresh items
          headSafe] at accepted'
        cases items <;> simp [copyManyWithMacros, operations] at accepted' ⊢
    | succ fuel =>
        have accepted' : (operations macros (fuel + 2)).copy copyOrigin holes renames fresh
            (.list items) = some (copied, final) := by
          simpa [copyWithMacros] using accepted
        rw [copyNeutralList_uses_copyMany macros (fuel + 1) copyOrigin holes renames fresh
          items headSafe] at accepted'
        cases copied with
        | atom atom => simp at accepted'
        | list copiedItems =>
            cases manyResult : (operations macros (fuel + 1)).copyMany copyOrigin holes
                renames fresh items with
            | none => simp [manyResult] at accepted'
            | some result =>
                rcases result with ⟨itemsOut, next⟩
                have pairEq : (itemsOut, next) = (copiedItems, final) := by
                  simpa [manyResult] using accepted'
                have itemsEq : itemsOut = copiedItems := congrArg Prod.fst pairEq
                have finalEq : next = final := congrArg Prod.snd pairEq
                have manyAccepted : copyManyWithMacros macros (fuel + 1) copyOrigin
                    holes renames fresh items = some (itemsOut, next) := by
                  change (operations macros (fuel + 1)).copyMany copyOrigin holes renames
                    fresh items = some (itemsOut, next)
                  exact manyResult
                have itemsValid := childrenIH fuel copyOrigin fresh rules holes renames
                  itemsOut next (by
                    intro tree member atom occurs
                    exact sourceValid atom (AtomOccurs.inList member occurs))
                  holesValid originValid manyAccepted
                rw [← itemsEq]
                exact itemsValid.list
  · intro fuel copyOrigin fresh rules holes renames copied final _sourceValid
      _holesValid _originValid accepted
    cases fuel with
    | zero =>
        simp [copyManyWithMacros, operations] at accepted
        rcases accepted with ⟨rfl, rfl⟩
        simp [TreeListOriginsValid]
    | succ fuel =>
        simp [copyManyWithMacros, operations] at accepted
        rcases accepted with ⟨rfl, rfl⟩
        simp [TreeListOriginsValid]
  · intro head headSafe tail tailSafe headIH tailIH fuel copyOrigin fresh rules holes renames
      copied final sourceValid holesValid originValid accepted
    cases fuel with
    | zero => simp [copyManyWithMacros, operations] at accepted
    | succ fuel =>
        obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted, shape⟩ :=
          copyManyWithMacros_cons_parts_succ macros (fuel + 1) copyOrigin holes renames fresh
            head tail copied final accepted
        have sourceHeadValid : TreeOriginsValid rules head := sourceValid head (by simp)
        have sourceTailValid : TreeListOriginsValid rules tail := by
          intro tree member
          exact sourceValid tree (List.mem_cons_of_mem _ member)
        have headValid := headIH fuel copyOrigin fresh rules holes renames copiedHead middle
          sourceHeadValid
          holesValid originValid (by simpa [copyWithMacros] using headAccepted)
        have tailValid := tailIH fuel copyOrigin middle rules holes renames copiedTail final
          sourceTailValid
          holesValid originValid (by simpa [copyManyWithMacros] using tailAccepted)
        rw [shape]
        exact TreeListOriginsValid.cons headValid tailValid

/- A positional copy relation for recursively nested neutral syntax. Unlike
   `AtomListCopies`, each child may itself be a list, and an inherited atom
   records the complete captured expression it substituted. -/
mutual
  inductive CounterNeutralTreeCopies (macros : List String) (copyOrigin : Nat)
      (holes : Holes) (renames : Renames) : Tree → Tree → Prop where
    | atom (source : Atom) (copied : Tree) :
        AtomCopyProvenance copyOrigin holes renames source copied →
        CounterNeutralTreeCopies macros copyOrigin holes renames (.atom source) copied
    | list (items copied : List Tree) :
        CounterNeutralTree macros (.list items) →
        CounterNeutralTreesCopies macros copyOrigin holes renames items copied →
        CounterNeutralTreeCopies macros copyOrigin holes renames (.list items) (.list copied)

  inductive CounterNeutralTreesCopies (macros : List String) (copyOrigin : Nat)
      (holes : Holes) (renames : Renames) : List Tree → List Tree → Prop where
    | nil : CounterNeutralTreesCopies macros copyOrigin holes renames [] []
    | cons (source copied : Tree) (sources copiedTail : List Tree) :
        CounterNeutralTree macros source →
        CounterNeutralTreeCopies macros copyOrigin holes renames source copied →
        CounterNeutralTreesCopies macros copyOrigin holes renames sources copiedTail →
        CounterNeutralTreesCopies macros copyOrigin holes renames
          (source :: sources) (copied :: copiedTail)
end

/- A general positional description of a syntax-preserving copier result.
   Unlike `CounterNeutralTreeCopies`, this relation also permits literal
   macro heads and special-form nodes; atom provenance records renaming or
   origin updates, while list indices remain unchanged. -/
mutual
  inductive ShapePreservingTreeCopy (copyOrigin : Nat) (holes : Holes)
      (renames : Renames) : Tree → Tree → Prop where
    | atom {source : Atom} {copied : Tree} :
        AtomCopyProvenance copyOrigin holes renames source copied →
        ShapePreservingTreeCopy copyOrigin holes renames (.atom source) copied
    | unchangedAtom {source : Atom} :
        ShapePreservingTreeCopy copyOrigin holes renames (.atom source) (.atom source)
    | macroHeadAtom {source : Atom} :
        lookup source.name holes = none →
        ShapePreservingTreeCopy copyOrigin holes renames (.atom source)
          (.atom {source with origin := some copyOrigin})
    | list {sourceItems copiedItems : List Tree} :
        ShapePreservingTreesCopy copyOrigin holes renames sourceItems copiedItems →
        ShapePreservingTreeCopy copyOrigin holes renames (.list sourceItems)
          (.list copiedItems)

  inductive ShapePreservingTreesCopy (copyOrigin : Nat) (holes : Holes)
      (renames : Renames) : List Tree → List Tree → Prop where
    | nil : ShapePreservingTreesCopy copyOrigin holes renames [] []
    | cons {source copied : Tree} {sources copiedTail : List Tree} :
        ShapePreservingTreeCopy copyOrigin holes renames source copied →
        ShapePreservingTreesCopy copyOrigin holes renames sources copiedTail →
        ShapePreservingTreesCopy copyOrigin holes renames (source :: sources)
          (copied :: copiedTail)
end

theorem ShapePreservingTreeCopy.identity
    {copyOrigin : Nat} {holes : Holes} {renames : Renames} (tree : Tree) :
    ShapePreservingTreeCopy copyOrigin holes renames tree tree := by
  exact Tree.rec
    (motive_1 := fun tree => ShapePreservingTreeCopy copyOrigin holes renames tree tree)
    (motive_2 := fun items =>
      ShapePreservingTreesCopy copyOrigin holes renames items items)
    (fun atom => ShapePreservingTreeCopy.unchangedAtom (source := atom))
    (fun _ children => ShapePreservingTreeCopy.list children)
    ShapePreservingTreesCopy.nil
    (fun _ _ headCopy tailCopy => ShapePreservingTreesCopy.cons headCopy tailCopy)
    tree

/-- A successful lexical binder is a shape-preserving atom copy in the
    environment returned by that binder. This exposes the generated spelling
    as an actual rename lookup, so parameter, let, and match copy proofs can
    reuse the common positional-copy relation. -/
theorem binder_success_shapePreserving
    (copyOrigin : Nat) (holes : Holes) (renames names : Renames)
    (fresh final : Nat) (source : Atom) (copied : Tree)
    (accepted : binder holes renames fresh (.atom source) =
      some (copied, names, final)) :
    ShapePreservingTreeCopy copyOrigin holes names (.atom source) copied := by
  obtain ⟨generated, copiedEq, originEq⟩ :=
    binder_atom_origin_preserved holes renames fresh source copied names final accepted
  obtain ⟨generated', copiedEq', namesEq, _finalEq⟩ :=
    binder_atom_success_records_lookup holes renames fresh source copied names final accepted
  have generatedEq : generated' = generated :=
    Tree.atom.inj (copiedEq'.symm.trans copiedEq)
  subst generated'
  have lookupFound : lookup source.name names = some generated := by
    rw [namesEq]
    simp [lookup]
  have generatedShape : generated =
      ⟨generated.name, source.origin, generated.token⟩ := by
    cases generated with
    | mk name origin token =>
        change origin = source.origin at originEq
        subst origin
        rfl
  rw [copiedEq, generatedShape]
  exact .atom (.renamed generated lookupFound)

/-- Positional copy evidence for lambda parameters. Each binder name records
    the rename environment returned at its own binding point; annotations
    remain unchanged, and later binders may extend that environment. -/
inductive ShapePreservingParametersCopy (copyOrigin : Nat) (holes : Holes) :
    List Tree → List Tree → Prop where
  | nil : ShapePreservingParametersCopy copyOrigin holes [] []
  | cons {sourceName : Atom} {copiedName annotation : Tree}
      {sourceTail copiedTail : List Tree} :
      (∃ (binderNames : Renames) (generated : Atom) (counter : Nat),
        copiedName = .atom generated ∧
        ShapePreservingTreeCopy copyOrigin holes binderNames (.atom sourceName) copiedName ∧
        lookup sourceName.name binderNames = some generated ∧
        generated.name = "#%nlisp" ++ toString counter ∧
        generated.token = 3 * counter + 2) →
      ShapePreservingParametersCopy copyOrigin holes sourceTail copiedTail →
      ShapePreservingParametersCopy copyOrigin holes
        (.list [.atom sourceName, annotation] :: sourceTail)
        (.list [copiedName, annotation] :: copiedTail)

/-- A successful `copyParameters` scan yields positional evidence for every
    binder and retains every annotation, without requiring a special form or
    neutral-copy assumption on the annotations. -/
theorem copyParameters_success_shapePreserving (macros : List String)
    (copyOrigin : Nat) :
    ∀ (fuel : Nat) (holes : Holes) (renames : Renames) (fresh : Nat)
      (source copied : List Tree) (names : Renames) (final : Nat),
      (operations macros fuel).copyParameters holes renames fresh source =
        some (copied, names, final) →
      ShapePreservingParametersCopy copyOrigin holes source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes renames fresh source copied names final accepted
      simp [operations] at accepted
  | succ fuel ih =>
      intro holes renames fresh source copied names final accepted
      cases source with
      | nil =>
          simp [operations] at accepted
          rcases accepted with ⟨rfl, rfl, rfl⟩
          exact .nil
      | cons parameter tail =>
          cases parameter with
          | atom atom => simp [operations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [operations] at accepted
              | cons name remaining =>
                  cases remaining with
                  | nil => simp [operations] at accepted
                  | cons annotation extra =>
                      cases extra with
                      | cons extraHead extraTail => simp [operations] at accepted
                      | nil =>
                          cases name with
                          | list nested => simp [operations, binder] at accepted
                          | atom sourceName =>
                              simp only [operations] at accepted
                              generalize binderResult : binder holes renames fresh
                                (.atom sourceName) = binderOption at accepted
                              cases binderOption with
                              | none => simp [binderResult] at accepted
                              | some binderTuple =>
                                  rcases binderTuple with ⟨copiedName, nextNames, nextFresh⟩
                                  generalize tailResult :
                                    (operations macros fuel).copyParameters holes nextNames
                                      nextFresh tail = tailOption at accepted
                                  cases tailOption with
                                  | none => simp [binderResult, tailResult] at accepted
                                  | some tailTuple =>
                                      rcases tailTuple with ⟨copiedTail, finalNames, finalFresh⟩
                                      simp [binderResult, tailResult] at accepted
                                      rcases accepted with ⟨copiedEq, namesEq, finalEq⟩
                                      subst copied
                                      subst names
                                      subst final
                                      have binderAccepted : binder holes renames fresh
                                          (.atom sourceName) =
                                            some (copiedName, nextNames, nextFresh) := by
                                        simpa [binderResult]
                                      have binderShape := binder_success_shapePreserving
                                        copyOrigin holes renames nextNames fresh nextFresh
                                        sourceName copiedName binderAccepted
                                      obtain ⟨generated, copiedNameEq, generatedName,
                                          generatedToken, namesEq, nextFreshEq⟩ :=
                                        binder_success_generated_atom holes renames fresh
                                          sourceName copiedName nextNames nextFresh binderAccepted
                                      have generatedLookup :
                                          lookup sourceName.name nextNames = some generated := by
                                        rw [namesEq]
                                        simp [lookup]
                                      have generatedName' :
                                          generated.name = "#%nlisp" ++ toString nextFresh := by
                                        rw [nextFreshEq]
                                        exact generatedName
                                      have generatedToken' : generated.token = 3 * nextFresh + 2 := by
                                        rw [nextFreshEq]
                                        exact generatedToken
                                      have tailShape := ih holes nextNames nextFresh tail
                                        copiedTail finalNames finalFresh (by
                                          simpa [tailResult])
                                      exact .cons ⟨nextNames, generated, nextFresh,
                                        copiedNameEq, binderShape, generatedLookup,
                                        generatedName', generatedToken'⟩ tailShape

theorem CounterNeutralTreeCopies.toShapePreserving
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : Tree}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes renames source copied) :
    ShapePreservingTreeCopy copyOrigin holes renames source copied := by
  refine CounterNeutralTreeCopies.rec
    (motive_1 := fun source copied _ =>
      ShapePreservingTreeCopy copyOrigin holes renames source copied)
    (motive_2 := fun sources copied _ =>
      ShapePreservingTreesCopy copyOrigin holes renames sources copied)
    ?_ ?_ ?_ ?_ copies
  · intro source copied provenance
    exact ShapePreservingTreeCopy.atom provenance
  · intro items copied _safe _children childrenIH
    exact ShapePreservingTreeCopy.list childrenIH
  · exact ShapePreservingTreesCopy.nil
  · intro head copiedHead tail copiedTail _headSafe _headCopies _tailCopies headIH tailIH
    exact ShapePreservingTreesCopy.cons headIH tailIH

theorem CounterNeutralTreesCopies.toShapePreserving
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : CounterNeutralTreesCopies macros copyOrigin holes renames source copied) :
    ShapePreservingTreesCopy copyOrigin holes renames source copied := by
  cases copies with
  | nil => exact .nil
  | cons sourceHead copiedHead sourceTail copiedTail _ headCopies tailCopies =>
      exact .cons headCopies.toShapePreserving tailCopies.toShapePreserving

def eraseOriginAtom (atom : Atom) : Atom := { atom with origin := none }

mutual
  def eraseOrigins : Tree → Tree
    | .atom atom => .atom (eraseOriginAtom atom)
    | .list items => .list (eraseOriginsList items)

  def eraseOriginsList : List Tree → List Tree
    | [] => []
    | head :: tail => eraseOrigins head :: eraseOriginsList tail
end

def NoHoleOccurrence (holes : List String) (tree : Tree) : Prop :=
  ∀ atom, AtomOccurs atom tree → atom.name ∉ holes

/- If copying only changes atom provenance, then in the absence of formal
   holes the erased source and output have identical syntax. This supports
   exact path reconstruction without relying on membership-only subtrees. -/
theorem ShapePreservingTreeCopy.eraseOrigins_eq_of_noHoles
    {copyOrigin : Nat} {holes : Holes} {source copied : Tree}
    (copies : ShapePreservingTreeCopy copyOrigin holes [] source copied)
    (noHole : NoHoleOccurrence (holes.map Prod.fst) source) :
    eraseOrigins source = eraseOrigins copied := by
  refine ShapePreservingTreeCopy.rec
    (motive_1 := fun source copied _ =>
      NoHoleOccurrence (holes.map Prod.fst) source → eraseOrigins source = eraseOrigins copied)
    (motive_2 := fun sources copied _ =>
      (∀ child, child ∈ sources → NoHoleOccurrence (holes.map Prod.fst) child) →
        eraseOriginsList sources = eraseOriginsList copied)
    ?_ ?_ ?_ ?_ ?_ ?_ copies noHole
  · intro source copied provenance noHole
    cases provenance with
    | renamed replacement found => simp [lookup] at found
    | inherited _ renameMiss holeHit =>
        have holeKey : source.name ∈ holes.map Prod.fst :=
          lookup_some_implies_mem_keys source.name holes _ holeHit
        exact False.elim (noHole source (.here source) holeKey)
    | templateAtom renameMiss holeMiss => simp [eraseOrigins, eraseOriginAtom]
  · intro source noHole
    simp [eraseOrigins, eraseOriginAtom]
  · intro source holeMiss noHole
    simp [eraseOrigins, eraseOriginAtom]
  · intro items copied children childrenIH noHole
    have childrenEq : eraseOriginsList items = eraseOriginsList copied := childrenIH (by
      intro child member atom occurs
      exact noHole atom (.inList member occurs))
    simpa [eraseOrigins] using congrArg Tree.list childrenEq
  · intro noHole
    rfl
  · intro head copiedHead tail copiedTail headCopy tailCopy headIH tailIH noHole
    have headEq : eraseOrigins head = eraseOrigins copiedHead :=
      headIH (noHole head (by simp))
    have tailEq : eraseOriginsList tail = eraseOriginsList copiedTail := tailIH (by
      intro child member
      exact noHole child (List.mem_cons_of_mem head member))
    simp only [eraseOriginsList, headEq, tailEq]

theorem ShapePreservingTreesCopy.get?_source
    {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : List Tree} (copies : ShapePreservingTreesCopy
      copyOrigin holes renames source copied)
    (index : Nat) {copiedTree : Tree}
    (found : copied.get? index = some copiedTree) :
    ∃ sourceTree, source.get? index = some sourceTree ∧
      ShapePreservingTreeCopy copyOrigin holes renames sourceTree copiedTree := by
  induction source generalizing copied index copiedTree with
  | nil => cases copies with | nil => simp [List.get?] at found
  | cons sourceHead sourceTail ih =>
      cases copies with
      | @cons sourceHead copiedHead sourceTail copiedTail headCopy tailCopy =>
          cases index with
          | zero =>
              simp [List.get?] at found
              subst copiedTree
              exact ⟨sourceHead, by simp [List.get?], headCopy⟩
          | succ index =>
              simp [List.get?] at found
              obtain ⟨sourceTree, sourceFound, sourceCopy⟩ :=
                ih (copies := tailCopy) (copied := copiedTail) index found
              exact ⟨sourceTree, by simpa [List.get?] using sourceFound, sourceCopy⟩

theorem eraseOriginsList_length (trees : List Tree) :
    (eraseOriginsList trees).length = trees.length := by
  induction trees with
  | nil => rfl
  | cons head tail ih => simp [eraseOriginsList, ih]

/-- If no source atom is a formal name, recursive neutral copying preserves
    the whole tree shape and every atom name. Only origin metadata changes. -/
theorem CounterNeutralTreeCopies.eraseOrigins_eq_of_noHoles
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {source copied : Tree}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes [] source copied)
    (noHole : NoHoleOccurrence (holes.map Prod.fst) source) :
    eraseOrigins source = eraseOrigins copied := by
  refine CounterNeutralTreeCopies.rec
    (motive_1 := fun source copied _ =>
      NoHoleOccurrence (holes.map Prod.fst) source → eraseOrigins source = eraseOrigins copied)
    (motive_2 := fun sources copied _ =>
      (∀ child, child ∈ sources → NoHoleOccurrence (holes.map Prod.fst) child) →
        eraseOriginsList sources = eraseOriginsList copied)
    ?_ ?_ ?_ ?_ copies noHole
  · intro source copied provenance noHole
    cases provenance with
    | renamed replacement found => simp [lookup] at found
    | inherited _ renameMiss holeHit =>
        have holeKey : source.name ∈ holes.map Prod.fst :=
          lookup_some_implies_mem_keys source.name holes _ holeHit
        exact False.elim (noHole source (.here source) holeKey)
    | templateAtom renameMiss holeMiss =>
        simp [eraseOrigins, eraseOriginAtom]
  · intro items copied safe children childrenIH noHole
    have childrenEq : eraseOriginsList items = eraseOriginsList copied := childrenIH (by
      intro child member atom occurs
      exact noHole atom (.inList member occurs))
    simpa [eraseOrigins] using congrArg Tree.list childrenEq
  · intro noHole
    rfl
  · intro head copiedHead tail copiedTail headSafe headCopies tailCopies headIH tailIH noHole
    have headEq : eraseOrigins head = eraseOrigins copiedHead :=
      headIH (noHole head (by simp))
    have tailEq : eraseOriginsList tail = eraseOriginsList copiedTail := tailIH (by
      intro child member atom occurs
      exact noHole child (List.mem_cons_of_mem head member) atom occurs)
    simp only [eraseOriginsList, headEq, tailEq]

/-- Static call extraction ignores atom-origin metadata. -/
theorem calls_eraseOrigins : ∀ fuel,
    (∀ rules holes tree,
      calls fuel rules holes tree = calls fuel rules holes (eraseOrigins tree)) ∧
    (∀ rules holes trees,
      callsMany fuel rules holes trees = callsMany fuel rules holes
        (eraseOriginsList trees)) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro rules holes tree
        simp [calls, callOperations]
      · intro rules holes trees
        simp [callsMany, callOperations]
  | succ fuel ih =>
      constructor
      · intro rules holes tree
        cases tree with
        | atom atom => simp [calls, callOperations, eraseOrigins, eraseOriginAtom]
        | list items =>
            cases items with
            | nil => simp [calls, callOperations, eraseOrigins, eraseOriginsList]
            | cons first rest =>
                have nestedEq : (callOperations fuel).callsMany rules holes (first :: rest) =
                    (callOperations fuel).callsMany rules holes
                      (eraseOriginsList (first :: rest)) := by
                  simpa [callsMany] using ih.2 rules holes (first :: rest)
                have restLength := eraseOriginsList_length rest
                cases first with
                | atom head =>
                    simp [calls, callOperations, eraseOrigins, eraseOriginsList,
                      eraseOriginAtom, nestedEq, restLength]
                | list nested =>
                    simp [calls, callOperations, eraseOrigins, eraseOriginsList, nestedEq]
      · intro rules holes trees
        cases trees with
        | nil => simp [callsMany, callOperations, eraseOriginsList]
        | cons head tail =>
            have headEq : (callOperations fuel).calls rules holes head =
                (callOperations fuel).calls rules holes (eraseOrigins head) := by
              simpa [calls] using ih.1 rules holes head
            have tailEq : (callOperations fuel).callsMany rules holes tail =
                (callOperations fuel).callsMany rules holes (eraseOriginsList tail) := by
              simpa [callsMany] using ih.2 rules holes tail
            simp [callsMany, callOperations, eraseOriginsList, headEq, tailEq]

/-- If none of a tree's atoms name a formal, the formal-name environment does
    not affect static call extraction. The same fact is lifted over lists for
    the recursive call scanner. -/
theorem calls_ignore_absent_holes : ∀ fuel,
    (∀ rules holes tree, NoHoleOccurrence holes tree →
      calls fuel rules holes tree = calls fuel rules [] tree) ∧
    (∀ rules holes trees,
      (∀ tree, tree ∈ trees → NoHoleOccurrence holes tree) →
      callsMany fuel rules holes trees = callsMany fuel rules [] trees) := by
  intro fuel
  induction fuel with
  | zero =>
      constructor
      · intro rules holes tree _
        simp [calls, callOperations]
      · intro rules holes trees _
        simp [callsMany, callOperations]
  | succ fuel ih =>
      constructor
      · intro rules holes tree noHole
        cases tree with
        | atom atom =>
            have notFormal : atom.name ∉ holes := noHole atom (.here atom)
            simp [calls, callOperations, notFormal]
        | list items =>
            have childrenNoHole : ∀ child, child ∈ items →
                NoHoleOccurrence holes child := by
              intro child member atom occurs
              exact noHole atom (.inList member occurs)
            cases items with
            | nil => cases fuel <;> simp [calls, callOperations]
            | cons first rest =>
                have restCalls := ih.2 rules holes (first :: rest) (by
                  intro child member
                  exact childrenNoHole child member)
                have restCalls' : (callOperations fuel).callsMany rules holes
                    (first :: rest) = (callOperations fuel).callsMany rules []
                    (first :: rest) := by simpa [callsMany] using restCalls
                cases first with
                | atom head =>
                    have headNotFormal : head.name ∉ holes := by
                      intro member
                      exact noHole head (.inList (by simp) (.here head)) member
                    simp [calls, callOperations, headNotFormal, restCalls']
                | list nested =>
                    simp [calls, callOperations, restCalls']
      · intro rules holes trees noHole
        cases trees with
        | nil => simp [callsMany, callOperations]
        | cons head tail =>
            have headNoHole := noHole head (by simp)
            have tailNoHole : ∀ tree, tree ∈ tail → NoHoleOccurrence holes tree := by
              intro tree member
              exact noHole tree (List.mem_cons_of_mem head member)
            have headEq : (callOperations fuel).calls rules holes head =
                (callOperations fuel).calls rules [] head := by
              simpa [calls] using ih.1 rules holes head headNoHole
            have tailEq : (callOperations fuel).callsMany rules holes tail =
                (callOperations fuel).callsMany rules [] tail := by
              simpa [callsMany] using ih.2 rules holes tail tailNoHole
            simp [callsMany, callOperations, headEq, tailEq]

/-- Every successful copy of a recursively neutral tree yields a positional
    copy derivation, including nested lists and repeated hole substitutions. -/
theorem copyWithMacros_counterNeutralTree_copies (macros : List String)
    (value : Tree) (safe : CounterNeutralTree macros value) :
    ∀ (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
      (copied : Tree) (final : Nat),
      copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh value =
        some (copied, final) →
      CounterNeutralTreeCopies macros copyOrigin holes renames value copied := by
  refine CounterNeutralTree.rec
    (motive_1 := fun value _ => ∀ (fuel copyOrigin fresh : Nat) (holes : Holes)
      (renames : Renames) (copied : Tree) (final : Nat),
      copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh value =
        some (copied, final) →
      CounterNeutralTreeCopies macros copyOrigin holes renames value copied)
    (motive_2 := fun trees _ => ∀ (fuel copyOrigin fresh : Nat) (holes : Holes)
      (renames : Renames) (copied : List Tree) (final : Nat),
      copyManyWithMacros macros (fuel + 1) copyOrigin holes renames fresh trees =
        some (copied, final) →
      CounterNeutralTreesCopies macros copyOrigin holes renames trees copied)
    ?_ ?_ ?_ ?_ safe
  · intro atom fuel copyOrigin fresh holes renames copied final accepted
    exact .atom atom copied (copyWithMacros_atom_has_provenance macros fuel copyOrigin
      fresh holes renames atom copied final accepted)
  · intro items headSafe children childrenIH fuel copyOrigin fresh holes renames
      copied final accepted
    cases fuel with
    | zero =>
        have accepted' : (operations macros 1).copy copyOrigin holes renames fresh
            (.list items) = some (copied, final) := by
          simpa [copyWithMacros] using accepted
        rw [copyNeutralList_uses_copyMany macros 0 copyOrigin holes renames fresh items
          headSafe] at accepted'
        cases items with
        | nil =>
            simp [copyManyWithMacros, operations] at accepted'
        | cons head tail => simp [copyManyWithMacros, operations] at accepted'
    | succ fuel =>
        have accepted' : (operations macros (fuel + 2)).copy copyOrigin holes renames fresh
            (.list items) = some (copied, final) := by
          simpa [copyWithMacros] using accepted
        rw [copyNeutralList_uses_copyMany macros (fuel + 1) copyOrigin holes renames fresh
          items headSafe] at accepted'
        cases copied with
        | atom atom => simp at accepted'
        | list copiedItems =>
            cases manyResult : (operations macros (fuel + 1)).copyMany copyOrigin holes
                renames fresh items with
            | none => simp [manyResult] at accepted'
            | some result =>
                rcases result with ⟨itemsOut, next⟩
                have pairEq : (itemsOut, next) = (copiedItems, final) := by
                  simpa [manyResult] using accepted'
                have itemsEq : itemsOut = copiedItems := congrArg Prod.fst pairEq
                have manyAccepted : copyManyWithMacros macros (fuel + 1) copyOrigin holes
                    renames fresh items = some (itemsOut, next) := by
                  change (operations macros (fuel + 1)).copyMany copyOrigin holes renames
                    fresh items = some (itemsOut, next)
                  exact manyResult
                have childrenCopies := childrenIH fuel copyOrigin fresh holes renames
                  itemsOut next manyAccepted
                have childrenCopies' : CounterNeutralTreesCopies macros copyOrigin holes
                    renames items copiedItems := by
                  rw [← itemsEq]
                  exact childrenCopies
                exact .list items copiedItems (.list items headSafe children) childrenCopies'
  · intro fuel copyOrigin fresh holes renames copied final accepted
    simp [copyManyWithMacros, operations] at accepted
    rcases accepted with ⟨rfl, rfl⟩
    exact .nil
  · intro head headSafe tail tailSafe headIH tailIH fuel copyOrigin fresh holes renames
      copied final accepted
    cases fuel with
    | zero => simp [copyManyWithMacros, operations] at accepted
    | succ fuel =>
        obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted, shape⟩ :=
          copyManyWithMacros_cons_parts_succ macros (fuel + 1) copyOrigin holes renames fresh
            head tail copied final accepted
        have headCopies := headIH fuel copyOrigin fresh holes renames copiedHead middle
          (by simpa [copyWithMacros] using headAccepted)
        have tailCopies := tailIH fuel copyOrigin middle holes renames copiedTail final
          (by simpa [copyManyWithMacros] using tailAccepted)
        rw [shape]
        exact .cons head copiedHead tail copiedTail headSafe headCopies tailCopies

/-- Fuel-free interface to the neutral copy relation. A successful copy at
    fuel zero is impossible, so every success reduces to the positive-fuel
    structural theorem above. This lets callers use the same provenance
    result for recursive body copies whose local fuel is an intermediate
    value chosen by a lambda/let/match dispatcher. -/
theorem copyWithMacros_counterNeutralTree_copies_any_fuel (macros : List String)
    (value : Tree) (safe : CounterNeutralTree macros value)
    (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (copied : Tree) (final : Nat)
    (accepted : copyWithMacros macros fuel copyOrigin holes renames fresh value =
      some (copied, final)) :
    CounterNeutralTreeCopies macros copyOrigin holes renames value copied := by
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      exact copyWithMacros_counterNeutralTree_copies macros value safe fuel
        copyOrigin fresh holes renames copied final accepted

theorem copyManyWithMacros_counterNeutralTrees_copies (macros : List String) :
    ∀ (source : List Tree) (safe : CounterNeutralTrees macros source),
      ∀ (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
        (copied : List Tree) (final : Nat),
        copyManyWithMacros macros (fuel + 1) copyOrigin holes renames fresh source =
          some (copied, final) →
        CounterNeutralTreesCopies macros copyOrigin holes renames source copied := by
  intro source safe
  refine CounterNeutralTrees.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun source _ =>
      ∀ (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
        (copied : List Tree) (final : Nat),
        copyManyWithMacros macros (fuel + 1) copyOrigin holes renames fresh source =
          some (copied, final) →
        CounterNeutralTreesCopies macros copyOrigin holes renames source copied)
    ?_ ?_ ?_ ?_ safe
  · intro value
    trivial
  · intro items headSafe children _childrenIH
    trivial
  · intro fuel copyOrigin fresh holes renames copied final accepted
    simp [copyManyWithMacros, operations] at accepted
    rcases accepted with ⟨rfl, rfl⟩
    exact .nil
  · intro head headSafe tail tailSafe _headIH tailIH fuel copyOrigin fresh holes renames
      copied final accepted
    cases fuel with
    | zero => simp [copyManyWithMacros, operations] at accepted
    | succ fuel =>
        obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted, shape⟩ :=
          copyManyWithMacros_cons_parts_succ macros (fuel + 1) copyOrigin holes renames fresh
            head tail copied final accepted
        have headCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros head
          headSafe (fuel + 1) copyOrigin fresh holes renames copiedHead middle
          (by simpa [copyWithMacros] using headAccepted)
        have tailCopies := tailIH fuel copyOrigin middle holes renames copiedTail final
          (by simpa [copyManyWithMacros] using tailAccepted)
        rw [shape]
        exact .cons head copiedHead tail copiedTail headSafe headCopies tailCopies

/-- A literal macro call at the template root also has a positional copy
    witness when its arguments follow the ordinary recursive-copy grammar.
    The dispatch branch writes the same owner marker as a literal atom copy;
    the argument derivation carries all nested substitutions. -/
theorem copyWithMacros_root_macro_call_shapePreserving
    (macros : List String) (fuel copyOrigin fresh : Nat) (holes : Holes)
    (head : Atom) (arguments : List Tree) (output : Tree) (final : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (argumentsSafe : CounterNeutralTrees macros arguments)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes [] fresh
      (.list (.atom head :: arguments)) = some (output, final)) :
    ShapePreservingTreeCopy copyOrigin holes []
      (.list (.atom head :: arguments)) output := by
  cases fuel with
  | zero => simp [copyWithMacros, operations, known, headNotHole] at accepted
  | succ fuel =>
      obtain ⟨copiedArguments, argumentsAccepted, outputEq⟩ :=
        copyWithMacros_root_macro_call_parts macros (fuel + 1) copyOrigin holes [] fresh final
          head arguments output known (by simp [headNotHole]) accepted
      have headProvenance : AtomCopyProvenance copyOrigin holes [] head
          (.atom {head with origin := some copyOrigin}) :=
        .templateAtom rfl headNotHole
      have argumentsCopies := copyManyWithMacros_counterNeutralTrees_copies macros arguments
        argumentsSafe fuel copyOrigin fresh holes [] copiedArguments final argumentsAccepted
      rw [outputEq]
      apply ShapePreservingTreeCopy.list
      exact ShapePreservingTreesCopy.cons
        (ShapePreservingTreeCopy.atom headProvenance)
        argumentsCopies.toShapePreserving

/-- A zero-parameter lambda preserves its wrapper exactly; only its body is
    recursively copied. The identity-atom constructor records the untouched
    lambda head and result annotation, while the neutral body proof supplies
    positional evidence for every nested expression. -/
theorem copyWithMacros_zero_parameter_lambda_shapePreserving
    (macros : List String) (fuel copyOrigin fresh : Nat) (holes : Holes)
    (head : Atom) (result body output : Tree) (final : Nat)
    (lambdaForm : head.name = "lambda")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (bodySafe : CounterNeutralTree macros body)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes [] fresh
      (.list [.atom head, .list [], result, body]) = some (output, final)) :
    ShapePreservingTreeCopy copyOrigin holes []
      (.list [.atom head, .list [], result, body]) output := by
  cases fuel with
  | zero => simp [copyWithMacros, operations, lambdaForm, notMacro, notHole] at accepted
  | succ fuel =>
      obtain ⟨copiedParameters, names, next, copiedBody, parameterCopy, bodyCopy,
        outputShape⟩ :=
        copyWithMacros_lambda_parts macros (fuel + 1) copyOrigin fresh final holes [] head []
          result body output [] lambdaForm notMacro notHole (by rfl) (by decide) accepted
      have parameterResult : copiedParameters = [] ∧ names = [] ∧ next = fresh := by
        simp [operations] at parameterCopy
        rcases parameterCopy with ⟨parametersEq, namesEq, nextEq⟩
        exact ⟨parametersEq.symm, namesEq.symm, nextEq.symm⟩
      have bodyAccepted : copyWithMacros macros (fuel + 1) copyOrigin holes [] fresh body =
          some (copiedBody, final) := by
        simpa [copyWithMacros, parameterResult.2.1, parameterResult.2.2] using bodyCopy
      have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros body
        bodySafe (fuel + 1) copyOrigin fresh holes [] copiedBody final bodyAccepted
      have bodyShape : ShapePreservingTreeCopy copyOrigin holes [] body copiedBody :=
        bodyCopies.toShapePreserving
      rw [outputShape, parameterResult.1]
      apply ShapePreservingTreeCopy.list
      exact ShapePreservingTreesCopy.cons
        ShapePreservingTreeCopy.unchangedAtom
        (ShapePreservingTreesCopy.cons
          (ShapePreservingTreeCopy.list ShapePreservingTreesCopy.nil)
          (ShapePreservingTreesCopy.cons
            (ShapePreservingTreeCopy.identity result)
            (ShapePreservingTreesCopy.cons bodyShape ShapePreservingTreesCopy.nil)))

/-- Extract both structural components from a successful lambda copy: binder
    parameters retain their positions and annotations, and a counter-neutral
    body has a positional copy derivation under the actual freshened names. -/
theorem copyWithMacros_lambda_parameter_body_shapes
    (macros : List String) (fuel copyOrigin fresh : Nat) (holes : Holes)
    (head : Atom) (parameters : List Tree) (result body output : Tree) (final : Nat)
    (originalNames : List String)
    (lambdaForm : head.name = "lambda")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree macros body)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes [] fresh
      (.list [.atom head, .list parameters, result, body]) = some (output, final)) :
    ∃ (copiedParameters : List Tree) (names : Renames) (next : Nat)
      (copiedBody : Tree),
      CopyParametersShape parameters copiedParameters ∧
      ShapePreservingParametersCopy copyOrigin holes parameters copiedParameters ∧
      CMacroCopy.RenameValuesHaveBinderForm names ∧
      ShapePreservingTreeCopy copyOrigin holes names body copiedBody ∧
      output = .list [.atom head, .list copiedParameters, result, copiedBody] := by
  obtain ⟨copiedParameters, names, next, copiedBody, parameterCopy, bodyCopy,
    outputShape⟩ :=
    copyWithMacros_lambda_parts macros fuel copyOrigin fresh final holes [] head parameters
      result body output originalNames lambdaForm notMacro notHole parameterNamesMatch
      parametersDistinct accepted
  have parameterShape := copyParameters_success_shape macros fuel holes [] fresh
    parameters copiedParameters names next parameterCopy
  have parameterCopies := copyParameters_success_shapePreserving macros copyOrigin fuel
    holes [] fresh parameters copiedParameters names next parameterCopy
  have emptyBinderForm : CMacroCopy.RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  have namesBinderForm := copyParametersWithMacros_success_preserves_binderForm macros fuel
    holes [] fresh parameters copiedParameters names next emptyBinderForm parameterCopy
  have bodyAccepted : copyWithMacros macros fuel copyOrigin holes names next body =
      some (copiedBody, final) := by
    simpa [copyWithMacros] using bodyCopy
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
    fuel copyOrigin next holes names copiedBody final bodyAccepted
  exact ⟨copiedParameters, names, next, copiedBody, parameterShape, parameterCopies,
    namesBinderForm, bodyCopies.toShapePreserving, outputShape⟩

/-- The copy derivation preserves list positions, even when two positions
    substitute equal argument trees. -/
theorem CounterNeutralTreesCopies.at_index
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : CounterNeutralTreesCopies macros copyOrigin holes renames source copied)
    (index : Nat) {sourceItem : Tree}
    (sourceFound : source.get? index = some sourceItem) :
    ∃ outputItem, copied.get? index = some outputItem ∧
      CounterNeutralTreeCopies macros copyOrigin holes renames sourceItem outputItem := by
  induction source generalizing copied index sourceItem with
  | nil =>
      cases copies with
      | nil => simp [List.get?] at sourceFound
  | cons sourceHead sourceTail ih =>
      cases copies with
      | cons _ copiedHead _ copiedTail headSafe headCopies tailCopies =>
          cases index with
          | zero =>
              simp [List.get?] at sourceFound
              subst sourceItem
              exact ⟨copiedHead, rfl, headCopies⟩
          | succ index =>
              simp [List.get?] at sourceFound
              obtain ⟨outputItem, outputFound, itemCopies⟩ :=
                ih (copied := copiedTail) (copies := tailCopies) index sourceFound
              exact ⟨outputItem, by simpa [List.get?] using outputFound, itemCopies⟩

theorem CounterNeutralTreesCopies.length_eq
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : CounterNeutralTreesCopies macros copyOrigin holes renames source copied) :
    source.length = copied.length := by
  induction source generalizing copied with
  | nil => cases copies <;> rfl
  | cons sourceHead sourceTail ih =>
      cases copies with
      | cons _ copiedHead _ copiedTail headSafe headCopies tailCopies =>
          simp [ih (copied := copiedTail) (copies := tailCopies)]

/-- Every static call in a recursively neutral copy is represented at its
    source template occurrence. This handles both nested calls and root
    heads: copied literal heads retain their signature, while hole heads use
    the same-arity candidate set. -/
theorem CounterNeutralTreeCopies.staticCall_lifts {rules : List (Nat × Tree)}
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {source copied : Tree}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes [] source copied) :
    ∀ target, StaticCall rules [] copied target →
      StaticCall rules (holes.map Prod.fst) source target := by
  refine CounterNeutralTreeCopies.rec
    (motive_1 := fun source copied _ => ∀ target, StaticCall rules [] copied target →
      StaticCall rules (holes.map Prod.fst) source target)
    (motive_2 := fun source copied _ => ∀ target,
      HasStaticCall rules [] copied target →
      HasStaticCall rules (holes.map Prod.fst) source target)
    ?_ ?_ ?_ ?_ copies
  · intro sourceAtom copied provenance target call
    have copiedIsList : ∃ items, copied = .list items := by
      cases call with
      | direct _ _ => exact ⟨_, rfl⟩
      | substitutedHead impossible _ => simp at impossible
      | substitutedExpression impossible _ => simp at impossible
      | nested _ _ => exact ⟨_, rfl⟩
    obtain ⟨argument, copiedEq, _renameMiss, holeHit⟩ :=
      provenance.inherited_of_list copiedIsList
    have holeKey : sourceAtom.name ∈ holes.map Prod.fst :=
      lookup_some_implies_mem_keys sourceAtom.name holes argument holeHit
    have argumentCall : StaticCall rules [] argument target := by
      simpa [copiedEq] using call
    exact .substitutedExpression holeKey argumentCall.target_mem_targetsOfAnyArity
  · intro items copiedItems safe children childrenIH target call
    cases call with
    | @direct outputHead arguments _ notHole targetMember =>
        cases children with
        | cons sourceHead copiedHead sourceTail copiedTail headSafe headCopies tailCopies =>
            have targetMember' : target ∈
                targetsOfSignature outputHead.name sourceTail.length 0 rules := by
              simpa [tailCopies.length_eq] using targetMember
            cases headCopies with
            | atom _ _ provenance =>
                have arityMember : target ∈
                    targetsOfArity sourceTail.length 0 rules :=
                  targetsOfSignature_subset_targetsOfArity outputHead.name
                    sourceTail.length 0 rules target targetMember'
                exact provenance.root_call_lifts rfl arityMember targetMember'
    | substitutedHead headInHoles _ => simp at headInHoles
    | @nested _ child _ member inner =>
        have childSourceCall := childrenIH target ⟨_, member, inner⟩
        obtain ⟨sourceChild, sourceMember, sourceCall⟩ := childSourceCall
        exact StaticCall.nested sourceMember sourceCall
  · intro target call
    obtain ⟨child, member, childCall⟩ := call
    simp at member
  · intro sourceHead copiedHead sourceTail copiedTail headSafe headCopies tailCopies
      headIH tailIH target call
    obtain ⟨copiedChild, member, childCall⟩ := call
    have member' : copiedChild = copiedHead ∨ copiedChild ∈ copiedTail := by
      simpa [List.mem_cons] using member
    cases member' with
    | inl same =>
        subst copiedChild
        exact ⟨sourceHead, by simp, headIH target childCall⟩
    | inr inTail =>
        obtain ⟨sourceChild, sourceMember, sourceCall⟩ :=
          tailIH target ⟨copiedChild, inTail, childCall⟩
        exact ⟨sourceChild, List.mem_cons_of_mem _ sourceMember, sourceCall⟩

/-- Static-call recovery for neutral recursive copies under a nonempty lexical
    rename environment. This is the form needed for recursive bodies copied
    below lambda/let binders. The only extra premise rules out a renamed head
    being mistaken for a macro call. -/
theorem CounterNeutralTreeCopies.staticCall_lifts_avoiding_renamed
    {rules : List (Nat × Tree)} {macros : List String} {copyOrigin : Nat}
    {holes : Holes} {renames : Renames} {source copied : Tree}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes renames source copied)
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = []) :
    ∀ target, StaticCall rules [] copied target →
      StaticCall rules (holes.map Prod.fst) source target := by
  refine CounterNeutralTreeCopies.rec
    (motive_1 := fun source copied _ => ∀ target, StaticCall rules [] copied target →
      StaticCall rules (holes.map Prod.fst) source target)
    (motive_2 := fun source copied _ => ∀ target, HasStaticCall rules [] copied target →
      HasStaticCall rules (holes.map Prod.fst) source target)
    ?_ ?_ ?_ ?_ copies
  · intro sourceAtom copied provenance target call
    have copiedIsList : ∃ items, copied = .list items := by
      cases call with
      | direct _ _ => exact ⟨_, rfl⟩
      | substitutedHead impossible _ => simp at impossible
      | substitutedExpression impossible _ => simp at impossible
      | nested _ _ => exact ⟨_, rfl⟩
    obtain ⟨argument, copiedEq, _renameMiss, holeHit⟩ :=
      provenance.inherited_of_list copiedIsList
    have holeKey : sourceAtom.name ∈ holes.map Prod.fst :=
      lookup_some_implies_mem_keys sourceAtom.name holes argument holeHit
    have argumentCall : StaticCall rules [] argument target := by
      simpa [copiedEq] using call
    exact .substitutedExpression holeKey argumentCall.target_mem_targetsOfAnyArity
  · intro items copiedItems safe children childrenIH target call
    cases call with
    | @direct outputHead arguments _ notHole targetMember =>
        cases children with
        | cons sourceHead copiedHead sourceTail copiedTail headSafe headCopies tailCopies =>
            have targetMember' : target ∈
                targetsOfSignature outputHead.name sourceTail.length 0 rules := by
              simpa [tailCopies.length_eq] using targetMember
            cases headCopies with
            | atom _ _ provenance =>
                have arityMember : target ∈
                    targetsOfArity sourceTail.length 0 rules :=
                  targetsOfSignature_subset_targetsOfArity outputHead.name
                    sourceTail.length 0 rules target targetMember'
                exact provenance.root_call_lifts_avoiding_renamed rfl
                  arityMember targetMember' (fun replacement found arity =>
                    noRenamedCandidates _ replacement found arity)
    | substitutedHead headInHoles _ => simp at headInHoles
    | @nested _ child _ member inner =>
        have childSourceCall := childrenIH target ⟨_, member, inner⟩
        obtain ⟨sourceChild, sourceMember, sourceCall⟩ := childSourceCall
        exact StaticCall.nested sourceMember sourceCall
  · intro target call
    obtain ⟨child, member, childCall⟩ := call
    simp at member
  · intro sourceHead copiedHead sourceTail copiedTail headSafe headCopies tailCopies
      headIH tailIH target call
    obtain ⟨copiedChild, member, childCall⟩ := call
    have member' : copiedChild = copiedHead ∨ copiedChild ∈ copiedTail := by
      simpa [List.mem_cons] using member
    cases member' with
    | inl same =>
        subst copiedChild
        exact ⟨sourceHead, by simp, headIH target childCall⟩
    | inr inTail =>
        obtain ⟨sourceChild, sourceMember, sourceCall⟩ :=
          tailIH target ⟨copiedChild, inTail, childCall⟩
        exact ⟨sourceChild, List.mem_cons_of_mem _ sourceMember, sourceCall⟩

theorem copyWithMacros_macro_call_atom_arguments_origins_valid (macros : List String)
    (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree)) (holes : Holes)
    (renames : Renames) (head : Atom) (arguments : List Tree)
    (copied : Tree) (final : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (allAtoms : ∀ tree, tree ∈ arguments → ∃ atom, tree = .atom atom)
    (argumentsValid : ∀ atom, .atom atom ∈ arguments → AtomOriginValid rules atom)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list (.atom head :: arguments)) = some (copied, final)) :
    TreeOriginsValid rules copied := by
  have headNotSubstituted : (lookup head.name holes).isNone = true := by
    simp [headNotHole]
  obtain ⟨copiedArguments, argumentsAccepted, copiedShape⟩ :=
    copyWithMacros_root_macro_call_parts macros fuel copyOrigin holes renames fresh final
      head arguments copied known headNotSubstituted accepted
  have copiedArgumentsValid := copyMany_atom_list_success_origins_valid_any_fuel macros fuel
    copyOrigin fresh rules holes renames arguments copiedArguments final allAtoms
    argumentsValid holesValid copyOriginValid argumentsAccepted
  have generatedHeadValid : TreeOriginsValid rules
      (.atom {head with origin := some copyOrigin}) := by
    intro atom occurs
    cases occurs with
    | here =>
        exact AtomOriginValid.of_origin_some rules {head with origin := some copyOrigin}
          copyOrigin rfl copyOriginValid
  have outputListValid := TreeListOriginsValid.cons generatedHeadValid copiedArgumentsValid
  rw [copiedShape]
  exact outputListValid.list

theorem copyWithMacros_macro_call_origins_valid (macros : List String)
    (fuel copyOrigin fresh : Nat) (rules : List (Nat × Tree)) (holes : Holes)
    (renames : Renames) (head : Atom) (arguments : List Tree)
    (copied : Tree) (final : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (holesValid : HolesOriginsValid rules holes)
    (copyOriginValid : RuleOwnerValid rules copyOrigin)
    (argumentsCopyValid : ∀ copiedArguments,
      copyManyWithMacros macros fuel copyOrigin holes renames fresh arguments =
        some (copiedArguments, final) → TreeListOriginsValid rules copiedArguments)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list (.atom head :: arguments)) = some (copied, final)) :
    TreeOriginsValid rules copied := by
  have headNotSubstituted : (lookup head.name holes).isNone = true := by
    simp [headNotHole]
  obtain ⟨copiedArguments, argumentsAccepted, copiedShape⟩ :=
    copyWithMacros_root_macro_call_parts macros fuel copyOrigin holes renames fresh final
      head arguments copied known headNotSubstituted accepted
  have copiedArgumentsValid := argumentsCopyValid copiedArguments argumentsAccepted
  have generatedHeadValid : TreeOriginsValid rules
      (.atom {head with origin := some copyOrigin}) := by
    intro atom occurs
    cases occurs with
    | here =>
        exact AtomOriginValid.of_origin_some rules {head with origin := some copyOrigin}
          copyOrigin rfl copyOriginValid
  have outputListValid := TreeListOriginsValid.cons generatedHeadValid copiedArgumentsValid
  rw [copiedShape]
  exact outputListValid.list

theorem AtomListCopies.origin_of_mem {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied) {tree : Tree}
    (member : tree ∈ copied) :
    ∃ head, .atom head ∈ source ∧
      AtomCopyProvenance copyOrigin holes renames head tree := by
  induction copies with
  | nil => simp at member
  | @cons head copiedHead tail copiedTail headProvenance tailProvenance ih =>
      simp only [List.mem_cons] at member
      rcases member with same | inTail
      · subst tree
        exact ⟨head, by simp, headProvenance⟩
      · obtain ⟨sourceHead, sourceMember, sourceProvenance⟩ := ih inTail
        exact ⟨sourceHead, List.mem_cons_of_mem _ sourceMember, sourceProvenance⟩

/-- The atom-list copy relation preserves positions. This is stronger than
membership-based provenance: repeated hole occurrences remain distinct list
positions even when they substitute the same argument tree. -/
theorem AtomListCopies.provenance_at_index {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (index : Nat) {tree : Tree} (found : copied.get? index = some tree) :
    ∃ head, source.get? index = some (.atom head) ∧
      AtomCopyProvenance copyOrigin holes renames head tree := by
  induction copies generalizing index tree with
  | nil => simp [List.get?] at found
  | @cons head copiedHead tail copiedTail headProvenance tailProvenance ih =>
      cases index with
      | zero =>
          simp [List.get?] at found
          subst tree
          exact ⟨head, rfl, headProvenance⟩
      | succ index =>
          simp [List.get?] at found
          obtain ⟨sourceHead, sourceFound, sourceProvenance⟩ := ih index found
          exact ⟨sourceHead, by simpa [List.get?] using sourceFound, sourceProvenance⟩

theorem copyMany_atom_list_success_provenance_at_index (macros : List String)
    (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied : List Tree) (final index : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final))
    {tree : Tree} (found : copied.get? index = some tree) :
    ∃ atom, source.get? index = some (.atom atom) ∧
      AtomCopyProvenance copyOrigin holes renames atom tree := by
  exact (copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted).provenance_at_index index found

theorem AtomListCopies.inherited_static_call_at_index {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied : List Tree} (copies : AtomListCopies copyOrigin holes renames source copied)
    (index target : Nat) {redex : Tree} (found : copied.get? index = some redex)
    (call : StaticCall rules [] redex target) :
    ∃ holeHead argument, source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target := by
  obtain ⟨holeHead, sourceFound, provenance⟩ := copies.provenance_at_index index found
  cases provenance with
  | renamed replacement renameFound =>
      cases call with
      | substitutedExpression impossible _ => simp at impossible
  | inherited _ renameMiss holeHit =>
      exact ⟨holeHead, redex, sourceFound, renameMiss, holeHit, call⟩
  | templateAtom renameMiss holeMiss =>
      cases call with
      | substitutedExpression impossible _ => simp at impossible

theorem AtomListCopies.inherited_static_call {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target := by
  obtain ⟨tree, member, treeCall⟩ := call
  obtain ⟨head, sourceMember, provenance⟩ := copies.origin_of_mem member
  cases provenance with
  | renamed replacement lookupFound =>
      cases treeCall with
      | substitutedExpression impossible _ => simp at impossible
  | inherited _ renameMiss holeHit =>
      exact ⟨head, tree, sourceMember, renameMiss, holeHit, treeCall⟩
  | templateAtom renameMiss holeMiss =>
      cases treeCall with
      | substitutedExpression impossible _ => simp at impossible

/-- A call copied out of a matched argument is also a static call at the
    template's hole atom. The conservative whole-expression-hole candidate
    set covers calls of every arity and preserves duplicate occurrences. -/
theorem AtomListCopies.inherited_static_call_in_template {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧
      lookup holeHead.name holes = some argument ∧
      StaticCall rules (holes.map Prod.fst) (.atom holeHead) target := by
  obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, argumentCall⟩ :=
    copies.inherited_static_call call
  have holeKey : holeHead.name ∈ holes.map Prod.fst :=
    lookup_some_implies_mem_keys holeHead.name holes argument holeHit
  exact ⟨holeHead, argument, sourceMember, renameMiss, holeHit,
    .substitutedExpression holeKey argumentCall.target_mem_targetsOfAnyArity⟩

/-- A root macro call over an atom-list copy also has a source-template call
    candidate. Literal heads retain their signature; hole heads range over
    every target of the copied arity. Freshly renamed binders cannot be macro
    heads under the explicit no-collision premise. -/
theorem AtomListCopies.root_static_call_in_template {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [])
    (call : StaticCall rules [] (.list copied) target) :
    StaticCall rules (holes.map Prod.fst) (.list source) target := by
  cases call with
  | @direct outputHead outputArguments _ _ targetMember =>
      cases copies with
      | @cons sourceHead _ tail _ provenance tailCopies =>
          cases provenance with
          | renamed replacement renameFound =>
              have noCandidate := noRenamedCandidates sourceHead replacement renameFound
                tail.length
              have member : target ∈
                  targetsOfSignature replacement.name tail.length 0 rules := by
                simpa [tailCopies.length_eq] using targetMember
              rw [noCandidate] at member
              simp at member
          | inherited _ renameMiss holeHit =>
              have candidate : target ∈ targetsOfArity tail.length 0 rules :=
                targetsOfSignature_subset_targetsOfArity outputHead.name
                  tail.length 0 rules target (by
                    simpa [tailCopies.length_eq] using targetMember)
              apply StaticCall.substitutedHead
              · exact lookup_some_implies_mem_keys sourceHead.name holes _ holeHit
              · exact candidate
          | templateAtom renameMiss holeMiss =>
              have sourceNotHole : sourceHead.name ∉ holes.map Prod.fst := by
                intro member
                have found := lookup_isSome_of_mem_keys sourceHead.name holes member
                simp [holeMiss] at found
              apply StaticCall.direct
              · exact sourceNotHole
              · simpa [tailCopies.length_eq] using targetMember
  | substitutedHead impossible _ => simp at impossible
  | nested member inner =>
      have inherited : HasStaticCall rules [] copied target := ⟨_, member, inner⟩
      obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, sourceCall⟩ :=
        copies.inherited_static_call_in_template inherited
      exact StaticCall.nested sourceMember sourceCall

/-- Lift a recovered hole occurrence to its complete parsed template and
    obtain the checked dependency edge and rank decrease. This covers copied
    argument lists with arbitrary hole duplication. -/
theorem AtomListCopies.inherited_call_graph_edge {copyOrigin graphFuel index owner : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {copied sourceItems : List Tree} {template rule : Tree}
    {target : Nat} {tail : List (Nat × Tree)} {edges : List Edge}
    {ranks dependencies : List Nat}
    (copies : AtomListCopies copyOrigin holes renames sourceItems copied)
    (call : HasStaticCall rules [] copied target)
    (sourceTemplate : TreeSubtree (.list sourceItems) template)
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ holeHead argument, .atom holeHead ∈ sourceItems ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, sourceCall⟩ :=
    copies.inherited_static_call_in_template call
  have atomSubtree : TreeSubtree (.atom holeHead) template :=
    (TreeSubtree.child (TreeSubtree.refl (.atom holeHead))
      (.listMember (.atom holeHead) sourceItems sourceMember)).trans sourceTemplate
  have templateCall : StaticCall rules (holes.map Prod.fst) template target :=
    atomSubtree.liftStaticCall sourceCall
  have edge := graphRows_static_call_edge graphFuel rules index owner rule tail
    (holes.map Prod.fst) template target edges parsed dependencyCheck templateCall graphAccepted
  exact ⟨holeHead, argument, sourceMember, renameMiss, holeHit, edge,
    checkRanks_decreases ranksAccepted edge⟩

theorem AtomListCopies.mem_of_hole {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (head : Atom) (argument : Tree) (sourceMember : .atom head ∈ source)
    (renameMiss : lookup head.name renames = none)
    (holeHit : lookup head.name holes = some argument) : argument ∈ copied := by
  induction copies with
  | nil => simp at sourceMember
  | @cons copiedHead copiedArgument tail copiedTail headProvenance tailProvenance ih =>
      simp only [List.mem_cons] at sourceMember
      rcases sourceMember with same | inTail
      · have headEq : copiedHead = head := (Tree.atom.inj same).symm
        subst copiedHead
        cases headProvenance with
        | renamed replacement found => simp [renameMiss] at found
        | inherited _ renameMiss' holeHit' =>
            have argumentEq : copiedArgument = argument :=
              Option.some.inj (holeHit'.symm.trans holeHit)
            rw [argumentEq]
            simp
        | templateAtom renameMiss' holeMiss => simp [holeHit] at holeMiss
      · exact List.mem_cons_of_mem _ (ih inTail)

theorem AtomListCopies.static_calls_iff {copyOrigin : Nat} {rules : List (Nat × Tree)}
    {holes : Holes} {renames : Renames} {source copied : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied) :
    HasStaticCall rules [] copied target ↔
      ∃ head argument, .atom head ∈ source ∧
        lookup head.name renames = none ∧ lookup head.name holes = some argument ∧
        StaticCall rules [] argument target := by
  constructor
  · exact copies.inherited_static_call
  · rintro ⟨head, argument, sourceMember, renameMiss, holeHit, argumentCall⟩
    exact ⟨argument, copies.mem_of_hole head argument sourceMember renameMiss holeHit,
      argumentCall⟩

theorem copyMany_atom_list_success_inherited_static_call (macros : List String)
    (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final)) (rules : List (Nat × Tree)) (target : Nat)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target := by
  have copies := copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted
  exact copies.inherited_static_call call

theorem copyMany_atom_list_success_static_calls_iff (macros : List String)
    (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final)) (rules : List (Nat × Tree)) (target : Nat) :
    HasStaticCall rules [] copied target ↔
      ∃ head argument, .atom head ∈ source ∧
        lookup head.name renames = none ∧ lookup head.name holes = some argument ∧
        StaticCall rules [] argument target := by
  have copies := copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted
  exact copies.static_calls_iff

theorem copyMany_atom_list_success_inherited_static_call_at_index (macros : List String)
    (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    {rules : List (Nat × Tree)}
    (source copied : List Tree) (final index target : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final))
    {redex : Tree} (found : copied.get? index = some redex)
    (call : StaticCall rules [] redex target) :
    ∃ holeHead argument, source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target := by
  exact (copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted).inherited_static_call_at_index index target found call

theorem holeEntries_lookup_mem_arguments (parameters arguments : List Tree)
    (holes : Holes) (matched : holeEntries parameters arguments = some holes)
    (name : String) (argument : Tree)
    (found : lookup name holes = some argument) : argument ∈ arguments := by
  induction parameters generalizing arguments holes with
  | nil =>
      cases arguments with
      | nil =>
          simp [holeEntries] at matched
          subst holes
          simp [lookup] at found
      | cons arg tail => simp [holeEntries] at matched
  | cons parameter tail ih =>
      cases parameter with
      | list items => cases arguments <;> simp [holeEntries] at matched
      | atom parameter =>
          cases arguments with
          | nil => simp [holeEntries] at matched
          | cons arg args =>
              cases rest : holeEntries tail args with
              | none => simp [holeEntries, rest] at matched
              | some restHoles =>
                  have holesEq : (parameter.name, arg) :: restHoles = holes := by
                    simpa [holeEntries, rest] using matched
                  subst holes
                  by_cases same : name = parameter.name
                  · have valueEq : arg = argument := by
                      simpa [lookup, same] using found
                    subst argument
                    simp
                  · have tailFound : lookup name restHoles = some argument := by
                      simpa [lookup, same] using found
                    exact List.mem_cons_of_mem arg (ih args restHoles rest tailFound)

theorem list_get?_some_of_mem {α : Type} {values : List α} {value : α}
    (member : value ∈ values) : ∃ index, values.get? index = some value := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      rcases member with same | inTail
      · subst value
        exact ⟨0, rfl⟩
      · obtain ⟨index, found⟩ := ih inTail
        exact ⟨index + 1, by simpa using found⟩

theorem holeEntries_lookup_get_argument_index (parameters arguments : List Tree)
    (holes : Holes) (matched : holeEntries parameters arguments = some holes)
    (name : String) (argument : Tree)
    (found : lookup name holes = some argument) :
    ∃ index, arguments.get? index = some argument := by
  exact list_get?_some_of_mem
    (holeEntries_lookup_mem_arguments parameters arguments holes matched name argument found)

theorem AtomListCopies.inherited_call_mem_matched_arguments {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied parameterTrees arguments : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (call : HasStaticCall rules [] copied target)
    (holesMatched : holeEntries parameterTrees arguments = some holes) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target ∧ argument ∈ arguments := by
  obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, argumentCall⟩ :=
    copies.inherited_static_call call
  exact ⟨holeHead, argument, sourceMember, renameMiss, holeHit, argumentCall,
    holeEntries_lookup_mem_arguments parameterTrees arguments holes holesMatched
      holeHead.name argument holeHit⟩

theorem AtomListCopies.inherited_call_static_in_parent_input {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied parameterTrees arguments : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (call : HasStaticCall rules [] copied target)
    (holesMatched : holeEntries parameterTrees arguments = some holes)
    (inputHead : Atom) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target ∧
      StaticCall rules [] (.list (.atom inputHead :: arguments)) target := by
  obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, argumentCall,
      argumentMember⟩ :=
    copies.inherited_call_mem_matched_arguments call holesMatched
  have inputCall : StaticCall rules [] (.list (.atom inputHead :: arguments)) target :=
    StaticCall.nested (List.mem_cons_of_mem _ argumentMember) argumentCall
  exact ⟨holeHead, argument, sourceMember, renameMiss, holeHit, argumentCall, inputCall⟩

theorem copyMany_atom_list_success_inherited_call_static_in_parent_input
    (macros : List String) (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied parameterTrees arguments : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final))
    (holesMatched : holeEntries parameterTrees arguments = some holes)
    (rules : List (Nat × Tree)) (target : Nat) (inputHead : Atom)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target ∧
      StaticCall rules [] (.list (.atom inputHead :: arguments)) target := by
  have copies := copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted
  exact copies.inherited_call_static_in_parent_input call holesMatched inputHead

inductive RootStaticCall (rules : List (Nat × Tree)) (holes : List String) :
    Tree → Nat → Prop where
  | direct {head : Atom} {arguments : List Tree} {target : Nat} :
      head.name ∉ holes → target ∈ targetsOfSignature head.name arguments.length 0 rules →
      RootStaticCall rules holes (.list (.atom head :: arguments)) target
  | substitutedHead {head : Atom} {arguments : List Tree} {target : Nat} :
      head.name ∈ holes → target ∈ targetsOfArity arguments.length 0 rules →
      RootStaticCall rules holes (.list (.atom head :: arguments)) target
  | substitutedExpression {head : Atom} {target : Nat} :
      head.name ∈ holes → target ∈ targetsOfAnyArity 0 rules →
      RootStaticCall rules holes (.atom head) target

/- A copied template can create a call at its boundary when its entire result
   is a literal atom and an enclosing list supplies the call arguments. The
   executable `calls` extractor cannot see that enclosing list while checking
   the template, so `graphRows` records these as latent root-output targets. -/
inductive TemplateOutputCall (rules : List (Nat × Tree)) (holes : List String) :
    Tree → Nat → Prop where
  | static {tree : Tree} {target : Nat} :
      StaticCall rules holes tree target → TemplateOutputCall rules holes tree target
  | literalAtom {head : Atom} {target : Nat} :
      head.name ∉ holes → target ∈ targetsOfName head.name 0 rules →
      TemplateOutputCall rules holes (.atom head) target

theorem TemplateOutputCall.graphRows_edge
    (fuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (target : Nat) (edges : List Edge)
    (parsed : parameters rule = some (holes, template))
    (dependencyCheck : calls fuel rules holes template = some dependencies)
    (graphAccepted : graphRows fuel rules index ((owner, rule) :: tail) = some edges)
    (outputCall : TemplateOutputCall rules holes template target) :
    (target, index) ∈ edges := by
  cases outputCall with
  | static staticCall =>
      exact graphRows_static_call_edge fuel rules index owner rule tail holes template
        target edges parsed dependencyCheck staticCall graphAccepted
  | literalAtom notHole member =>
      exact graphRows_root_literal_atom_edge fuel rules index owner rule tail holes
        (.atom _) _ target edges parsed rfl notHole member graphAccepted

theorem TemplateOutputCall.rank_decreases
    (fuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (target : Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters rule = some (holes, template))
    (dependencyCheck : calls fuel rules holes template = some dependencies)
    (graphAccepted : graphRows fuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true)
    (outputCall : TemplateOutputCall rules holes template target) :
    (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  have edge := outputCall.graphRows_edge fuel rules index owner rule tail holes template
    target edges parsed dependencyCheck graphAccepted
  exact ⟨edge, checkRanks_decreases ranksAccepted edge⟩

theorem RootStaticCall.toStaticCall {rules : List (Nat × Tree)} {holes : List String}
    {root : Tree} {target : Nat} (call : RootStaticCall rules holes root target) :
    StaticCall rules holes root target := by
  cases call with
  | direct notHole targetMember => exact .direct notHole targetMember
  | substitutedHead isHole targetMember => exact .substitutedHead isHole targetMember
  | substitutedExpression isHole targetMember =>
      exact .substitutedExpression isHole targetMember

theorem rootStaticCall_subtree_graphRows_edge (fuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template root : Tree) (target : Nat) (edges : List Edge)
    (rootCall : RootStaticCall rules holes root target)
    (subtree : TreeSubtree root template)
    (parsed : parameters rule = some (holes, template))
    (dependenciesChecked : calls fuel rules holes template = some dependencies)
    (graphAccepted : graphRows fuel rules index ((owner, rule) :: tail) = some edges) :
    (target, index) ∈ edges :=
  graphRows_static_call_edge fuel rules index owner rule tail holes template target edges
    parsed dependenciesChecked (subtree.liftStaticCall rootCall.toStaticCall) graphAccepted

theorem staticCall_decompose_subtree {rules : List (Nat × Tree)} {holes : List String}
    {tree : Tree} {target : Nat} (call : StaticCall rules holes tree target) :
    ∃ root, RootStaticCall rules holes root target ∧ TreeSubtree root tree := by
  induction call with
  | direct notHole found =>
      exact ⟨_, .direct notHole found, .refl _⟩
  | substitutedHead isHole found =>
      exact ⟨_, .substitutedHead isHole found, .refl _⟩
  | substitutedExpression isHole found =>
      exact ⟨_, .substitutedExpression isHole found, .refl _⟩
  | @nested items child target member inner ih =>
      obtain ⟨root, rootCall, subtree⟩ := ih
      exact ⟨root, rootCall, .child subtree (.listMember child items member)⟩

/-- Any static call anywhere in a parsed rule template contributes its target
    as an outgoing graph edge. `staticCall_decompose_subtree` removes the
    need for callers to supply a hand-written path for lists, lambda/let/match
    forms, or other nested syntax. -/
theorem staticCall_template_graphRows_edge (fuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (target : Nat) (edges : List Edge)
    (call : StaticCall rules holes template target)
    (parsed : parameters rule = some (holes, template))
    (dependenciesChecked : calls fuel rules holes template = some dependencies)
    (graphAccepted : graphRows fuel rules index ((owner, rule) :: tail) = some edges) :
    (target, index) ∈ edges := by
  obtain ⟨root, rootCall, subtree⟩ := staticCall_decompose_subtree call
  exact rootStaticCall_subtree_graphRows_edge fuel rules index owner rule tail holes
    template root target edges rootCall subtree parsed dependenciesChecked graphAccepted

theorem AtomListCopies.inherited_call_is_strict_subtree_of_parent_input
    {copyOrigin : Nat} {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied parameterTrees arguments : List Tree} {target : Nat}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (call : HasStaticCall rules [] copied target)
    (holesMatched : holeEntries parameterTrees arguments = some holes)
    (inputHead : Atom) :
    ∃ holeHead argument redex, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      RootStaticCall rules [] redex target ∧
      treeNodeCount redex < treeNodeCount (.list (.atom inputHead :: arguments)) := by
  obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, argumentCall,
      argumentMember⟩ :=
    copies.inherited_call_mem_matched_arguments call holesMatched
  obtain ⟨redex, rootCall, subtree⟩ := staticCall_decompose_subtree argumentCall
  have argumentBound := subtree.nodeCount_le
  have argumentChild : TreeChild argument (.list (.atom inputHead :: arguments)) :=
    .listMember argument (.atom inputHead :: arguments) (List.mem_cons_of_mem _ argumentMember)
  have strictParent :=
    treeChild_nodeCount_decreases argumentChild
  exact ⟨holeHead, argument, redex, sourceMember, renameMiss, holeHit, rootCall,
    Nat.lt_of_le_of_lt argumentBound strictParent⟩

theorem AtomListCopies.inherited_call_at_index_is_strict_subtree_of_parent_input
    {copyOrigin : Nat} {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied parameterTrees arguments : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (index target : Nat) {callTree : Tree}
    (found : copied.get? index = some callTree)
    (call : StaticCall rules [] callTree target)
    (holesMatched : holeEntries parameterTrees arguments = some holes)
    (inputHead : Atom) :
    ∃ holeHead argument redex, source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      RootStaticCall rules [] redex target ∧
      treeNodeCount redex < treeNodeCount (.list (.atom inputHead :: arguments)) := by
  obtain ⟨holeHead, argument, sourceFound, renameMiss, holeHit, argumentCall⟩ :=
    copies.inherited_static_call_at_index index target found call
  have argumentMember := holeEntries_lookup_mem_arguments parameterTrees arguments holes
    holesMatched holeHead.name argument holeHit
  obtain ⟨redex, rootCall, subtree⟩ := staticCall_decompose_subtree argumentCall
  have argumentBound := subtree.nodeCount_le
  have argumentChild : TreeChild argument (.list (.atom inputHead :: arguments)) :=
    .listMember argument (.atom inputHead :: arguments)
      (List.mem_cons_of_mem _ argumentMember)
  have strictParent := treeChild_nodeCount_decreases argumentChild
  exact ⟨holeHead, argument, redex, sourceFound, renameMiss, holeHit, rootCall,
    Nat.lt_of_le_of_lt argumentBound strictParent⟩

theorem copyMany_atom_list_success_inherited_call_strict_subtree
    (macros : List String) (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied parameterTrees arguments : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final))
    (holesMatched : holeEntries parameterTrees arguments = some holes)
    (rules : List (Nat × Tree)) (target : Nat) (inputHead : Atom)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument redex, .atom holeHead ∈ source ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      RootStaticCall rules [] redex target ∧
      treeNodeCount redex < treeNodeCount (.list (.atom inputHead :: arguments)) := by
  have copies := copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted
  exact copies.inherited_call_is_strict_subtree_of_parent_input call holesMatched inputHead

theorem copyMany_atom_list_success_inherited_call_at_index_strict_subtree
    (macros : List String) (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    {rules : List (Nat × Tree)} (source copied parameterTrees arguments : List Tree)
    (final index target : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final))
    (holesMatched : holeEntries parameterTrees arguments = some holes) (inputHead : Atom)
    {callTree : Tree} (found : copied.get? index = some callTree)
    (call : StaticCall rules [] callTree target) :
    ∃ holeHead argument redex, source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      RootStaticCall rules [] redex target ∧
      treeNodeCount redex < treeNodeCount (.list (.atom inputHead :: arguments)) := by
  have copies := copyMany_atom_list_success_has_provenance macros copyOrigin fresh holes renames
    source copied final allAtoms accepted
  exact copies.inherited_call_at_index_is_strict_subtree_of_parent_input index target
    found call holesMatched inputHead

theorem copyMany_atom_list_success_child_step_inherited_at_index
    (macros : List String) (copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    {rules : List (Nat × Tree)} (source copied parameterTrees arguments : List Tree)
    (final index childOrigin childFuel childFresh childFinal : Nat)
    (childRule childOutput : Tree)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes renames
      fresh source = some (copied, final))
    (holesMatched : holeEntries parameterTrees arguments = some holes) (inputHead : Atom)
    {callTree : Tree} (found : copied.get? index = some callTree)
    (childStepAccepted : NLisp.ExpansionCertificate.checkStep rules childOrigin childFuel
      childFresh childFinal childRule callTree childOutput = true) :
    ∃ holeHead argument redex target, source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      RootStaticCall rules [] redex target ∧
      treeNodeCount redex < treeNodeCount (.list (.atom inputHead :: arguments)) := by
  obtain ⟨childHoles, childTemplate, target, _member, _matched, _copied, childCall⟩ :=
    certified_macroStep_has_static_call rules childOrigin childFuel childFresh childFinal
      childRule callTree childOutput childStepAccepted
  obtain ⟨holeHead, argument, redex, sourceFound, renameMiss, holeHit, rootCall, smaller⟩ :=
    copyMany_atom_list_success_inherited_call_at_index_strict_subtree macros copyOrigin fresh
      holes renames source copied parameterTrees arguments final index target allAtoms accepted
      holesMatched inputHead found childCall
  exact ⟨holeHead, argument, redex, target, sourceFound, renameMiss, holeHit, rootCall, smaller⟩

inductive RunResult where
  | completed (tree : Tree) (fresh : Nat)
  | fuelExhausted (tree : Tree) (fresh : Nat)
  | failed (tree : Tree) (fresh : Nat)
  deriving Repr

inductive StepResult where
  | progressed (tree : Tree) (fresh : Nat)
  | noRedex
  | failed
  deriving Inhabited

def ruleOrigin (rule : Nat × Tree) : Nat := rule.1

def tryRootWithMacros (macros : List String) (rules : List (Nat × Tree))
    (fuel fresh : Nat) (input : Tree) : StepResult :=
  match rules with
  | [] => .noRedex
  | (origin, rule) :: tail =>
      match matchRule rule input with
      | some (holes, template) =>
          match copyWithMacros macros fuel origin holes [] fresh template with
          | some (output, final) => .progressed output final
          | none => .failed
      | none => tryRootWithMacros macros tail fuel fresh input

def tryRoot (rules : List (Nat × Tree)) (fuel fresh : Nat) (input : Tree) :
    StepResult :=
  tryRootWithMacros (macroNames rules) rules fuel fresh input

/- C keeps the template-copy recursion limit separate from the number of
   expansion steps. This root operation exposes that independent budget; the
   older `tryRoot` remains the equal-budget compatibility model. -/
def tryRootWithMacrosAtCopyFuel (macros : List String)
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (input : Tree) : StepResult :=
  match rules with
  | [] => .noRedex
  | (origin, rule) :: tail =>
      match matchRule rule input with
      | some (holes, template) =>
          match copyWithMacros macros copyFuel origin holes [] fresh template with
          | some (output, final) => .progressed output final
          | none => .failed
      | none => tryRootWithMacrosAtCopyFuel macros tail copyFuel fresh input

def tryRootAtCopyFuel (rules : List (Nat × Tree))
    (copyFuel fresh : Nat) (input : Tree) : StepResult :=
  tryRootWithMacrosAtCopyFuel (macroNames rules) rules copyFuel fresh input

theorem tryRootWithMacrosAtCopyFuel_progressed_decomposition
    (macros : List String) (rules : List (Nat × Tree))
    (copyFuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : tryRootWithMacrosAtCopyFuel macros rules copyFuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros macros copyFuel origin holes [] fresh template =
        some (output, final) := by
  induction rules with
  | nil => simp [tryRootWithMacrosAtCopyFuel] at accepted
  | cons head tail ih =>
      rcases head with ⟨origin, rule⟩
      simp only [tryRootWithMacrosAtCopyFuel] at accepted
      cases hmatch : matchRule rule input with
      | none =>
          rw [hmatch] at accepted
          obtain ⟨origin', rule', holes', template', member, matched, copied⟩ := ih accepted
          exact ⟨origin', rule', holes', template', by simp [member], matched, copied⟩
      | some pair =>
          rcases pair with ⟨holes, template⟩
          cases hcopy : copyWithMacros macros copyFuel origin holes [] fresh template with
          | none => simp [hmatch, hcopy] at accepted
          | some pair =>
              rcases pair with ⟨copied, copiedFresh⟩
              have equal : copied = output ∧ copiedFresh = final := by
                simpa [hmatch, hcopy] using accepted
              rcases equal with ⟨rfl, rfl⟩
              exact ⟨origin, rule, holes, template, by simp,
                hmatch, hcopy⟩

theorem tryRootAtCopyFuel_progressed_decomposition
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (accepted : tryRootAtCopyFuel rules copyFuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros (macroNames rules) copyFuel origin holes [] fresh template =
        some (output, final) := by
  exact tryRootWithMacrosAtCopyFuel_progressed_decomposition
    (macroNames rules) rules copyFuel fresh input output final accepted

theorem tryRootAtCopyFuel_progressed_expands
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (accepted : tryRootAtCopyFuel rules copyFuel fresh input =
      .progressed output final) :
    Expands rules input output := by
  obtain ⟨origin, rule, holes, template, member, matched, copied⟩ :=
    tryRootAtCopyFuel_progressed_decomposition rules copyFuel fresh input output
      final accepted
  exact .macroStep origin copyFuel fresh final rule input template output holes
    member matched copied

theorem tryRootWithMacros_zero_not_progressed
    (macros : List String) (rules : List (Nat × Tree))
    (fresh : Nat) (input output : Tree) (final : Nat) :
    tryRootWithMacros macros rules 0 fresh input ≠
      .progressed output final := by
  induction rules with
  | nil => simp [tryRootWithMacros]
  | cons head tail ih =>
      rcases head with ⟨origin, rule⟩
      cases hmatch : matchRule rule input with
      | none => simpa [tryRootWithMacros, hmatch] using ih
      | some pair => simp [tryRootWithMacros, hmatch, copyWithMacros, operations]

partial def hasRootRedex (rules : List (Nat × Tree)) (input : Tree) : Bool :=
  match rules with
  | [] => false
  | (_, rule) :: tail =>
      if (matchRule rule input).isSome then true else hasRootRedex tail input

partial def hasRedex (rules : List (Nat × Tree)) : Tree → Bool
  | input =>
      if hasRootRedex rules input then true else
        match input with
        | .atom _ => false
        | .list items => items.any (hasRedex rules)

mutual
  partial def stepAt (rules : List (Nat × Tree)) (fuel fresh : Nat) : Tree → StepResult
    | input =>
        match tryRoot rules fuel fresh input with
        | .progressed output final => .progressed output final
        | .failed => .failed
        | .noRedex =>
            match input with
            | .atom _ => .noRedex
            | .list items => stepItems rules fuel fresh items

  partial def stepItems (rules : List (Nat × Tree)) (fuel fresh : Nat) : List Tree → StepResult
    | [] => .noRedex
    | head :: tail =>
        match stepAt rules fuel fresh head with
        | .progressed head' final => .progressed (.list (head' :: tail)) final
        | .failed => .failed
        | .noRedex =>
            match stepItems rules fuel fresh tail with
            | .progressed (.list tail') final => .progressed (.list (head :: tail')) final
            | .progressed tail' final => .progressed (.list (head :: [tail'])) final
            | .failed => .failed
            | .noRedex => .noRedex
end

def stepAtRootResult (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input : Tree) : StepResult :=
  match tryRoot rules fuel fresh input with
  | .progressed output final => .progressed output final
  | .failed => .failed
  | .noRedex => .noRedex

mutual
  def stepAtStructural (rules : List (Nat × Tree)) (fuel fresh : Nat) (input : Tree) : StepResult :=
        match stepAtRootResult rules fuel fresh input with
        | .progressed output final => .progressed output final
        | .failed => .failed
        | .noRedex =>
            match input with
            | .atom _ => .noRedex
            | .list items => stepItemsStructural rules fuel fresh items
  termination_by sizeOf input
  decreasing_by
    simp_wf
    omega

  def stepItemsStructural (rules : List (Nat × Tree)) (fuel fresh : Nat)
      (trees : List Tree) : StepResult :=
    match trees with
    | [] => .noRedex
    | head :: tail =>
        match stepAtStructural rules fuel fresh head with
        | .progressed head' final => .progressed (.list (head' :: tail)) final
        | .failed => .failed
        | .noRedex =>
            match stepItemsStructural rules fuel fresh tail with
            | .progressed (.list tail') final =>
                .progressed (.list (head :: tail')) final
            | .progressed tail' final =>
                .progressed (.list (head :: [tail'])) final
            | .failed => .failed
            | .noRedex => .noRedex
  termination_by sizeOf trees
  decreasing_by
    simp_wf
    omega
    simp_wf
    simp only [sizeOf]
    omega
end

/- Resource-correct variant of the structural dispatcher: expansion fuel
   counts machine steps, while `copyFuel` bounds only one recursive template
   copy. -/
mutual
  def stepAtStructuralAtCopyFuel (rules : List (Nat × Tree))
      (copyFuel fresh : Nat) (input : Tree) : StepResult :=
    match tryRootAtCopyFuel rules copyFuel fresh input with
    | .progressed output final => .progressed output final
    | .failed => .failed
    | .noRedex =>
        match input with
        | .atom _ => .noRedex
        | .list items => stepItemsStructuralAtCopyFuel rules copyFuel fresh items
  termination_by sizeOf input
  decreasing_by
    simp_wf
    omega

  def stepItemsStructuralAtCopyFuel (rules : List (Nat × Tree))
      (copyFuel fresh : Nat) (trees : List Tree) : StepResult :=
    match trees with
    | [] => .noRedex
    | head :: tail =>
        match stepAtStructuralAtCopyFuel rules copyFuel fresh head with
        | .progressed head' final => .progressed (.list (head' :: tail)) final
        | .failed => .failed
        | .noRedex =>
            match stepItemsStructuralAtCopyFuel rules copyFuel fresh tail with
            | .progressed (.list tail') final =>
                .progressed (.list (head :: tail')) final
            | .progressed tail' final =>
                .progressed (.list (head :: [tail'])) final
            | .failed => .failed
            | .noRedex => .noRedex
  termination_by sizeOf trees
  decreasing_by
    simp_wf
    omega
    simp_wf
    simp only [sizeOf]
    omega
end

def runAtCopyFuel (rules : List (Nat × Tree)) (copyFuel : Nat) :
    Nat → Nat → Tree → RunResult
  | 0, fresh, tree =>
      if hasRedex rules tree then .fuelExhausted tree fresh else .completed tree fresh
  | fuel + 1, fresh, tree =>
      match stepAtStructuralAtCopyFuel rules copyFuel fresh tree with
      | .noRedex => .completed tree fresh
      | .failed => .failed tree fresh
      | .progressed tree' fresh' => runAtCopyFuel rules copyFuel fuel fresh' tree'

def run (rules : List (Nat × Tree)) : Nat → Nat → Tree → RunResult
  | 0, fresh, tree =>
      if hasRedex rules tree then .fuelExhausted tree fresh else .completed tree fresh
  | fuel + 1, fresh, tree =>
      match stepAtStructural rules (fuel + 1) fresh tree with
      | .noRedex => .completed tree fresh
      | .failed => .failed tree fresh
      | .progressed tree' fresh' => run rules fuel fresh' tree'

theorem run_failed_of_stepAtStructural_failed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (tree : Tree)
    (failed : stepAtStructural rules (fuel + 1) fresh tree = .failed) :
    run rules (fuel + 1) fresh tree = .failed tree fresh := by
  simp [run, failed]

theorem run_completed_of_stepAtStructural_noRedex
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (tree : Tree)
    (noRedex : stepAtStructural rules (fuel + 1) fresh tree = .noRedex) :
    run rules (fuel + 1) fresh tree = .completed tree fresh := by
  simp [run, noRedex]

theorem run_fuelExhausted_of_redex
    (rules : List (Nat × Tree)) (tree : Tree) (fresh : Nat)
    (hasRedexProof : hasRedex rules tree = true) :
    run rules 0 fresh tree = .fuelExhausted tree fresh := by
  simp [run, hasRedexProof]

/-! The executable machine step is kept separate from `Expands`, whose
    constructors intentionally form a reflexive/transitive closure.  This
    state relation records the resource counter and therefore describes an
    actual finite execution trace. -/
structure ExpansionState where
  fuel : Nat
  fresh : Nat
  tree : Tree
  deriving Repr

def CStep (rules : List (Nat × Tree))
    (source target : ExpansionState) : Prop :=
  ∃ output final,
    source.fuel = target.fuel + 1 ∧
    stepAtStructural rules source.fuel source.fresh source.tree =
      .progressed output final ∧
    target = ⟨target.fuel, final, output⟩

def CStepAtCopyFuel (rules : List (Nat × Tree)) (copyFuel : Nat)
    (source target : ExpansionState) : Prop :=
  ∃ output final,
    source.fuel = target.fuel + 1 ∧
    stepAtStructuralAtCopyFuel rules copyFuel source.fresh source.tree =
      .progressed output final ∧
    target = ⟨target.fuel, final, output⟩

inductive CTraceAtCopyFuel (rules : List (Nat × Tree)) (copyFuel : Nat) :
    ExpansionState → ExpansionState → Nat → Prop where
  | done (state : ExpansionState) : CTraceAtCopyFuel rules copyFuel state state 0
  | more {first middle last : ExpansionState} {count : Nat} :
      CStepAtCopyFuel rules copyFuel first middle →
      CTraceAtCopyFuel rules copyFuel middle last count →
      CTraceAtCopyFuel rules copyFuel first last (count + 1)

theorem runAtCopyFuel_completed_cTrace (rules : List (Nat × Tree))
    (copyFuel : Nat) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      runAtCopyFuel rules copyFuel fuel fresh input =
        .completed output finalFresh →
      ∃ finish count,
        finish.tree = output ∧ finish.fresh = finalFresh ∧
        CTraceAtCopyFuel rules copyFuel ⟨fuel, fresh, input⟩ finish count := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [runAtCopyFuel, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨0, fresh, input⟩, 0, rfl, rfl, .done _⟩
      | true => simp [runAtCopyFuel, redex] at accepted
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructuralAtCopyFuel rules copyFuel fresh input with
      | progressed middle next =>
          have rest : runAtCopyFuel rules copyFuel fuel next middle =
              .completed output finalFresh := by
            simpa [runAtCopyFuel, step] using accepted
          obtain ⟨finish, count, treeEq, freshEq, tail⟩ :=
            ih next middle output finalFresh rest
          have edge : CStepAtCopyFuel rules copyFuel
              ⟨fuel + 1, fresh, input⟩ ⟨fuel, next, middle⟩ :=
            ⟨middle, next, rfl, step, rfl⟩
          exact ⟨finish, count + 1, treeEq, freshEq, .more edge tail⟩
      | failed => simp [runAtCopyFuel, step] at accepted
      | noRedex =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [runAtCopyFuel, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨fuel + 1, fresh, input⟩, 0, rfl, rfl, .done _⟩

theorem stepItemsStructuralAtCopyFuel_progressed_output_list
    (rules : List (Nat × Tree)) (copyFuel fresh : Nat) (trees : List Tree)
    (output : Tree) (final : Nat)
    (accepted : stepItemsStructuralAtCopyFuel rules copyFuel fresh trees =
      .progressed output final) :
    ∃ items, output = .list items := by
  induction trees generalizing output final with
  | nil => simp [stepItemsStructuralAtCopyFuel] at accepted
  | cons head tail ih =>
      cases headStep : stepAtStructuralAtCopyFuel rules copyFuel fresh head with
      | progressed headOutput middle =>
          cases output with
          | atom atom => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
          | list items => exact ⟨items, rfl⟩
      | failed => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
      | noRedex =>
          cases tailStep : stepItemsStructuralAtCopyFuel rules copyFuel fresh tail with
          | progressed tailOutput middle =>
              obtain ⟨items, tailOutputEq⟩ := ih tailOutput middle tailStep
              subst tailOutput
              cases output with
              | atom atom =>
                  simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
              | list items => exact ⟨items, rfl⟩
          | failed =>
              simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
          | noRedex =>
              simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted

theorem stepAtStructuralAtCopyFuel_progressed_expands
    (rules : List (Nat × Tree)) (copyFuel : Nat) (input : Tree) (fresh : Nat)
    (output : Tree) (final : Nat)
    (accepted : stepAtStructuralAtCopyFuel rules copyFuel fresh input =
      .progressed output final) : Expands rules input output := by
  refine Tree.rec
    (motive_1 := fun input => ∀ copyFuel fresh output final,
      stepAtStructuralAtCopyFuel rules copyFuel fresh input =
        .progressed output final → Expands rules input output)
    (motive_2 := fun trees => ∀ copyFuel fresh output final,
      stepItemsStructuralAtCopyFuel rules copyFuel fresh trees =
        .progressed output final → Expands rules (.list trees) output)
    ?_ ?_ ?_ ?_ input copyFuel fresh output final accepted
  · intro atom copyFuel fresh output final accepted
    cases root : tryRootAtCopyFuel rules copyFuel fresh (.atom atom) with
    | progressed rootOutput rootFinal =>
        have root' : tryRootAtCopyFuel rules copyFuel fresh (.atom atom) =
            .progressed output final := by
          simpa [stepAtStructuralAtCopyFuel, root] using accepted
        exact tryRootAtCopyFuel_progressed_expands rules copyFuel fresh
          (.atom atom) output final root'
    | failed => simp [stepAtStructuralAtCopyFuel, root] at accepted
    | noRedex => simp [stepAtStructuralAtCopyFuel, root] at accepted
  · intro items childrenIH copyFuel fresh output final accepted
    cases root : tryRootAtCopyFuel rules copyFuel fresh (.list items) with
    | progressed rootOutput rootFinal =>
        have root' : tryRootAtCopyFuel rules copyFuel fresh (.list items) =
            .progressed output final := by
          simpa [stepAtStructuralAtCopyFuel, root] using accepted
        exact tryRootAtCopyFuel_progressed_expands rules copyFuel fresh
          (.list items) output final root'
    | failed => simp [stepAtStructuralAtCopyFuel, root] at accepted
    | noRedex =>
        have childrenProgress :
            stepItemsStructuralAtCopyFuel rules copyFuel fresh items =
              .progressed output final := by
          simpa [stepAtStructuralAtCopyFuel, root] using accepted
        exact childrenIH copyFuel fresh output final childrenProgress
  · intro copyFuel fresh output final accepted
    simp [stepItemsStructuralAtCopyFuel] at accepted
  · intro head tail headIH tailIH copyFuel fresh output final accepted
    cases headStep : stepAtStructuralAtCopyFuel rules copyFuel fresh head with
    | progressed headOutput middle =>
        cases output with
        | atom atom => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
        | list items =>
            have headAccepted :
                StepResult.progressed (.list (headOutput :: tail)) middle =
                  StepResult.progressed (.list items) final := by
              simpa [stepItemsStructuralAtCopyFuel, headStep] using accepted
            have headExpands := headIH copyFuel fresh headOutput middle headStep
            cases headAccepted
            exact .cons headExpands (.refl (.list tail))
    | failed => simp [stepItemsStructuralAtCopyFuel, headStep] at accepted
    | noRedex =>
        cases tailStep : stepItemsStructuralAtCopyFuel rules copyFuel fresh tail with
        | progressed tailOutput middle =>
            obtain ⟨items, tailOutputEq⟩ :=
              stepItemsStructuralAtCopyFuel_progressed_output_list
                rules copyFuel fresh tail tailOutput middle tailStep
            subst tailOutput
            cases output with
            | atom atom =>
                simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
            | list outputItems =>
                have tailAccepted :
                    StepResult.progressed (.list (head :: items)) middle =
                      StepResult.progressed (.list outputItems) final := by
                  simpa [stepItemsStructuralAtCopyFuel, headStep, tailStep] using accepted
                have tailExpands := tailIH copyFuel fresh (.list items) middle tailStep
                cases tailAccepted
                exact .cons (.refl head) tailExpands
        | failed => simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted
        | noRedex => simp [stepItemsStructuralAtCopyFuel, headStep, tailStep] at accepted

theorem CStepAtCopyFuel.expands
    (rules : List (Nat × Tree)) (copyFuel : Nat)
    {source target : ExpansionState} (edge : CStepAtCopyFuel rules copyFuel source target) :
    Expands rules source.tree target.tree := by
  cases target with
  | mk targetFuel targetFresh targetTree =>
      rcases edge with ⟨output, final, _fuelEq, progressed, targetEq⟩
      simp only [ExpansionState.mk.injEq] at targetEq
      rcases targetEq with ⟨_fuelEq, freshEq, treeEq⟩
      subst targetTree
      subst targetFresh
      exact stepAtStructuralAtCopyFuel_progressed_expands rules copyFuel source.tree
        source.fresh output final progressed

theorem CTraceAtCopyFuel.toExpands
    {rules : List (Nat × Tree)} {copyFuel : Nat}
    {start finish : ExpansionState} {count : Nat}
    (trace : CTraceAtCopyFuel rules copyFuel start finish count) :
    Expands rules start.tree finish.tree := by
  induction trace with
  | done state => exact .refl state.tree
  | more head tail ih => exact .trans (head.expands rules copyFuel) ih

theorem runAtCopyFuel_completed_expands (rules : List (Nat × Tree))
    (copyFuel fuel fresh : Nat) (input output : Tree) (finalFresh : Nat)
    (completed : runAtCopyFuel rules copyFuel fuel fresh input =
      .completed output finalFresh) :
    Expands rules input output := by
  obtain ⟨finish, count, treeEq, _freshEq, trace⟩ :=
    runAtCopyFuel_completed_cTrace rules copyFuel fuel fresh input output finalFresh completed
  rw [← treeEq]
  exact trace.toExpands

theorem tryRoot_progressed_of_head
    (origin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template))
    (copied : copyWithMacros (macroNames ((origin, rule) :: tail)) fuel origin
      holes [] fresh template = some (output, final)) :
    tryRoot ((origin, rule) :: tail) fuel fresh input =
      .progressed output final := by
  simp [tryRoot, tryRootWithMacros, matched, copied]

theorem tryRootWithMacros_progressed_decomposition
    (macros : List String) (rules : List (Nat × Tree))
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : tryRootWithMacros macros rules fuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros macros fuel origin holes [] fresh template =
        some (output, final) := by
  induction rules with
  | nil => simp [tryRootWithMacros] at accepted
  | cons head tail ih =>
      rcases head with ⟨origin, rule⟩
      simp only [tryRootWithMacros] at accepted
      cases hmatch : matchRule rule input with
      | none =>
          rw [hmatch] at accepted
          obtain ⟨origin', rule', holes', template', member, matched, copied⟩ := ih accepted
          exact ⟨origin', rule', holes', template', by simp [member], matched, copied⟩
      | some pair =>
          rcases pair with ⟨holes, template⟩
          cases hcopy : copyWithMacros macros fuel origin holes [] fresh template with
          | none => simp [hmatch, hcopy] at accepted
          | some pair =>
              rcases pair with ⟨copied, copiedFresh⟩
              have equal : copied = output ∧ copiedFresh = final := by
                simpa [hmatch, hcopy] using accepted
              rcases equal with ⟨rfl, rfl⟩
              exact ⟨origin, rule, holes, template, by simp,
                hmatch, hcopy⟩

/-- A successful root search also certifies that every earlier rule failed to
    match the redex. This first-match information is needed to put the actual
    runtime-selected row at the head of its same-signature candidate block. -/
theorem tryRootWithMacros_progressed_first_match
    (macros : List String) (rules : List (Nat × Tree))
    (fuel fresh : Nat) (input output : Tree) (final : Nat)
    (accepted : tryRootWithMacros macros rules fuel fresh input =
      .progressed output final) :
    ∃ (beforeRows : List (Nat × Tree)) (origin : Nat) (rule : Tree)
      (holes : Holes) (template : Tree) (afterRows : List (Nat × Tree)),
      rules = beforeRows ++ (origin, rule) :: afterRows ∧
      (∀ prior, prior ∈ beforeRows → (matchRule prior.2 input).isNone = true) ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros macros fuel origin holes [] fresh template = some (output, final) := by
  induction rules with
  | nil => simp [tryRootWithMacros] at accepted
  | cons entry tail ih =>
      rcases entry with ⟨headOrigin, headRule⟩
      simp only [tryRootWithMacros] at accepted
      cases hmatch : matchRule headRule input with
      | none =>
          rw [hmatch] at accepted
          obtain ⟨beforeRows, origin, rule, holes, template, afterRows,
              split, priorMisses, matched, copied⟩ := ih accepted
          refine ⟨(headOrigin, headRule) :: beforeRows, origin, rule, holes, template,
            afterRows, ?_, ?_, matched, copied⟩
          · simp [split, List.cons_append]
          · intro prior member
            simp only [List.mem_cons] at member
            rcases member with same | inTail
            · cases same
              simp [hmatch]
            · exact priorMisses prior inTail
      | some pair =>
          rcases pair with ⟨holes, template⟩
          cases hcopy : copyWithMacros macros fuel headOrigin holes [] fresh template with
          | none => simp [hmatch, hcopy] at accepted
          | some copiedPair =>
              rcases copiedPair with ⟨copied, copiedFresh⟩
              have equal : copied = output ∧ copiedFresh = final := by
                simpa [hmatch, hcopy] using accepted
              rcases equal with ⟨rfl, rfl⟩
              refine ⟨[], headOrigin, headRule, holes, template, tail, by simp,
                ?_, hmatch, hcopy⟩
              intro prior member
              simp at member

/- The executable root search fixes the macro-name environment to the names
   occurring in the rule set.  Keep this wrapper explicit: downstream proofs
   should not have to unfold `tryRoot` before extracting the C match/copy
   certificate. -/
theorem tryRoot_progressed_decomposition
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (accepted : tryRoot rules fuel fresh input =
      .progressed output final) :
    ∃ origin rule holes template,
      (origin, rule) ∈ rules ∧
      matchRule rule input = some (holes, template) ∧
      copyWithMacros (macroNames rules) fuel origin holes [] fresh template =
        some (output, final) := by
  exact tryRootWithMacros_progressed_decomposition
    (macroNames rules) rules fuel fresh input output final accepted

/- A reusable certificate for the successful branch of the actual C root
   search.  Keeping the decomposition in a structure makes it possible for
   the typed layer to consume match/copy evidence without unfolding the
   executable search again. -/
structure RootExpansionEvidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat) where
  accepted : tryRoot rules fuel fresh input = .progressed output final
  origin : Nat
  rule : Tree
  holes : Holes
  template : Tree
  member : (origin, rule) ∈ rules
  matched : matchRule rule input = some (holes, template)
  copied : copyWithMacros (macroNames rules) fuel origin holes [] fresh template =
    some (output, final)

/-- Expose the first-match prefix directly from a root certificate, so a
    caller can combine it with checked graph-row parsing without unfolding
    the operational root search again. -/
theorem RootExpansionEvidence.first_match_prefix
    {rules : List (Nat × Tree)} {fuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    ∃ (beforeRows afterRows : List (Nat × Tree))
      (selected : RootExpansionEvidence rules fuel fresh input output final),
      rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
      (∀ prior, prior ∈ beforeRows → (matchRule prior.2 input).isNone = true) := by
  have accepted : tryRootWithMacros (macroNames rules) rules fuel fresh input =
      .progressed output final := by
    simpa [tryRoot] using evidence.accepted
  obtain ⟨beforeRows, origin, rule, holes, template, afterRows, split,
      priorMisses, matched, copied⟩ := tryRootWithMacros_progressed_first_match
    (macroNames rules) rules fuel fresh input output final accepted
  let selected : RootExpansionEvidence rules fuel fresh input output final :=
    ⟨accepted, origin, rule, holes, template,
      by simpa [split] using List.mem_append_of_mem_right beforeRows (by simp),
      matched, copied⟩
  exact ⟨beforeRows, afterRows, selected, split, priorMisses⟩

theorem matchRule_success_input_call_shape {rule input : Tree} {holes : Holes}
    {template : Tree} (matched : matchRule rule input = some (holes, template)) :
    ∃ (head : Atom) (arguments : List Tree),
      input = .list (.atom head :: arguments) := by
  cases input with
  | atom atom => simp [matchRule] at matched
  | list items =>
      cases items with
      | nil => simp [matchRule] at matched
      | cons inputHead arguments =>
          cases inputHead with
          | atom head => exact ⟨head, arguments, rfl⟩
          | list nested => simp [matchRule] at matched

theorem RootExpansionEvidence.input_call_shape
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    ∃ (head : Atom) (arguments : List Tree),
      input = .list (.atom head :: arguments) :=
  matchRule_success_input_call_shape evidence.matched

/-- A successful root expansion has its actual rule candidate in the
    contiguous root-call block of the static frontier. This records the
    source-side block that a ranked step will replace; nested calls in the
    arguments remain in the suffix. -/
theorem RootExpansionEvidence.input_candidate_frontier_block
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (extractFuel : Nat) (frontier : List Nat)
    (frontierAccepted : calls (extractFuel + 1) rules [] input = some frontier) :
    ∃ (head : Atom) (arguments : List Tree) (candidate : Nat) (nested : List Nat),
      input = .list (.atom head :: arguments) ∧
      callsMany extractFuel rules [] (.atom head :: arguments) = some nested ∧
      frontier = targetsOfSignature head.name arguments.length 0 rules ++ nested ∧
      candidate ∈ targetsOfSignature head.name arguments.length 0 rules := by
  obtain ⟨ruleName, arity, head, arguments, signatureMatch, inputShape,
      nameMatch, arityMatch⟩ := MacroTermination.successful_match_has_signature
    evidence.rule input evidence.holes evidence.template evidence.matched
  obtain ⟨candidate, found⟩ := MacroTermination.findRule_of_member_signature
    ruleName arity 0 rules evidence.origin evidence.rule evidence.member signatureMatch
  have candidateMember := MacroTermination.findRule_mem_targetsOfSignature
    ruleName arity 0 rules candidate found
  rw [← nameMatch, arityMatch] at candidateMember
  have acceptedAtCall : calls (extractFuel + 1) rules []
      (.list (.atom head :: arguments)) = some frontier := by
    simpa [inputShape] using frontierAccepted
  obtain ⟨nested, nestedAccepted, frontierEq⟩ :=
    MacroTermination.calls_direct_macro_frontier_block extractFuel rules [] head
      arguments frontier (by simp) acceptedAtCall
  exact ⟨head, arguments, candidate, nested, inputShape, nestedAccepted,
    frontierEq, candidateMember⟩

theorem RootExpansionEvidence.copy_origin_valid
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    RuleOwnerValid rules evidence.origin :=
  ⟨evidence.rule, evidence.member⟩

/-- Extract the full positional copy derivation from a successful root
    expansion whose template follows the ordinary neutral-copy path. -/
theorem RootExpansionEvidence.counterNeutral_template_copies
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (templateSafe : CounterNeutralTree (macroNames rules) evidence.template) :
    CounterNeutralTreeCopies (macroNames rules) evidence.origin evidence.holes []
      evidence.template output := by
  cases fuel with
  | zero =>
      have impossible := evidence.copied
      simp [copyWithMacros, operations] at impossible
  | succ fuel =>
      exact copyWithMacros_counterNeutralTree_copies (macroNames rules)
        evidence.template templateSafe fuel evidence.origin fresh evidence.holes []
        output final evidence.copied

/-- Under an accepted rank graph, an ordinary neutral template cannot use
    formal holes. Its recursive copy therefore has exactly the same static
    call frontier as the template, including repeated call occurrences. -/
theorem RootExpansionEvidence.counterNeutral_output_frontier_eq_dependencies
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel parentFresh : Nat} {parentInput parentOutput : Tree}
    {parentFinal : Nat} (parent : RootExpansionEvidence rules (copyFuel + 1)
      parentFresh parentInput parentOutput parentFinal)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graph.graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (noHole : NoHoleOccurrence (parent.holes.map Prod.fst) parent.template) :
    MacroTermination.callsFrontier rules parentOutput = dependencies := by
  have copies := parent.counterNeutral_template_copies templateSafe
  have originsErased : eraseOrigins parent.template = eraseOrigins parentOutput :=
    copies.eraseOrigins_eq_of_noHoles noHole
  have outputTemplateCalls : ∀ fuel,
      calls fuel rules [] parentOutput = calls fuel rules [] parent.template := by
    intro fuel
    calc
      calls fuel rules [] parentOutput = calls fuel rules [] (eraseOrigins parentOutput) :=
        (calls_eraseOrigins fuel).1 rules [] parentOutput
      _ = calls fuel rules [] (eraseOrigins parent.template) := by rw [← originsErased]
      _ = calls fuel rules [] parent.template :=
        ((calls_eraseOrigins fuel).1 rules [] parent.template).symm
  have templateCallsNoHoles :=
    (calls_ignore_absent_holes graph.graphFuel).1 rules
      (parent.holes.map Prod.fst) parent.template noHole
  have outputCallsAccepted : calls graph.graphFuel rules [] parentOutput =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] parentOutput =
          calls graph.graphFuel rules [] parent.template := outputTemplateCalls graph.graphFuel
      _ = calls graph.graphFuel rules (parent.holes.map Prod.fst) parent.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  exact MacroTermination.callsFrontier_eq_of_success rules parentOutput
    graph.graphFuel dependencies outputCallsAccepted

/-- Specialize the whole-program graph lookup to a certified root expansion.
    The rule's graph index is found from its membership; callers provide no
    parent-row index, tail, or template position. -/
theorem RootExpansionEvidence.template_staticCall_rank_edge
    {rules : List (Nat × Tree)}
    (graph : CheckedMacroGraph rules)
    {fuel fresh : Nat} {input output : Tree} {final target : Nat}
    (parent : RootExpansionEvidence rules fuel fresh input output final)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (call : StaticCall rules (parent.holes.map Prod.fst) parent.template target) :
    ∃ index, (target, index) ∈ graph.edges ∧
      rank graph.ranks target < rank graph.ranks index ∧
      ∃ pre suffix, rules = pre ++ (parent.origin, parent.rule) :: suffix ∧
        index = pre.length := by
  exact graph.staticCall_rank_edge parent.origin parent.rule
    (parent.holes.map Prod.fst) parent.template target parent.member parsed call

/-- In the ordinary recursive-copy branch, every output static call lifts to
    the source template and then to the corresponding position in the
    accepted whole-program graph. This is the non-dispatch case of the output
    frontier subbag proof. -/
theorem RootExpansionEvidence.counterNeutral_output_static_call_rank_edge_auto
    {rules : List (Nat × Tree)}
    (graph : CheckedMacroGraph rules)
    {copyFuel parentFresh : Nat} {parentInput parentOutput : Tree}
    {parentFinal target : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (outputCall : StaticCall rules [] parentOutput target) :
    ∃ index, (target, index) ∈ graph.edges ∧
      rank graph.ranks target < rank graph.ranks index ∧
      ∃ pre suffix, rules = pre ++ (parent.origin, parent.rule) :: suffix ∧
        index = pre.length := by
  have copies := parent.counterNeutral_template_copies templateSafe
  have sourceCall : StaticCall rules (parent.holes.map Prod.fst) parent.template target :=
    copies.staticCall_lifts target outputCall
  exact parent.template_staticCall_rank_edge graph parsed sourceCall

theorem RootExpansionEvidence.holes_origins_valid
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (inputValid : TreeOriginsValid rules input) :
    HolesOriginsValid rules evidence.holes :=
  matchRule_holes_origins_valid evidence.matched inputValid

/-- Apply the recursive neutral-copy origin theorem directly to a successful
    macro expansion. Captured arguments may be arbitrarily nested; their
    origins are obtained from the matched input and retained by hole copies. -/
theorem RootExpansionEvidence.counterNeutral_template_origins_valid
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (templateSafe : CounterNeutralTree (macroNames rules) evidence.template)
    (inputValid : TreeOriginsValid rules input)
    (templateValid : TreeOriginsValid rules evidence.template) :
    TreeOriginsValid rules output := by
  cases fuel with
  | zero =>
      have impossible := evidence.copied
      simp [copyWithMacros, operations] at impossible
  | succ fuel =>
      exact copyWithMacros_counterNeutralTree_origins_valid (macroNames rules)
        evidence.template templateSafe fuel evidence.origin fresh rules evidence.holes []
        output final templateValid (evidence.holes_origins_valid inputValid)
        evidence.copy_origin_valid evidence.copied

/-- A literal macro call at the root of a copied template is stamped with the
    rule that supplied that template. Calls introduced by hole substitution
    follow the separate inherited branch of `AtomCopyProvenance`. -/
theorem RootExpansionEvidence.root_template_call_origin
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    {head : Atom} {arguments : List Tree}
    (templateShape : evidence.template = .list (.atom head :: arguments))
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name evidence.holes = none) :
    ∃ copiedArguments,
      output = .list (.atom {head with origin := some evidence.origin} :: copiedArguments) ∧
      callOriginOf {head with origin := some evidence.origin} =
        .generatedBy evidence.origin := by
  cases fuel with
  | zero =>
      have impossible := evidence.copied
      simp [copyWithMacros, operations] at impossible
  | succ copyFuel =>
      have accepted := evidence.copied
      rw [templateShape] at accepted
      obtain ⟨copiedArguments, outputShape⟩ :=
        copyWithMacros_template_macro_call_head_origin (macroNames rules) copyFuel
          evidence.origin fresh evidence.holes [] head arguments output final known headNotHole
          accepted
      exact ⟨copiedArguments, outputShape, by simp [callOriginOf]⟩

/-- A literal atom used as the entire template result remains an atom and is
    stamped with the current rule. If an enclosing list places that result in
    operator position, the static graph can therefore account for every
    matching arity through `rootLiteralAtomTargets`. -/
theorem RootExpansionEvidence.literal_atom_template_output
    (evidence : RootExpansionEvidence rules (fuel + 1) fresh input output final)
    (head : Atom) (templateShape : evidence.template = .atom head)
    (headNotHole : head.name ∉ evidence.holes.map Prod.fst) :
    ∃ copiedHead, output = .atom copiedHead ∧ copiedHead.name = head.name ∧
      copiedHead.origin = some evidence.origin := by
  have holeNone : lookup head.name evidence.holes = none := by
    cases found : lookup head.name evidence.holes with
    | none => rfl
    | some argument =>
        have keyMember := lookup_some_implies_mem_keys head.name evidence.holes
          argument found
        exact False.elim (headNotHole keyMember)
  have copiedPair :
      (.atom {head with origin := some evidence.origin}, fresh) = (output, final) := by
    have accepted := evidence.copied
    rw [templateShape] at accepted
    simpa [copyWithMacros, operations, lookup, holeNone] using accepted
  have outputEq : output = .atom {head with origin := some evidence.origin} :=
    (congrArg Prod.fst copiedPair).symm
  exact ⟨{head with origin := some evidence.origin}, outputEq, rfl, rfl⟩

/-- A successful next expansion whose head came from a parent's literal atom
    template has a decreasing edge in the parent's checked row, even when the
    surrounding syntax supplied the call arguments and the call did not exist
    as a subtree of the template. -/
theorem RootExpansionEvidence.literal_atom_head_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (copyFuel parentFresh : Nat) {parentInput parentOutput : Tree}
    {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    (templateHead : Atom)
    (templateShape : parent.template = .atom templateHead)
    (headNotHole : templateHead.name ∉ parent.holes.map Prod.fst)
    (childHead : Atom) (childArguments : List Tree)
    (childInputShape : childInput = .list (.atom childHead :: childArguments))
    (childHeadName : childHead.name = templateHead.name)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule = some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  obtain ⟨ruleName, arity, matchedHead, matchedArguments, signatureMatch,
      matchedInputShape, nameMatch, arityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  have sameInput : Tree.list (.atom matchedHead :: matchedArguments) =
      Tree.list (.atom childHead :: childArguments) := by
    calc
      Tree.list (.atom matchedHead :: matchedArguments) = childInput :=
        matchedInputShape.symm
      _ = Tree.list (.atom childHead :: childArguments) := childInputShape
  injection sameInput with itemsEq
  injection itemsEq with matchedHeadEq matchedArgumentsEq
  have headEq : matchedHead = childHead := Tree.atom.inj matchedHeadEq
  have childNameEq : childHead.name = ruleName := by
    calc
      childHead.name = matchedHead.name := by rw [← headEq]
      _ = ruleName := nameMatch
  have childArityEq : arity = childArguments.length := by
    rw [matchedArgumentsEq] at arityMatch
    exact arityMatch
  obtain ⟨candidate, found⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member signatureMatch
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate found
  have candidateSignature' : candidate ∈
      targetsOfSignature childHead.name childArguments.length 0 rules := by
    simpa [childNameEq, childArityEq] using candidateSignature
  have candidateName := targetsOfSignature_subset_targetsOfName childHead.name
    childArguments.length 0 rules candidateSignature'
  have candidateName' : candidate ∈ targetsOfName templateHead.name 0 rules := by
    simpa [childHeadName] using candidateName
  have edge := graphRows_root_literal_atom_edge graphFuel rules index parent.origin
    parent.rule tail (parent.holes.map Prod.fst) parent.template templateHead candidate edges
    parsed templateShape headNotHole candidateName' graphAccepted
  exact ⟨candidate, edge, checkRanks_decreases ranksAccepted edge⟩

/-- Any hole occurrence can emit an arbitrary captured expression. If the
    next redex is a subtree of that expression, its candidate is represented
    by the hole in the parent's template, so the checked parent row contains
    the decreasing rank edge. The occurrence path permits repeated hole uses
    and holes inside list, lambda, let, or match syntax. -/
theorem RootExpansionEvidence.hole_expression_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (copyFuel parentFresh : Nat) {parentInput parentOutput : Tree}
    {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    (templateHole : Atom) {holeArgument : Tree}
    (templateSite : TreeSubtree (.atom templateHole) parent.template)
    (holeFound : lookup templateHole.name parent.holes = some holeArgument)
    (copiedHoleSite : TreeSubtree holeArgument parentOutput)
    (childSubtree : TreeSubtree childInput holeArgument)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule = some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  obtain ⟨ruleName, arity, childHead, childArguments, signatureMatch,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member signatureMatch
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have argumentCall : StaticCall rules [] holeArgument candidate :=
    childSubtree.liftStaticCall childCall
  have outputCall : StaticCall rules [] parentOutput candidate :=
    copiedHoleSite.liftStaticCall argumentCall
  have holeKey : templateHole.name ∈ parent.holes.map Prod.fst :=
    lookup_some_implies_mem_keys templateHole.name parent.holes holeArgument holeFound
  have templateCall : StaticCall rules (parent.holes.map Prod.fst)
      parent.template candidate :=
    StaticCall.hole_argument_lifts_to_template holeKey templateSite outputCall
  have edge := staticCall_template_graphRows_edge graphFuel rules index parent.origin
    parent.rule tail (parent.holes.map Prod.fst) parent.template candidate edges
    templateCall parsed dependencyCheck graphAccepted
  exact ⟨candidate, edge, checkRanks_decreases ranksAccepted edge⟩

/-- Specialize the arbitrary hole-subtree bridge to a template that is one
    formal atom. Here the operational copy equation itself proves that the
    captured argument is the complete output tree, so no detached copied-site
    assumption is needed. The next redex may still be nested anywhere inside
    that argument. -/
theorem RootExpansionEvidence.whole_hole_copy_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (copyFuel parentFresh : Nat) {parentInput parentOutput : Tree}
    {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    (templateHole : Atom) {holeArgument : Tree}
    (templateShape : parent.template = .atom templateHole)
    (holeFound : lookup templateHole.name parent.holes = some holeArgument)
    (childSubtree : TreeSubtree childInput holeArgument)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule = some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have accepted := parent.copied
  rw [templateShape] at accepted
  have directCopy : copyWithMacros (macroNames rules) (copyFuel + 1) parent.origin
      parent.holes [] parentFresh (.atom templateHole) =
      some (holeArgument, parentFresh) := by
    simp [copyWithMacros, operations, lookup, holeFound]
  have outputEq : parentOutput = holeArgument := by
    have pairEq := Option.some.inj (directCopy.symm.trans accepted)
    exact (congrArg Prod.fst pairEq).symm
  have templateSite : TreeSubtree (.atom templateHole) parent.template := by
    rw [templateShape]
    exact .refl _
  have copiedHoleSite : TreeSubtree holeArgument parentOutput := by
    rw [← outputEq]
    exact .refl _
  exact parent.hole_expression_child_rank_edge graphFuel rules copyFuel parentFresh
    child templateHole templateSite holeFound copiedHoleSite childSubtree index tail
    dependencies edges ranks parsed dependencyCheck graphAccepted ranksAccepted

/-- Recover an actual hole argument emitted by a flat atom-list template and
    connect any redex inside that argument to the checked parent row. The
    `AtomListCopies` derivation proves the argument occurs in the copier's
    output; repeated hole atoms remain repeated output elements. -/
private theorem rootCopyTree_mem_of_get?_some {items : List Tree} {index : Nat}
    {item : Tree} (found : items.get? index = some item) : item ∈ items := by
  induction items generalizing index with
  | nil => simp at found
  | cons head tail ih =>
      cases index with
      | zero => simp at found; subst item; simp
      | succ index => simp at found; exact List.mem_cons_of_mem _ (ih found)

private theorem mem_append_cons_self {α : Type} (itemsBefore suffix : List α) (value : α) :
    value ∈ itemsBefore ++ value :: suffix := by
  induction itemsBefore with
  | nil => exact List.mem_cons_self _ _
  | cons head tail ih =>
      change value ∈ head :: (tail ++ value :: suffix)
      exact List.mem_cons_of_mem _ ih

/-- A successful copy of an arbitrary list exposes every directly substituted
    hole argument as an exact output subtree. The other list elements may be
    arbitrary nested syntax, and repeated occurrences remain distinguished by
    the source decomposition `before ++ hole :: suffix`. -/
theorem copyManyWithMacros_hole_atom_output_subtree
    (macros : List String) (origin fresh fuel : Nat) (holes : Holes)
    (renames : Renames) (before suffix copied : List Tree) (head : Atom)
    (argument : Tree) (final : Nat)
    (renameMiss : lookup head.name renames = none)
    (holeHit : lookup head.name holes = some argument)
    (accepted : copyManyWithMacros macros fuel origin holes renames fresh
      (before ++ .atom head :: suffix) = some (copied, final)) :
    TreeSubtree argument (.list copied) := by
  obtain ⟨childFuel, copiedPrefix, copiedHead, copiedSuffix, beforeFresh, middle,
      _fuelEq, itemCopy, _suffixCopy, outputShape, _prefixLength⟩ :=
    copyManyWithMacros_extract_element_any_fuel macros origin fresh holes renames
      before (.atom head) suffix copied final fuel accepted
  cases childFuel with
  | zero => simp [operations] at itemCopy
  | succ childFuel =>
      have expected : copyWithMacros macros (childFuel + 1) origin holes renames beforeFresh
          (.atom head) = some (argument, beforeFresh) := by
        simp [copyWithMacros, operations, renameMiss, holeHit]
      have itemCopy' : copyWithMacros macros (childFuel + 1) origin holes renames beforeFresh
          (.atom head) = some (copiedHead, middle) := by
        simpa [copyWithMacros] using itemCopy
      have pairEq : (argument, beforeFresh) = (copiedHead, middle) :=
        Option.some.inj (expected.symm.trans itemCopy')
      have headEq : copiedHead = argument := (congrArg Prod.fst pairEq).symm
      have argumentMember : argument ∈ copied := by
        rw [outputShape, headEq]
        exact mem_append_cons_self copiedPrefix copiedSuffix argument
      exact .child (.refl argument) (.listMember argument copied argumentMember)

/-- Connect a direct hole occurrence at any position in a successful neutral
    list copy to the parent's checked graph row. Sibling elements may contain
    arbitrary nested syntax; the explicit `before`/`suffix` decomposition
    selects one occurrence when the same hole is copied several times. -/
theorem RootExpansionEvidence.hole_list_item_child_rank_edge_of_copyMany
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    (sourceItems copiedItems before suffix : List Tree)
    (holeHead : Atom) (holeArgument : Tree)
    (templateShape : parent.template = .list sourceItems)
    (outputShape : parentOutput = .list copiedItems)
    (sourceShape : sourceItems = before ++ .atom holeHead :: suffix)
    (headSafe : counterNeutralListHead (macroNames rules) sourceItems = true)
    (holeFound : lookup holeHead.name parent.holes = some holeArgument)
    (childSubtree : TreeSubtree childInput holeArgument)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have ordinaryCopy := CMacroCopy.copyNeutralList_uses_copyMany
    (macroNames rules) copyFuel parent.origin parent.holes [] parentFresh sourceItems headSafe
  have rootCopy : copyWithMacros (macroNames rules) (copyFuel + 1) parent.origin
      parent.holes [] parentFresh (.list sourceItems) =
      some (.list copiedItems, parentFinal) := by
    simpa [templateShape, outputShape] using parent.copied
  change (operations (macroNames rules) (copyFuel + 1)).copy parent.origin parent.holes []
      parentFresh (.list sourceItems) = _ at rootCopy
  have copyAsMany : copyWithMacros (macroNames rules) (copyFuel + 1) parent.origin
      parent.holes [] parentFresh (.list sourceItems) =
      (copyManyWithMacros (macroNames rules) copyFuel parent.origin parent.holes []
        parentFresh sourceItems).map
          (fun result : List Tree × Nat => (.list result.1, result.2)) := by
    change (operations (macroNames rules) (copyFuel + 1)).copy parent.origin parent.holes []
        parentFresh (.list sourceItems) = _
    rw [ordinaryCopy]
    cases result : (operations (macroNames rules) copyFuel).copyMany parent.origin
        parent.holes [] parentFresh sourceItems with
    | none => simp [result, copyManyWithMacros]
    | some pair =>
        rcases pair with ⟨items, final⟩
        simp [result, copyManyWithMacros]
  change copyWithMacros (macroNames rules) (copyFuel + 1) parent.origin parent.holes []
      parentFresh (.list sourceItems) = _ at rootCopy
  rw [copyAsMany] at rootCopy
  have manyAccepted : copyManyWithMacros (macroNames rules) copyFuel parent.origin
      parent.holes [] parentFresh sourceItems = some (copiedItems, parentFinal) := by
    cases manyResult : copyManyWithMacros (macroNames rules) copyFuel parent.origin
        parent.holes [] parentFresh sourceItems with
    | none => simp [manyResult] at rootCopy
    | some result =>
        rcases result with ⟨manyItems, manyFinal⟩
        have pairEq : manyItems = copiedItems ∧ manyFinal = parentFinal := by
          simpa [manyResult] using rootCopy
        rcases pairEq with ⟨rfl, rfl⟩
        rfl
  have copiedHoleSite : TreeSubtree holeArgument parentOutput := by
    rw [outputShape]
    exact copyManyWithMacros_hole_atom_output_subtree (macroNames rules) parent.origin
      parentFresh copyFuel parent.holes [] before suffix copiedItems holeHead holeArgument
      parentFinal rfl holeFound (by simpa [sourceShape] using manyAccepted)
  have sourceMember : .atom holeHead ∈ sourceItems := by
    rw [sourceShape]
    exact mem_append_cons_self before suffix (.atom holeHead)
  have templateSite : TreeSubtree (.atom holeHead) parent.template := by
    rw [templateShape]
    exact .child (.refl _) (.listMember (.atom holeHead) sourceItems sourceMember)
  exact parent.hole_expression_child_rank_edge graphFuel rules copyFuel parentFresh
    child holeHead templateSite holeFound copiedHoleSite childSubtree index tail
    dependencies edges ranks parsed dependencyCheck graphAccepted ranksAccepted

theorem RootExpansionEvidence.atom_list_hole_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (copyFuel parentFresh : Nat) {parentInput parentOutput : Tree}
    {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    {sourceItems copiedItems : List Tree}
    (templateShape : parent.template = .list sourceItems)
    (outputShape : parentOutput = .list copiedItems)
    (copies : AtomListCopies parent.origin parent.holes [] sourceItems copiedItems)
    (index : Nat)
    (holeHead : Atom) (holeArgument : Tree)
    (sourceAt : sourceItems.get? index = some (.atom holeHead))
    (holeFound : lookup holeHead.name parent.holes = some holeArgument)
    (childSubtree : TreeSubtree childInput holeArgument)
    (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule = some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have sourceMember : .atom holeHead ∈ sourceItems :=
    rootCopyTree_mem_of_get?_some sourceAt
  have renameMiss : lookup holeHead.name ([] : Renames) = none := rfl
  have copiedMember := copies.mem_of_hole holeHead holeArgument sourceMember renameMiss holeFound
  have argumentInOutput : TreeSubtree holeArgument (.list copiedItems) :=
    .child (.refl _) (.listMember holeArgument copiedItems copiedMember)
  have copiedHoleSite : TreeSubtree holeArgument parentOutput := by
    rw [outputShape]
    exact argumentInOutput
  have templateSite : TreeSubtree (.atom holeHead) parent.template := by
    rw [templateShape]
    exact .child (.refl _) (.listMember (.atom holeHead) sourceItems sourceMember)
  exact parent.hole_expression_child_rank_edge graphFuel rules copyFuel parentFresh
    child holeHead templateSite holeFound copiedHoleSite childSubtree index tail
    dependencies edges ranks parsed dependencyCheck graphAccepted ranksAccepted

/-- A literal root call in a checked parent template is connected to the
    checked graph edge for the next root expansion. The argument syntax may
    be arbitrary: the copier preserves its list length, while the child's
    successful rule match identifies the same head name and arity. -/
theorem RootExpansionEvidence.root_template_call_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (copyFuel fresh : Nat) {parentInput copiedRoot : Tree} {parentFresh : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) fresh parentInput copiedRoot
      parentFresh)
    {childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFresh copiedRoot childOutput childFresh)
    {head : Atom} {arguments : List Tree}
    (templateShape : parent.template = .list (.atom head :: arguments))
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name parent.holes = none)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have parentAccepted := parent.copied
  rw [templateShape] at parentAccepted
  obtain ⟨copiedArguments, argumentsAccepted, copiedShape⟩ :=
    copyWithMacros_template_macro_call_parts (macroNames rules) copyFuel parent.origin
      fresh parentFresh parent.holes [] head arguments copiedRoot known headNotHole
      parentAccepted
  have argumentsLength := copyManyWithMacros_preserves_length (macroNames rules)
    copyFuel parent.origin parent.holes [] fresh arguments copiedArguments parentFresh
    argumentsAccepted
  obtain ⟨childRuleName, childArity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule copiedRoot child.holes child.template child.matched
  have shapesEq : Tree.list (.atom childHead :: childArguments) =
      Tree.list (.atom {head with origin := some parent.origin} :: copiedArguments) :=
    childInputShape.symm.trans copiedShape
  injection shapesEq with itemsEq
  injection itemsEq with childHeadEq childArgumentsEq
  have childRuleNameEq : childRuleName = head.name := by
    calc
      childRuleName = childHead.name := childNameMatch.symm
      _ = head.name := by
        cases childHeadEq
        rfl
  have childArityEq : childArity = arguments.length := by
    have childLength : childArguments.length = arguments.length := by
      rw [childArgumentsEq, argumentsLength]
    omega
  obtain ⟨candidate, candidateFound⟩ :=
    findRule_of_member_signature childRuleName childArity 0 rules child.origin child.rule
      child.member childSignature
  have candidateMember := findRule_mem_targetsOfSignature childRuleName childArity 0
    rules candidate candidateFound
  rw [childRuleNameEq, childArityEq] at candidateMember
  have headNotInHoles : head.name ∉ parent.holes.map Prod.fst := by
    intro member
    have found := lookup_isSome_of_mem_keys head.name parent.holes member
    rw [headNotHole] at found
    simp at found
  have templateCall : StaticCall rules (parent.holes.map Prod.fst)
      parent.template candidate := by
    rw [templateShape]
    exact .direct headNotInHoles candidateMember
  have graphEdge := staticCall_template_graphRows_edge graphFuel rules index parent.origin
    parent.rule tail (parent.holes.map Prod.fst) parent.template candidate edges
    templateCall parsed dependencyCheck graphAccepted
  exact ⟨candidate, graphEdge, checkRanks_decreases ranksAccepted graphEdge⟩

/-- The root-call case of `root_template_call_child_rank_edge` does not need
    the next macro invocation to match successfully. Every static candidate
    at a literal macro call copied from the root template already has a
    checked edge, including candidates whose patterns will later fail. -/
theorem RootExpansionEvidence.literal_root_call_target_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (copyFuel parentFresh : Nat) {parentInput parentOutput : Tree}
    {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {head : Atom} {arguments : List Tree}
    (templateShape : parent.template = .list (.atom head :: arguments))
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name parent.holes = none)
    (target : Nat)
    (targetMember : target ∈ targetsOfSignature head.name arguments.length 0 rules)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  have copiedAccepted := parent.copied
  rw [templateShape] at copiedAccepted
  obtain ⟨_copiedArguments, _outputShape, sourceCall, _outputCall⟩ :=
    copyWithMacros_literal_macro_call_static_calls (macroNames rules) copyFuel
      parent.origin parentFresh rules parent.holes [] head arguments parentOutput
      parentFinal target known (by simp [headNotHole]) targetMember copiedAccepted
  have templateCall : StaticCall rules (parent.holes.map Prod.fst)
      parent.template target := by
    rw [templateShape]
    exact sourceCall
  have graphEdge := staticCall_template_graphRows_edge graphFuel rules index
    parent.origin parent.rule tail (parent.holes.map Prod.fst) parent.template target
    edges templateCall parsed dependencyCheck graphAccepted
  exact ⟨graphEdge, checkRanks_decreases ranksAccepted graphEdge⟩

/-- Lift the existing arbitrary-depth ordinary-list call-site proof directly
    from a parent root-copy certificate. The caller no longer supplies a
    detached `copyMany` result: it is extracted from the accepted root copy.
    Special lambda/let/match dispatches remain separate constructors and are
    not covered by this ordinary-list case. -/
theorem RootExpansionEvidence.literal_call_site_rank_edge
    (graphFuel copyFuel : Nat) (rules : List (Nat × Tree))
    (index childOrigin : Nat) (tail : List (Nat × Tree))
    (cost fresh : Nat)
    {parentInput : Tree} {copiedItems : List Tree} {parentFresh : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + cost + 1) fresh parentInput
      (.list copiedItems) parentFresh)
    {head : Atom} {arguments items : List Tree}
    (site : MacroTermination.LiteralCallSite (macroNames rules) head arguments items cost)
    (templateShape : parent.template = .list items)
    (headSafe : counterNeutralListHead (macroNames rules) items = true)
    (known : (macroNames rules).contains head.name = true)
    (notHole : head.name ∉ parent.holes.map Prod.fst)
    (childRule : Tree) (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (childMember : (childOrigin, childRule) ∈ rules)
    (copiedChildMatches : ∀ copiedOutput copiedBefore copiedCall copiedAfter,
      copiedOutput = copiedBefore ++ copiedCall :: copiedAfter →
      ∃ childHoles childTemplate,
        matchRule childRule copiedCall = some (childHoles, childTemplate))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ childTarget, rank ranks childTarget < rank ranks index := by
  have parentAccepted := parent.copied
  rw [templateShape] at parentAccepted
  have ordinaryCopy := copyNeutralList_uses_copyMany (macroNames rules)
    (copyFuel + cost) parent.origin parent.holes [] fresh items headSafe
  change (operations (macroNames rules) ((copyFuel + cost) + 1)).copy parent.origin
      parent.holes [] fresh (.list items) =
    some (.list copiedItems, parentFresh) at parentAccepted
  rw [ordinaryCopy] at parentAccepted
  have outerCopied : copyManyWithMacros (macroNames rules) (copyFuel + cost)
      parent.origin parent.holes [] fresh items = some (copiedItems, parentFresh) := by
    cases result : (operations (macroNames rules) (copyFuel + cost)).copyMany
        parent.origin parent.holes [] fresh items with
    | none => simp [result] at parentAccepted
    | some pair =>
        rcases pair with ⟨actualItems, actualFresh⟩
        have pairEq : (Tree.list actualItems, actualFresh) =
            (Tree.list copiedItems, parentFresh) := by
          simpa [result] using parentAccepted
        have itemsEq : actualItems = copiedItems := by
          injection pairEq with treeEq freshEq
          exact Tree.list.inj treeEq
        have freshEq : actualFresh = parentFresh := by
          injection pairEq
        rw [itemsEq, freshEq] at result
        simpa [copyManyWithMacros] using result
  have headNotHole : lookup head.name parent.holes = none := by
    cases found : lookup head.name parent.holes with
    | none => rfl
    | some argument =>
        have member := lookup_some_implies_mem_keys head.name parent.holes argument found
        exact False.elim (notHole member)
  have lookupNone : (lookup head.name parent.holes).isNone = true := by
    simp [headNotHole]
  have parsed' : parameters parent.rule =
      some (parent.holes.map Prod.fst, Tree.list items) := by
    simpa [templateShape] using parsed
  have dependencyCheck' : calls graphFuel rules (parent.holes.map Prod.fst)
      (Tree.list items) = some dependencies := by
    simpa [templateShape] using dependencyCheck
  obtain ⟨childTarget, _templateCall⟩ :=
    MacroTermination.literal_call_site_rank_decreases graphFuel copyFuel rules index
      parent.origin childOrigin parent.origin fresh parentFresh parent.rule tail
      (parent.holes.map Prod.fst) head arguments items copiedItems cost site childRule
      parent.holes [] dependencies edges ranks known notHole lookupNone parsed' outerCopied
      childMember copiedChildMatches dependencyCheck' graphAccepted ranksAccepted
  exact ⟨childTarget, _templateCall⟩

/-- A literal template call receives an explicit lineage node even though
    `Atom.origin` stores only the most recent rule index. The previous marker
    on the template atom is retained in the lineage as its parent history. -/
theorem RootExpansionEvidence.root_template_call_lineage
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    {head : Atom} {arguments : List Tree}
    (templateShape : evidence.template = .list (.atom head :: arguments))
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name evidence.holes = none) :
    ∃ copiedArguments lineage,
      output = .list (.atom {head with origin := some evidence.origin} :: copiedArguments) ∧
      lineage = CallLineage.literal evidence.origin (callOriginOf head) ∧
      CallLineage.visibleOrigin lineage =
        callOriginOf {head with origin := some evidence.origin} := by
  obtain ⟨copiedArguments, outputShape, _visibleOrigin⟩ :=
    evidence.root_template_call_origin templateShape known headNotHole
  refine ⟨copiedArguments, CallLineage.literal evidence.origin (callOriginOf head),
    outputShape, rfl, ?_⟩
  simp [CallLineage.visibleOrigin, callOriginOf]

/-- The root-call origin proof does not depend on argument shape when the
    recursive argument-copy operation already preserves origins. This is the
    interface for lambda, let, match, and nested-call argument trees. -/
theorem RootExpansionEvidence.root_template_call_origins_valid_of_argument_copies
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    {copyFuel : Nat} (fuelEq : fuel = copyFuel + 1)
    {head : Atom} {arguments : List Tree}
    (templateShape : evidence.template = .list (.atom head :: arguments))
    (inputValid : TreeOriginsValid rules input)
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name evidence.holes = none)
    (argumentsCopyValid : ∀ copiedArguments,
      copyManyWithMacros (macroNames rules) copyFuel evidence.origin evidence.holes []
        fresh arguments = some (copiedArguments, final) →
        TreeListOriginsValid rules copiedArguments) :
    TreeOriginsValid rules output := by
  have accepted :
      copyWithMacros (macroNames rules) (copyFuel + 1) evidence.origin evidence.holes []
        fresh (.list (.atom head :: arguments)) = some (output, final) := by
    simpa only [fuelEq, templateShape] using evidence.copied
  exact copyWithMacros_macro_call_origins_valid (macroNames rules) copyFuel
    evidence.origin fresh rules evidence.holes [] head arguments output final known
    headNotHole (evidence.holes_origins_valid inputValid) evidence.copy_origin_valid
    argumentsCopyValid accepted

/-- Origin validity for a root template macro call with atomic arguments is
    derivable directly from a valid selected input: matched holes inherit
    origins from that input, and the generated head is owned by the rule in
    the expansion certificate. -/
theorem RootExpansionEvidence.root_template_call_origins_valid_of_atomic_arguments
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    {head : Atom} {arguments : List Tree}
    (templateShape : evidence.template = .list (.atom head :: arguments))
    (templateValid : TreeOriginsValid rules evidence.template)
    (inputValid : TreeOriginsValid rules input)
    (known : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name evidence.holes = none)
    (allAtoms : ∀ tree, tree ∈ arguments → ∃ atom, tree = .atom atom) :
    TreeOriginsValid rules output := by
  cases fuel with
  | zero =>
      have impossible := evidence.copied
      simp [copyWithMacros, operations] at impossible
  | succ copyFuel =>
      have templateValid' : TreeOriginsValid rules (.list (.atom head :: arguments)) := by
        simpa [templateShape] using templateValid
      have argumentsValid : ∀ atom, .atom atom ∈ arguments → AtomOriginValid rules atom := by
        intro atom member
        have atomValid : TreeOriginsValid rules (.atom atom) :=
          templateValid'.subtree
            (.listMember (.atom atom) (.atom head :: arguments)
              (List.mem_cons_of_mem _ member))
        exact atomValid atom (.here atom)
      have argumentsCopyValid : ∀ copiedArguments,
          copyManyWithMacros (macroNames rules) copyFuel evidence.origin evidence.holes []
            fresh arguments = some (copiedArguments, final) →
          TreeListOriginsValid rules copiedArguments := by
        intro copiedArguments copiedAccepted
        exact copyMany_atom_list_success_origins_valid_any_fuel (macroNames rules)
          copyFuel evidence.origin fresh rules evidence.holes [] arguments copiedArguments final
          allAtoms argumentsValid (evidence.holes_origins_valid inputValid)
          evidence.copy_origin_valid copiedAccepted
      exact evidence.root_template_call_origins_valid_of_argument_copies
        (copyFuel := copyFuel) (by omega) templateShape inputValid known headNotHole
        argumentsCopyValid

theorem RootExpansionEvidence.fuel_positive
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    0 < fuel := by
  cases fuel with
  | zero =>
      have copied := evidence.copied
      simp [copyWithMacros, operations] at copied
  | succ n => omega

theorem RootExpansionEvidence.exists_ofProgressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (accepted : tryRoot rules fuel fresh input =
      .progressed output final) :
    ∃ evidence : RootExpansionEvidence rules fuel fresh input output final, True := by
  have acceptedWithMacros :
      tryRootWithMacros (macroNames rules) rules fuel fresh input =
        .progressed output final := by
    simpa [tryRoot] using accepted
  obtain ⟨beforeRows, origin, rule, holes, template, afterRows,
      split, _priorMisses, matched, copied⟩ :=
    tryRootWithMacros_progressed_first_match (macroNames rules) rules fuel fresh
      input output final acceptedWithMacros
  have member : (origin, rule) ∈ rules := by
    rw [split]
    exact List.mem_append_of_mem_right beforeRows (by simp)
  exact ⟨{ accepted, origin, rule, holes, template, member, matched, copied }, trivial⟩

noncomputable def RootExpansionEvidence.ofProgressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (input output : Tree) (final : Nat)
    (accepted : tryRoot rules fuel fresh input =
      .progressed output final) :
    RootExpansionEvidence rules fuel fresh input output final :=
  Classical.choose (RootExpansionEvidence.exists_ofProgressed
    rules fuel fresh input output final accepted)


/- A proof-oriented child-search relation.  Unlike the executable partial
   function, this relation exposes the two recursive cases needed by the C
   step simulation proof. -/
inductive StepItemsEvidence (rules : List (Nat × Tree))
    (fuel fresh : Nat) : List Tree → StepResult → Prop where
  | head {head tail output final} :
      stepAtStructural rules fuel fresh head = .progressed output final →
      StepItemsEvidence rules fuel fresh (head :: tail)
        (.progressed (.list (output :: tail)) final)
  | tail {head tail tailOutput final} :
      stepAtStructural rules fuel fresh head = .noRedex →
      StepItemsEvidence rules fuel fresh tail
        (.progressed (.list tailOutput) final) →
      StepItemsEvidence rules fuel fresh (head :: tail)
        (.progressed (.list (head :: tailOutput)) final)

theorem stepAtRootResult_progressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : tryRoot rules fuel fresh input = .progressed output final) :
    stepAtRootResult rules fuel fresh input = .progressed output final := by
  simp [stepAtRootResult, root]

theorem stepItemsEvidence_sound
    {rules : List (Nat × Tree)} {fuel fresh : Nat}
    {trees : List Tree} {result : StepResult}
    (evidence : StepItemsEvidence rules fuel fresh trees result) :
    stepItemsStructural rules fuel fresh trees = result := by
  induction evidence with
  | head step =>
      unfold stepItemsStructural
      rw [step]
  | tail noRedex tail ih =>
      unfold stepItemsStructural
      rw [noRedex, ih]

theorem stepAtStructural_list_of_child_evidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat)
    (trees : List Tree) (result : StepResult)
    (rootNoRedex : tryRoot rules fuel fresh (.list trees) = .noRedex)
    (evidence : StepItemsEvidence rules fuel fresh trees result) :
    stepAtStructural rules fuel fresh (.list trees) = result := by
  rw [stepAtStructural.eq_2]
  simp [stepAtRootResult, rootNoRedex]
  exact stepItemsEvidence_sound evidence

theorem stepAtStructural_root_progressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : tryRoot rules fuel fresh input = .progressed output final) :
    stepAtStructural rules fuel fresh input = .progressed output final := by
  cases input with
  | atom atom =>
      rw [stepAtStructural.eq_1]
      simp [stepAtRootResult, root]
  | list items =>
      rw [stepAtStructural.eq_2]
      simp [stepAtRootResult, root]

inductive StepAtEvidence (rules : List (Nat × Tree)) (fuel fresh : Nat) :
    Tree → StepResult → Prop where
  | root {input : Tree} {result : StepResult} :
      result ≠ .noRedex →
      stepAtRootResult rules fuel fresh input = result →
      StepAtEvidence rules fuel fresh input result
  | children {items : List Tree} {result : StepResult} :
      tryRoot rules fuel fresh (.list items) = .noRedex →
      StepItemsEvidence rules fuel fresh items result →
      StepAtEvidence rules fuel fresh (.list items) result

theorem stepAtEvidence_sound
    {rules : List (Nat × Tree)} {fuel fresh : Nat}
    {tree : Tree} {result : StepResult}
    (evidence : StepAtEvidence rules fuel fresh tree result) :
    stepAtStructural rules fuel fresh tree = result := by
  cases evidence with
  | root notNoRedex root =>
      cases tree with
      | atom atom =>
          rw [stepAtStructural.eq_1]
          cases h : stepAtRootResult rules fuel fresh (.atom atom) with
          | progressed pair => simp [h] at root ⊢; exact root
          | failed => simp [h] at root ⊢; exact root
          | noRedex => simp [h] at root ⊢; exact root
      | list items =>
          rw [stepAtStructural.eq_2]
          cases h : stepAtRootResult rules fuel fresh (.list items) with
          | progressed pair => simp [h] at root ⊢; exact root
          | failed => simp [h] at root ⊢; exact root
          | noRedex =>
              have resultNoRedex : result = .noRedex := by
                simpa [h] using root.symm
              exact False.elim (notNoRedex resultNoRedex)
  | children noRedex children =>
      exact stepAtStructural_list_of_child_evidence rules fuel fresh _ _
        noRedex children

theorem cStep_of_stepAt_progressed (rules : List (Nat × Tree))
    (fuel fresh : Nat) (tree output : Tree) (final : Nat)
    (progressed : stepAtStructural rules (fuel + 1) fresh tree =
      .progressed output final) :
    CStep rules ⟨fuel + 1, fresh, tree⟩ ⟨fuel, final, output⟩ := by
  refine ⟨output, final, ?_, progressed, rfl⟩
  rfl

theorem cStep_of_root_progressed
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input output : Tree)
    (final : Nat)
    (root : tryRoot rules (fuel + 1) fresh input = .progressed output final) :
    CStep rules
      ⟨fuel + 1, fresh, input⟩
      ⟨fuel, final, output⟩ := by
  apply cStep_of_stepAt_progressed rules (fuel := fuel) (fresh := fresh)
    (tree := input) (output := output) (final := final)
  exact stepAtStructural_root_progressed rules (fuel + 1) fresh input output final root

theorem RootExpansionEvidence.cStep_succ
    (evidence : RootExpansionEvidence rules (fuel + 1) fresh input output final) :
    CStep rules ⟨fuel + 1, fresh, input⟩ ⟨fuel, final, output⟩ :=
  cStep_of_root_progressed rules fuel fresh input output final evidence.accepted

theorem cStep_of_evidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (tree output : Tree)
    (final : Nat)
    (evidence : StepAtEvidence rules (fuel + 1) fresh tree
      (.progressed output final)) :
    CStep rules ⟨fuel + 1, fresh, tree⟩ ⟨fuel, final, output⟩ := by
  exact cStep_of_stepAt_progressed rules fuel fresh tree output final
    (stepAtEvidence_sound evidence)


theorem cStep_fuel_decreases (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target) :
    target.fuel < source.fuel := by
  rcases step with ⟨output, final, fuelEq, _, _⟩
  omega

theorem stepItemsStructural_progressed_output_list
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (trees : List Tree)
    (output : Tree) (final : Nat)
    (accepted : stepItemsStructural rules fuel fresh trees =
      .progressed output final) :
    ∃ items, output = .list items := by
  induction trees generalizing output final with
  | nil => simp [stepItemsStructural] at accepted
  | cons head tail ih =>
      cases headStep : stepAtStructural rules fuel fresh head with
      | progressed headOutput middle =>
          cases output with
          | atom atom => simp [stepItemsStructural, headStep] at accepted
          | list items => exact ⟨items, rfl⟩
      | failed => simp [stepItemsStructural, headStep] at accepted
      | noRedex =>
          cases tailStep : stepItemsStructural rules fuel fresh tail with
          | progressed tailOutput middle =>
              obtain ⟨items, tailOutputEq⟩ := ih tailOutput middle tailStep
              subst tailOutput
              cases output with
              | atom atom => simp [stepItemsStructural, headStep, tailStep] at accepted
              | list items => exact ⟨items, rfl⟩
          | failed => simp [stepItemsStructural, headStep, tailStep] at accepted
          | noRedex => simp [stepItemsStructural, headStep, tailStep] at accepted

/- A successful structural step is rooted in exactly one successful C macro
copy. This relation records the root certificate and the list context that
rebuilds the enclosing tree. -/
/- Exact paths complement `TreeSubtree`, whose membership-based presentation
   can identify a shape without distinguishing duplicated siblings. -/
inductive TreeAtPath : Tree → List Nat → Tree → Prop where
  | root (tree : Tree) : TreeAtPath tree [] tree
  | child {items : List Tree} {index : Nat} {child : Tree}
      {path : List Nat} {subtree : Tree} :
      items.get? index = some child → TreeAtPath child path subtree →
      TreeAtPath (.list items) (index :: path) subtree

private theorem tree_mem_of_get?_some {items : List Tree} {index : Nat} {item : Tree}
    (found : items.get? index = some item) : item ∈ items := by
  induction items generalizing index with
  | nil => simp at found
  | cons head tail ih =>
      cases index with
      | zero => simp at found; subst item; simp
      | succ index => simp at found; exact List.mem_cons_of_mem _ (ih found)

theorem TreeAtPath.treeNodeCount_le {tree subtree : Tree} {path : List Nat}
    (located : TreeAtPath tree path subtree) : treeNodeCount subtree ≤ treeNodeCount tree := by
  induction located with
  | root tree => exact Nat.le_refl _
  | @child items index child path subtree found inner ih =>
      have childMember : child ∈ items := tree_mem_of_get?_some found
      have childEdge : TreeChild child (.list items) := .listMember child items childMember
      exact Nat.le_trans ih (Nat.le_of_lt (treeChild_nodeCount_decreases childEdge))

theorem TreeAtPath.treeNodeCount_lt_of_nonempty {tree subtree : Tree} {path : List Nat}
    (located : TreeAtPath tree path subtree) (nonempty : path ≠ []) :
    treeNodeCount subtree < treeNodeCount tree := by
  cases located with
  | root tree => cases nonempty rfl
  | @child items index child path subtree found inner =>
      have childMember : child ∈ items := tree_mem_of_get?_some found
      have childEdge : TreeChild child (.list items) := .listMember child items childMember
      have innerBound := inner.treeNodeCount_le
      exact Nat.lt_of_le_of_lt innerBound (treeChild_nodeCount_decreases childEdge)

theorem TreeAtPath.endpoint_unique {tree : Tree} {path : List Nat} {left right : Tree}
    (leftLocated : TreeAtPath tree path left) (rightLocated : TreeAtPath tree path right) :
    left = right := by
  induction leftLocated generalizing right with
  | root tree => cases rightLocated; rfl
  | @child items index child path subtree found inner ih =>
      cases rightLocated with
      | @child _ _ other _ _ otherFound otherInner =>
          have childEq : child = other := Option.some.inj (found.symm.trans otherFound)
          subst child
          exact ih otherInner

abbrev CallLineageMap (tree : Tree) :=
  ∀ (path : List Nat) (head : Atom) (arguments : List Tree),
    TreeAtPath tree path (.list (.atom head :: arguments)) → CallLineage

/-- Atom-level ancestry is needed in addition to call-level ancestry: a later
    structural context can combine a copied head atom with arguments that
    were already present around the expansion site. Exact paths distinguish
    duplicated atom occurrences. -/
abbrev AtomLineageMap (tree : Tree) :=
  ∀ (path : List Nat) (atom : Atom), TreeAtPath tree path (.atom atom) → CallLineage

def AtomLineageMap.VisibleOriginsMatch {tree : Tree} (lineages : AtomLineageMap tree) : Prop :=
  ∀ (path : List Nat) (atom : Atom) (located : TreeAtPath tree path (.atom atom)),
    (lineages path atom located).visibleOrigin = callOriginOf atom

/-- A lineage map covers every call-shaped occurrence at its exact syntax
    path. Paths are essential here: two copies of one hole argument may have
    the same tree and lineage but remain separate pending call occurrences. -/
def CallLineageMap.CoversCalls {tree : Tree} (lineages : CallLineageMap tree) : Prop :=
  ∀ (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath tree path (.list (.atom head :: arguments))),
      CallLineage.visibleOrigin (lineages path head arguments located) = callOriginOf head

def CallLineage.ofHeadOrigin (head : Atom) : CallLineage :=
  match head.origin with
  | none => .initial
  | some owner => .literal owner .initial

theorem CallLineage.visibleOrigin_ofHeadOrigin (head : Atom) :
    CallLineage.visibleOrigin (CallLineage.ofHeadOrigin head) = callOriginOf head := by
  cases origin : head.origin <;> simp [CallLineage.ofHeadOrigin, CallLineage.visibleOrigin,
    callOriginOf, origin]

def AtomLineageMap.ofHeadOrigins (tree : Tree) : AtomLineageMap tree :=
  fun _ atom _ => CallLineage.ofHeadOrigin atom

def AtomLineageMap.expandedByMap {tree : Tree} (owner : Nat)
    (lineages : AtomLineageMap tree) : AtomLineageMap tree :=
  fun path atom located => .expandedBy owner (lineages path atom located)

theorem AtomLineageMap.expandedByMap_visibleOrigin {tree : Tree} (owner : Nat)
    (lineages : AtomLineageMap tree) (path : List Nat) (atom : Atom)
    (located : TreeAtPath tree path (.atom atom)) :
    (lineages.expandedByMap owner path atom located).visibleOrigin =
      (lineages path atom located).visibleOrigin := rfl

theorem AtomLineageMap.expandedByMap_visibleOriginsMatch {tree : Tree} (owner : Nat)
    (lineages : AtomLineageMap tree)
    (covered : AtomLineageMap.VisibleOriginsMatch lineages) :
    AtomLineageMap.VisibleOriginsMatch (lineages.expandedByMap owner) := by
  intro path atom located
  simp [AtomLineageMap.expandedByMap, CallLineage.visibleOrigin,
    covered path atom located]

theorem AtomLineageMap.ofHeadOrigins_visibleOriginsMatch (tree : Tree) :
    AtomLineageMap.VisibleOriginsMatch (AtomLineageMap.ofHeadOrigins tree) := by
  intro path atom located
  exact CallLineage.visibleOrigin_ofHeadOrigin atom

/-- Build output atom ancestry for a single copy operation. Literal and
    renamed atoms retain the source head's visible ancestry while recording
    the current copier; a hole substitution transports the supplied map of
    the exact captured argument and records that it passed through this
    copier. -/
theorem AtomCopyProvenance.exists_outputLineages {copyOrigin : Nat}
    {holes : Holes} {renames : Renames} {source : Atom} {copied : Tree}
    (provenance : AtomCopyProvenance copyOrigin holes renames source copied)
    (sourceLineage : CallLineage)
    (sourceVisible : sourceLineage.visibleOrigin = callOriginOf source)
    (argumentLineages : ∀ argument, lookup source.name holes = some argument →
      AtomLineageMap argument)
    (argumentOriginsMatch : ∀ argument (found : lookup source.name holes = some argument),
      AtomLineageMap.VisibleOriginsMatch (argumentLineages argument found)) :
    ∃ outputLineages : AtomLineageMap copied,
      AtomLineageMap.VisibleOriginsMatch outputLineages := by
  cases provenance with
  | renamed replacement renamed =>
      let outputLineages : AtomLineageMap
          (.atom ⟨replacement.name, source.origin, replacement.token⟩) :=
        fun _ _ _ => .expandedBy copyOrigin sourceLineage
      refine ⟨outputLineages, ?_⟩
      intro path atom located
      cases path with
      | nil =>
          cases located
          simp [outputLineages, AtomLineageMap.expandedByMap,
            CallLineage.visibleOrigin, sourceVisible, callOriginOf]
      | cons index rest => cases located
  | inherited argument renameMiss found =>
      let outputLineages : AtomLineageMap copied :=
        (argumentLineages copied found).expandedByMap copyOrigin
      refine ⟨outputLineages, ?_⟩
      exact AtomLineageMap.expandedByMap_visibleOriginsMatch copyOrigin
        (argumentLineages copied found) (argumentOriginsMatch copied found)
  | templateAtom renameMiss holeMiss =>
      let outputAtom : Atom := { source with origin := some copyOrigin }
      let outputLineages : AtomLineageMap (.atom outputAtom) :=
        fun _ _ _ => .expandedBy copyOrigin (.literal copyOrigin sourceLineage.visibleOrigin)
      refine ⟨outputLineages, ?_⟩
      intro path atom located
      cases path with
      | nil =>
          cases located
          simp [outputLineages, outputAtom, CallLineage.visibleOrigin, callOriginOf]
      | cons index rest => cases located

/-- Turn atom-copy evidence for a list into occurrence-indexed maps for each
    copied child. Hole branches receive the lineage map of the exact source
    argument; repeated holes therefore get the same ancestry at separate
    output indices without merging their occurrences. -/
theorem AtomListCopies.exists_childLineages {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (sourceLineages : ∀ (index : Nat) (head : Atom),
      source.get? index = some (.atom head) → CallLineage)
    (sourceOriginsMatch : ∀ (index : Nat) (head : Atom)
      (found : source.get? index = some (.atom head)),
      (sourceLineages index head found).visibleOrigin = callOriginOf head)
    (argumentLineages : ∀ (index : Nat) (head : Atom) (argument : Tree),
      source.get? index = some (.atom head) → lookup head.name holes = some argument →
        AtomLineageMap argument)
    (argumentOriginsMatch : ∀ (index : Nat) (head : Atom) (argument : Tree)
      (sourceFound : source.get? index = some (.atom head))
      (holeFound : lookup head.name holes = some argument),
      AtomLineageMap.VisibleOriginsMatch
        (argumentLineages index head argument sourceFound holeFound)) :
    ∃ childLineages : ∀ (index : Nat) (child : Tree),
        copied.get? index = some child → AtomLineageMap child,
      ∀ (index : Nat) (child : Tree) (found : copied.get? index = some child),
        AtomLineageMap.VisibleOriginsMatch (childLineages index child found) := by
  induction copies with
  | nil =>
      refine ⟨fun index child found => ?_, ?_⟩
      · simp at found
      · intro index child found
        simp at found
  | @cons head copiedHead tail copiedTail headProvenance tailCopies ih =>
      have headSource : (.atom head :: tail).get? 0 = some (.atom head) := rfl
      obtain ⟨headLineages, headMatches⟩ := headProvenance.exists_outputLineages
        (sourceLineages 0 head headSource) (sourceOriginsMatch 0 head headSource)
        (fun argument holeFound => argumentLineages 0 head argument headSource holeFound)
        (fun argument holeFound =>
          argumentOriginsMatch 0 head argument headSource holeFound)
      let tailSourceLineages : ∀ (index : Nat) (tailHead : Atom),
          tail.get? index = some (.atom tailHead) → CallLineage := fun index tailHead found =>
        sourceLineages (index + 1) tailHead (by simp [List.get?]; exact found)
      have tailSourceOriginsMatch : ∀ (index : Nat) (tailHead : Atom)
          (found : tail.get? index = some (.atom tailHead)),
          (tailSourceLineages index tailHead found).visibleOrigin = callOriginOf tailHead := by
        intro index tailHead found
        simpa [tailSourceLineages] using
          sourceOriginsMatch (index + 1) tailHead (by simp [List.get?]; exact found)
      let tailArgumentLineages : ∀ (index : Nat) (tailHead : Atom) (argument : Tree),
          tail.get? index = some (.atom tailHead) →
          lookup tailHead.name holes = some argument → AtomLineageMap argument :=
        fun index tailHead argument found holeFound =>
          argumentLineages (index + 1) tailHead argument
            (by simp [List.get?]; exact found) holeFound
      have tailArgumentOriginsMatch : ∀ (index : Nat) (tailHead : Atom) (argument : Tree)
          (sourceFound : tail.get? index = some (.atom tailHead))
          (holeFound : lookup tailHead.name holes = some argument),
          AtomLineageMap.VisibleOriginsMatch
            (tailArgumentLineages index tailHead argument sourceFound holeFound) := by
        intro index tailHead argument sourceFound holeFound
        simpa [tailArgumentLineages] using
          argumentOriginsMatch (index + 1) tailHead argument
            (by simp [List.get?]; exact sourceFound) holeFound
      obtain ⟨tailLineages, tailMatches⟩ := ih tailSourceLineages
        tailSourceOriginsMatch tailArgumentLineages tailArgumentOriginsMatch
      let childLineages : ∀ (index : Nat) (child : Tree),
          (copiedHead :: copiedTail).get? index = some child → AtomLineageMap child := by
        intro index child found
        cases index with
        | zero =>
            have childEq : copiedHead = child := by simpa using found
            subst child
            exact headLineages
        | succ index =>
            exact tailLineages index child (by simpa using found)
      refine ⟨childLineages, ?_⟩
      intro index child found
      cases index with
      | zero =>
          have childEq : copiedHead = child := by simpa using found
          subst child
          exact headMatches
      | succ index =>
      exact tailMatches index child (by simpa using found)

/-- The initial map can be constructed directly from the visible origins on
    atoms. For an unexpanded input tree every call head has `origin = none`,
    so this assigns `.initial`; later copy steps use the richer map carried
    across the state transition. -/

def CallLineageMap.ofHeadOrigins (tree : Tree) : CallLineageMap tree :=
  fun _ head _ _ => CallLineage.ofHeadOrigin head

/- Record the latest expansion while retaining the full earlier lineage.
   Unlike rebuilding from `Atom.origin`, this operation does not discard
   parents introduced by previous hole substitutions. -/
def CallLineageMap.expandedByMap {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree) : CallLineageMap tree :=
  fun path head arguments located =>
    .expandedBy owner (lineages path head arguments located)

theorem CallLineageMap.expandedByMap_coversCalls {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree)
    (covered : CallLineageMap.CoversCalls lineages) :
    CallLineageMap.CoversCalls (lineages.expandedByMap owner) := by
  intro path head arguments located
  simp [CallLineageMap.expandedByMap, CallLineage.visibleOrigin,
    covered path head arguments located]

theorem CallLineageMap.expandedByMap_immediateOwner {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree) (path : List Nat) (head : Atom)
    (arguments : List Tree)
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    (lineages.expandedByMap owner path head arguments located).immediateOwner = some owner := rfl

theorem CallLineageMap.expandedByMap_visibleOrigin {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree) (path : List Nat) (head : Atom)
    (arguments : List Tree)
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    (lineages.expandedByMap owner path head arguments located).visibleOrigin =
      (lineages path head arguments located).visibleOrigin := rfl

def CallLineageMap.expandedBy (owner : Nat) (tree : Tree) : CallLineageMap tree :=
  (CallLineageMap.ofHeadOrigins tree).expandedByMap owner

theorem CallLineageMap.ofHeadOrigins_coversCalls (tree : Tree) :
    CallLineageMap.CoversCalls (CallLineageMap.ofHeadOrigins tree) := by
  intro path head arguments located
  exact CallLineage.visibleOrigin_ofHeadOrigin head

/-- Expansion state paired with an occurrence-indexed call lineage map.
    Keeping the map beside the machine state preserves ancestry that cannot be
    recovered from `Atom.origin` after one or more hole substitutions. -/
structure ExpansionStateWithLineage where
  execution : ExpansionState
  lineages : CallLineageMap execution.tree
  atomLineages : AtomLineageMap execution.tree
  covered : CallLineageMap.CoversCalls lineages
  atomOriginsMatch : AtomLineageMap.VisibleOriginsMatch atomLineages

/-- The initial lineage state records every source call as initial or by its
    already-present literal origin, and establishes coverage at exact paths. -/
def ExpansionStateWithLineage.initial (state : ExpansionState) :
    ExpansionStateWithLineage :=
  ⟨state, CallLineageMap.ofHeadOrigins state.tree,
    AtomLineageMap.ofHeadOrigins state.tree,
    CallLineageMap.ofHeadOrigins_coversCalls state.tree,
    AtomLineageMap.ofHeadOrigins_visibleOriginsMatch state.tree⟩

def ExpansionStateWithLineage.tree (state : ExpansionStateWithLineage) : Tree :=
  state.execution.tree

def ExpansionStateWithLineage.fuel (state : ExpansionStateWithLineage) : Nat :=
  state.execution.fuel

def ExpansionStateWithLineage.fresh (state : ExpansionStateWithLineage) : Nat :=
  state.execution.fresh

theorem ExpansionStateWithLineage.call_visibleOrigin
    (state : ExpansionStateWithLineage) (path : List Nat) (head : Atom)
    (arguments : List Tree)
    (located : TreeAtPath state.execution.tree path (.list (.atom head :: arguments))) :
    (state.lineages path head arguments located).visibleOrigin = callOriginOf head :=
  state.covered path head arguments located

theorem ExpansionStateWithLineage.atom_visibleOrigin
    (state : ExpansionStateWithLineage) (path : List Nat) (atom : Atom)
    (located : TreeAtPath state.execution.tree path (.atom atom)) :
    (state.atomLineages path atom located).visibleOrigin = callOriginOf atom :=
  state.atomOriginsMatch path atom located

theorem CallLineageMap.expandedBy_coversCalls (owner : Nat) (tree : Tree) :
    CallLineageMap.CoversCalls (CallLineageMap.expandedBy owner tree) := by
  intro path head arguments located
  exact CallLineage.visibleOrigin_ofHeadOrigin head

theorem CallLineageMap.expandedBy_immediateOwner (owner : Nat) (tree : Tree)
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    (CallLineageMap.expandedBy owner tree path head arguments located).immediateOwner =
      some owner := rfl

theorem CallLineageMap.ofHeadOrigins_initial (tree : Tree)
    (unmarked : ∀ (path : List Nat) (head : Atom) (arguments : List Tree),
      TreeAtPath tree path (.list (.atom head :: arguments)) → head.origin = none) :
    ∀ (path : List Nat) (head : Atom) (arguments : List Tree)
      (located : TreeAtPath tree path (.list (.atom head :: arguments))),
      CallLineageMap.ofHeadOrigins tree path head arguments located = .initial := by
  intro path head arguments located
  simp [CallLineageMap.ofHeadOrigins, CallLineage.ofHeadOrigin,
    unmarked path head arguments located]

theorem CallLineageMap.covered_occurrence {tree : Tree}
    {lineages : CallLineageMap tree}
    (covered : CallLineageMap.CoversCalls lineages)
    {path : List Nat} {head : Atom} {arguments : List Tree}
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    CallLineage.visibleOrigin (lineages path head arguments located) = callOriginOf head :=
  covered path head arguments located

/-- Project the lineage map of a call onto one exact argument subtree. The
    `index + 1` offset accounts for the call head at list position zero. -/
def CallLineageMap.callArgument (head : Atom) (arguments : List Tree)
    (lineages : CallLineageMap (.list (.atom head :: arguments)))
    (index : Nat) (argument : Tree)
    (found : arguments.get? index = some argument) : CallLineageMap argument :=
  fun path callHead callArguments located =>
    lineages ((index + 1) :: path) callHead callArguments
      (.child (by simpa using found) located)

theorem CallLineageMap.callArgument_coversCalls (head : Atom) (arguments : List Tree)
    (lineages : CallLineageMap (.list (.atom head :: arguments)))
    (covered : CallLineageMap.CoversCalls lineages)
    (index : Nat) (argument : Tree)
    (found : arguments.get? index = some argument) :
    CallLineageMap.CoversCalls (CallLineageMap.callArgument head arguments
      lineages index argument found) := by
  intro path callHead callArguments located
  exact covered ((index + 1) :: path) callHead callArguments
    (.child (by simpa using found) located)

/-- Attach one concrete hole-copy step to every call occurrence in an
    arbitrary argument tree. Reusing this map at multiple destination paths
    represents duplicated holes without conflating their occurrences. -/
def CallLineageMap.throughHole {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree) : CallLineageMap tree :=
  fun path head arguments located =>
    .throughHole owner (lineages path head arguments located)

theorem CallLineageMap.throughHole_coversCalls {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree)
    (covered : CallLineageMap.CoversCalls lineages) :
    CallLineageMap.CoversCalls (lineages.throughHole owner) := by
  intro path head arguments located
  simp [CallLineageMap.throughHole, CallLineage.visibleOrigin,
    covered path head arguments located]

theorem CallLineageMap.throughHole_immediateOwner {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree) (path : List Nat) (head : Atom)
    (arguments : List Tree)
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    (lineages.throughHole owner path head arguments located).immediateOwner = some owner := rfl

theorem CallLineageMap.throughHole_visibleOrigin {tree : Tree} (owner : Nat)
    (lineages : CallLineageMap tree) (path : List Nat) (head : Atom)
    (arguments : List Tree)
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    (lineages.throughHole owner path head arguments located).visibleOrigin =
      (lineages path head arguments located).visibleOrigin := rfl

theorem holeEntries_lookup_callArgumentLineages
    (parameters arguments : List Tree) (holes : Holes)
    (matched : holeEntries parameters arguments = some holes)
    (name : String) (argument : Tree)
    (found : lookup name holes = some argument)
    (head : Atom)
    (lineages : CallLineageMap (.list (.atom head :: arguments)))
    (covered : CallLineageMap.CoversCalls lineages) :
    ∃ (index : Nat) (argumentFound : arguments.get? index = some argument)
      (argumentLineages : CallLineageMap argument),
      argumentLineages = CallLineageMap.callArgument head arguments
        lineages index argument argumentFound ∧
      CallLineageMap.CoversCalls argumentLineages := by
  obtain ⟨index, argumentFound⟩ :=
    holeEntries_lookup_get_argument_index parameters arguments holes matched name argument found
  let argumentLineages := CallLineageMap.callArgument head arguments lineages index argument
    argumentFound
  have argumentCovered : CallLineageMap.CoversCalls argumentLineages :=
    CallLineageMap.callArgument_coversCalls head arguments lineages covered index argument
      argumentFound
  exact ⟨index, argumentFound, argumentLineages, rfl, argumentCovered⟩

def shiftPathHead : List Nat → List Nat
  | [] => []
  | index :: rest => (index + 1) :: rest

def shiftPathHeadBy (amount : Nat) : List Nat → List Nat
  | [] => []
  | index :: rest => (index + amount) :: rest

def embedAtomPath (pathPrefix : List Nat) (offset : Nat) (path : List Nat) : List Nat :=
  pathPrefix ++ shiftPathHeadBy offset path

theorem shiftPathHead_embedAtomPath (pathPrefix : List Nat) (offset : Nat)
    (path : List Nat) :
    ∃ nextPrefix nextOffset,
      shiftPathHead (embedAtomPath pathPrefix offset path) =
        embedAtomPath nextPrefix nextOffset path := by
  cases pathPrefix with
  | nil =>
      cases path with
      | nil => exact ⟨[], offset, rfl⟩
      | cons index rest =>
          refine ⟨[], offset + 1, ?_⟩
          simp [embedAtomPath, shiftPathHead, shiftPathHeadBy]
          omega
  | cons first rest =>
      exact ⟨(first + 1) :: rest, offset, by
        simp [embedAtomPath, shiftPathHead, shiftPathHeadBy]
      ⟩

private theorem list_get?_append_self (before after : List Tree) (input : Tree) :
    (before ++ input :: after).get? before.length = some input := by
  induction before with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.length_cons, List.cons_append, List.get?_cons_succ]
      exact ih

private theorem mem_of_get?_tree {items : List Tree} {index : Nat} {item : Tree}
    (found : items.get? index = some item) : item ∈ items := by
  induction items generalizing index with
  | nil => simp at found
  | cons head tail ih =>
      cases index with
      | zero => simp at found; subst item; simp
      | succ index => simp at found; exact List.mem_cons_of_mem _ (ih found)

theorem TreeAtPath.liftStaticCall {rules : List (Nat × Tree)} {holes : List String}
    {tree : Tree} {path : List Nat} {subtree : Tree} {target : Nat}
    (located : TreeAtPath tree path subtree)
    (call : StaticCall rules holes subtree target) : StaticCall rules holes tree target := by
  induction located with
  | root tree => exact call
  | @child items index child path subtree found inner ih =>
      exact StaticCall.nested (mem_of_get?_tree found) (ih call)

/-- Compose exact syntax paths. This is the path-level counterpart of
    `TreeAtPath.liftStaticCall` and is useful when provenance maps are
    projected through nested execution contexts. -/
theorem TreeAtPath.append {tree middle subtree : Tree} {outer inner : List Nat}
    (outerLocated : TreeAtPath tree outer middle)
    (innerLocated : TreeAtPath middle inner subtree) :
    TreeAtPath tree (outer ++ inner) subtree := by
  induction outerLocated with
  | root tree => simpa using innerLocated
  | @child items index child path middle found inner ih =>
      exact .child found (ih innerLocated)

/-- Restrict atom ancestry to an exact subtree occurrence. Prefixing the
    path, rather than matching by tree equality, keeps duplicated hole copies
    independent. -/
def AtomLineageMap.subtree {tree subtree : Tree} (lineages : AtomLineageMap tree)
    (pathPrefix : List Nat) (located : TreeAtPath tree pathPrefix subtree) :
    AtomLineageMap subtree :=
  fun path atom inner => lineages (pathPrefix ++ path) atom (located.append inner)

theorem AtomLineageMap.subtree_visibleOriginsMatch {tree subtree : Tree}
    (lineages : AtomLineageMap tree) (pathPrefix : List Nat)
    (located : TreeAtPath tree pathPrefix subtree)
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages) :
    AtomLineageMap.VisibleOriginsMatch (lineages.subtree pathPrefix located) := by
  intro path atom inner
  exact originsAgree (pathPrefix ++ path) atom (located.append inner)

/-- Project atom ancestry from a call occurrence to one argument occurrence.
    The head offset and exact list index preserve duplicate arguments. -/
def AtomLineageMap.callArgument (head : Atom) (arguments : List Tree)
    (lineages : AtomLineageMap (.list (.atom head :: arguments)))
    (index : Nat) (argument : Tree)
    (found : arguments.get? index = some argument) : AtomLineageMap argument :=
  fun path atom located =>
    lineages ((index + 1) :: path) atom (.child (by simpa using found) located)

theorem AtomLineageMap.callArgument_visibleOriginsMatch (head : Atom)
    (arguments : List Tree)
    (lineages : AtomLineageMap (.list (.atom head :: arguments)))
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages)
    (index : Nat) (argument : Tree)
    (found : arguments.get? index = some argument) :
    AtomLineageMap.VisibleOriginsMatch
      (AtomLineageMap.callArgument head arguments lineages index argument found) := by
  intro path atom located
  exact originsAgree ((index + 1) :: path) atom (.child (by simpa using found) located)

theorem holeEntries_lookup_callArgumentAtomLineages
    (parameters arguments : List Tree) (holes : Holes)
    (matched : holeEntries parameters arguments = some holes)
    (name : String) (argument : Tree)
    (found : lookup name holes = some argument)
    (head : Atom)
    (lineages : AtomLineageMap (.list (.atom head :: arguments)))
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages) :
    ∃ (index : Nat) (argumentFound : arguments.get? index = some argument)
      (argumentLineages : AtomLineageMap argument),
      argumentLineages = AtomLineageMap.callArgument head arguments
        lineages index argument argumentFound ∧
      AtomLineageMap.VisibleOriginsMatch argumentLineages := by
  obtain ⟨index, argumentFound⟩ :=
    holeEntries_lookup_get_argument_index parameters arguments holes matched name argument found
  let argumentLineages := AtomLineageMap.callArgument head arguments lineages index argument
    argumentFound
  have argumentOriginsAgree := AtomLineageMap.callArgument_visibleOriginsMatch head arguments
    lineages originsAgree index argument argumentFound
  exact ⟨index, argumentFound, argumentLineages, rfl, argumentOriginsAgree⟩

/-- A call occurrence exposes its head atom at the immediately following
    child path. The exact syntax path is retained so equal sibling calls stay
    distinct. -/
theorem TreeAtPath.call_head {tree : Tree} {path : List Nat} {head : Atom}
    {arguments : List Tree}
    (located : TreeAtPath tree path (.list (.atom head :: arguments))) :
    TreeAtPath tree (path ++ [0]) (.atom head) := by
  have localHead : TreeAtPath (.list (.atom head :: arguments)) [0] (.atom head) :=
    .child (by simp) (.root (.atom head))
  exact located.append localHead

/-- Project atom-level occurrence ancestry to the head of every call. This
    recovers calls assembled from an output head atom and surrounding syntax. -/
def CallLineageMap.ofAtomLineages {tree : Tree} (lineages : AtomLineageMap tree) :
    CallLineageMap tree :=
  fun path head _arguments located => lineages (path ++ [0]) head located.call_head

theorem CallLineageMap.ofAtomLineages_coversCalls {tree : Tree}
    (lineages : AtomLineageMap tree)
    (visibleMatches : AtomLineageMap.VisibleOriginsMatch lineages) :
    CallLineageMap.CoversCalls (CallLineageMap.ofAtomLineages lineages) := by
  intro path head arguments located
  exact visibleMatches (path ++ [0]) head located.call_head

/-- Reconstruct a call node when its head atom is found at the node's exact
    first-child path. This lets context transport reason about calls through
    arbitrary nesting without assuming that their arguments are unchanged. -/
theorem TreeAtPath.call_of_head {tree : Tree} (path : List Nat) (head : Atom)
    (located : TreeAtPath tree (path ++ [0]) (.atom head)) :
    ∃ arguments, TreeAtPath tree path (.list (.atom head :: arguments)) := by
  induction path generalizing tree with
  | nil =>
      cases located with
      | @child items _ child _ _ found inner =>
          have childEq : child = .atom head := by
            cases inner
            rfl
          subst child
          cases items with
          | nil => simp at found
          | cons first rest =>
              have firstEq : first = .atom head := by simpa using found
              subst first
              exact ⟨rest, .root _⟩
  | cons index rest ih =>
      simp only [List.cons_append] at located
      cases located with
      | @child items childIndex child _ _ found inner =>
          obtain ⟨arguments, callLocated⟩ := ih inner
          exact ⟨arguments, .child found callLocated⟩

/-- Restrict a path-indexed lineage map to an exact subtree occurrence.
    The path prefix preserves identity when structurally equal subtrees occur
    more than once in the same tree. -/
def CallLineageMap.subtree {tree subtree : Tree}
    (lineages : CallLineageMap tree) (pathPrefix : List Nat)
    (located : TreeAtPath tree pathPrefix subtree) : CallLineageMap subtree :=
  fun path head arguments callLocated =>
    lineages (pathPrefix ++ path) head arguments (located.append callLocated)

theorem CallLineageMap.subtree_coversCalls {tree subtree : Tree}
    (lineages : CallLineageMap tree) (pathPrefix : List Nat)
    (located : TreeAtPath tree pathPrefix subtree)
    (covered : CallLineageMap.CoversCalls lineages) :
    CallLineageMap.CoversCalls (lineages.subtree pathPrefix located) := by
  intro path head arguments callLocated
  exact covered (pathPrefix ++ path) head arguments (located.append callLocated)

mutual
  inductive ExpansionContext : Tree → Tree → Tree → Tree → Prop where
    | hole (input output : Tree) : ExpansionContext input output input output
    | listWrap {rootInput rootOutput : Tree} {inputs outputs : List Tree} :
        ExpansionListContext rootInput rootOutput inputs outputs →
        ExpansionContext rootInput rootOutput (.list inputs) (.list outputs)

  inductive ExpansionListContext : Tree → Tree → List Tree → List Tree → Prop where
    | selected (before after : List Tree) {rootInput rootOutput input output : Tree} :
        ExpansionContext rootInput rootOutput input output →
        ExpansionListContext rootInput rootOutput
          (before ++ input :: after) (before ++ output :: after)
    | preserveHead (head : Tree) {rootInput rootOutput : Tree} {inputs outputs : List Tree} :
        ExpansionListContext rootInput rootOutput inputs outputs →
        ExpansionListContext rootInput rootOutput (head :: inputs) (head :: outputs)
end

/- Structural side condition for lifting a ranked block through an expansion
   context: at every list wrapper, the wrapper's own possible call candidates
   remain unchanged. Child candidate changes are handled by the recursive
   block relation. -/
mutual
  inductive ExpansionContextFrontierStable (rules : List (Nat × Tree)) :
      {rootInput rootOutput input output : Tree} →
      ExpansionContext rootInput rootOutput input output → Prop where
    | hole (tree : Tree) :
        ExpansionContextFrontierStable rules (.hole tree tree)
    | listWrap {rootInput rootOutput : Tree} {inputs outputs : List Tree}
        (contextProof : ExpansionListContext rootInput rootOutput inputs outputs)
        (context : ExpansionListContextFrontierStable rules
          (rootInput := rootInput) (rootOutput := rootOutput)
          (inputs := inputs) (outputs := outputs) contextProof)
        (rootCandidatesStable :
          callsRootCandidates rules [] inputs = callsRootCandidates rules [] outputs) :
        ExpansionContextFrontierStable rules (.listWrap contextProof)

  inductive ExpansionListContextFrontierStable (rules : List (Nat × Tree)) :
      {rootInput rootOutput : Tree} → {inputs outputs : List Tree} →
      ExpansionListContext rootInput rootOutput inputs outputs → Prop where
    | selected (before after : List Tree)
        {rootInput rootOutput input output : Tree}
        (contextProof : ExpansionContext rootInput rootOutput input output)
        (context : ExpansionContextFrontierStable rules contextProof) :
        ExpansionListContextFrontierStable rules
          (.selected before after contextProof)
    | preserveHead (head : Tree) {rootInput rootOutput : Tree}
        {inputs outputs : List Tree}
        (contextProof : ExpansionListContext rootInput rootOutput inputs outputs)
        (context : ExpansionListContextFrontierStable rules contextProof) :
        ExpansionListContextFrontierStable rules (.preserveHead head contextProof)
end

/- When a list context replaces one selected child, every atom occurrence in
   the output either comes from that replaced child or remains at the same
   exact index in the input list. The index is retained so duplicate sibling
   trees remain distinguishable. -/
theorem list_selected_atom_path (before after : List Tree) (input output : Tree) :
    ∀ (index : Nat) (path : List Nat) (atom : Atom),
      TreeAtPath (.list (before ++ output :: after)) (index :: path) (.atom atom) →
      (index = before.length ∧ TreeAtPath output path (.atom atom)) ∨
        TreeAtPath (.list (before ++ input :: after)) (index :: path) (.atom atom) := by
  induction before with
  | nil =>
      intro index path atom located
      cases index with
      | zero =>
          cases located with
          | @child _ _ child _ _ found inner =>
              have foundEq : output = child := by simpa using found
              have childEq : child = output := foundEq.symm
              subst child
              exact Or.inl ⟨rfl, inner⟩
      | succ index =>
          cases located with
          | @child _ _ child _ _ found inner =>
              have foundTail : after.get? index = some child := by simpa using found
              exact Or.inr (.child foundTail inner)
  | cons head before ih =>
      intro index path atom located
      cases index with
      | zero =>
          cases located with
          | @child _ _ child _ _ found inner =>
              have foundEq : head = child := by simpa using found
              have childEq : child = head := foundEq.symm
              subst child
              exact Or.inr (.child (by simp) inner)
      | succ index =>
          cases located with
          | @child _ _ child _ _ found inner =>
              have foundTail : (before ++ output :: after).get? index = some child := by
                simpa using found
              rcases ih index path atom (.child foundTail inner) with selected | preserved
              · rcases selected with ⟨indexEq, outputLocated⟩
                apply Or.inl
                constructor
                · simp [indexEq]
                · exact outputLocated
              · cases preserved with
                | @child _ _ inputChild _ _ inputFound inputInner =>
                    exact Or.inr (.child (by simpa using inputFound) inputInner)

theorem ExpansionContext.root_path {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output) :
    ∃ path, TreeAtPath input path rootInput := by
  refine ExpansionContext.rec
    (motive_1 := fun rootInput _ input _ _ => ∃ path, TreeAtPath input path rootInput)
    (motive_2 := fun rootInput _ inputs _ _ =>
      ∃ selected index path, inputs.get? index = some selected ∧
        TreeAtPath selected path rootInput)
    ?_ ?_ ?_ ?_ context
  · intro input output
    exact ⟨[], .root input⟩
  · intro rootInput rootOutput inputs outputs children childrenPath
    obtain ⟨selected, index, path, found, located⟩ := childrenPath
    exact ⟨index :: path, .child found located⟩
  · intro before after rootInput rootOutput selectedInput selectedOutput inner innerPath
    obtain ⟨path, located⟩ := innerPath
    have found : (before ++ selectedInput :: after).get? before.length = some selectedInput := by
      induction before with
      | nil => rfl
      | cons head tail ih => simp [List.get?, ih]
    exact ⟨selectedInput, before.length, path, found, located⟩
  · intro head rootInput rootOutput inputs outputs rest restPath
    obtain ⟨selected, index, path, found, located⟩ := restPath
    exact ⟨selected, index + 1, path, by simpa using found, located⟩

/-- An expansion root inside a list context is always located under one of
    the list's indexed children. Keeping that index is needed when lineage
    paths are updated across preserved heads and duplicated sibling syntax. -/
theorem ExpansionListContext.root_path {rootInput rootOutput : Tree}
    {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs) :
    ∃ selected index path, inputs.get? index = some selected ∧
      TreeAtPath selected path rootInput := by
  refine ExpansionListContext.rec
    (motive_1 := fun rootInput _ input _ _ => ∃ path, TreeAtPath input path rootInput)
    (motive_2 := fun rootInput _ inputs _ _ =>
      ∃ selected index path, inputs.get? index = some selected ∧
        TreeAtPath selected path rootInput)
    ?_ ?_ ?_ ?_ context
  · intro input output
    exact ⟨[], .root input⟩
  · intro rootInput rootOutput inputs outputs children childrenPath
    obtain ⟨selected, index, path, found, located⟩ := childrenPath
    exact ⟨index :: path, .child found located⟩
  · intro before after rootInput rootOutput input output inner innerPath
    obtain ⟨path, located⟩ := innerPath
    have found : (before ++ input :: after).get? before.length = some input := by
      induction before with
      | nil => rfl
      | cons head before ih => simpa using ih
    exact ⟨input, before.length, path, found, located⟩
  · intro head rootInput rootOutput inputs outputs rest restPath
    obtain ⟨selected, index, path, found, located⟩ := restPath
    exact ⟨selected, index + 1, path, by simpa using found, located⟩

theorem ExpansionListContext.root_not_list {rootInput rootOutput : Tree}
    {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs) :
    rootInput ≠ .list inputs := by
  obtain ⟨selected, index, path, found, located⟩ := context.root_path
  have selectedMember : selected ∈ inputs := tree_mem_of_get?_some found
  have selectedBound := treeNodeCount_le_treeListNodeCount_of_mem selectedMember
  have selectedLt : treeNodeCount selected < treeNodeCount (.list inputs) := by
    rw [treeNodeCount_list]
    exact Nat.lt_succ_of_le selectedBound
  have rootBound := located.treeNodeCount_le
  intro same
  subst rootInput
  have impossible : treeNodeCount (.list inputs) < treeNodeCount (.list inputs) :=
    Nat.lt_of_le_of_lt rootBound selectedLt
  exact Nat.lt_irrefl _ impossible

theorem ExpansionContext.output_atom_path
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (path : List Nat) (atom : Atom)
    (located : TreeAtPath output path (.atom atom)) :
    (∃ pathPrefix offset copyPath,
      TreeAtPath rootOutput copyPath (.atom atom) ∧
      path = embedAtomPath pathPrefix offset copyPath) ∨
      TreeAtPath input path (.atom atom) := by
  refine ExpansionContext.rec
    (motive_1 := fun rootInput rootOutput input output _ =>
      ∀ path atom, TreeAtPath output path (.atom atom) →
        (∃ pathPrefix offset copyPath,
          TreeAtPath rootOutput copyPath (.atom atom) ∧
          path = embedAtomPath pathPrefix offset copyPath) ∨
          TreeAtPath input path (.atom atom))
    (motive_2 := fun rootInput rootOutput inputs outputs _ =>
      ∀ path atom, TreeAtPath (.list outputs) path (.atom atom) →
        (∃ pathPrefix offset copyPath,
          TreeAtPath rootOutput copyPath (.atom atom) ∧
          path = embedAtomPath pathPrefix offset copyPath) ∨
          TreeAtPath (.list inputs) path (.atom atom))
    ?_ ?_ ?_ ?_ context path atom located
  · intro input output path atom located
    exact Or.inl ⟨[], 0, path, located, by
      cases path <;> simp [embedAtomPath, shiftPathHeadBy]
    ⟩
  · intro rootInput rootOutput inputs outputs children ih path atom located
    cases path with
    | nil => cases located
    | cons index rest => exact ih (index :: rest) atom located
  · intro before after rootInput rootOutput input output inner ih path atom located
    cases path with
    | nil => cases located
    | cons index rest =>
        rcases list_selected_atom_path before after input output index rest atom located with
          selected | preserved
        · rcases selected with ⟨indexEq, outputLocated⟩
          have selectedFound : (before ++ input :: after).get? before.length = some input :=
            list_get?_append_self before after input
          rcases ih rest atom outputLocated with copied | source
          · rcases copied with ⟨pathPrefix, offset, copyPath, copyLocated, pathEq⟩
            refine Or.inl ⟨index :: pathPrefix, offset, copyPath, copyLocated, ?_⟩
            simp [embedAtomPath, pathEq, indexEq]
          · exact Or.inr (.child (by simpa [indexEq] using selectedFound) source)
        · exact Or.inr preserved
  · intro head rootInput rootOutput inputs outputs rest ih path atom located
    cases path with
    | nil => cases located
    | cons index tailPath =>
        cases index with
        | zero =>
            cases located with
            | @child _ _ child _ _ found inner =>
                have foundEq : head = child := by simpa using found
                have childEq : child = head := foundEq.symm
                subst child
                exact Or.inr (.child (by simp) inner)
        | succ index =>
            cases located with
            | @child _ _ child _ _ found inner =>
                have tailFound : outputs.get? index = some child := by simpa using found
                rcases ih (index :: tailPath) atom (.child tailFound inner) with
                  copied | source
                · rcases copied with ⟨pathPrefix, offset, copyPath, copyLocated, pathEq⟩
                  obtain ⟨nextPrefix, nextOffset, shiftedEq⟩ :=
                    shiftPathHead_embedAtomPath pathPrefix offset copyPath
                  refine Or.inl ⟨nextPrefix, nextOffset, copyPath, copyLocated, ?_⟩
                  have shiftedPath : (index + 1) :: tailPath = shiftPathHead (index :: tailPath) := rfl
                  rw [shiftedPath, pathEq, shiftedEq]
                · cases source with
                  | @child _ _ sourceChild _ _ sourceFound sourceInner =>
                      exact Or.inr (.child (by simpa using sourceFound) sourceInner)

theorem ExpansionListContext.output_atom_path
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (path : List Nat) (atom : Atom)
    (located : TreeAtPath (.list outputs) path (.atom atom)) :
    (∃ pathPrefix offset copyPath,
      TreeAtPath rootOutput copyPath (.atom atom) ∧
      path = embedAtomPath pathPrefix offset copyPath) ∨
      TreeAtPath (.list inputs) path (.atom atom) := by
  refine ExpansionListContext.rec
    (motive_1 := fun rootInput rootOutput input output _ =>
      ∀ path atom, TreeAtPath output path (.atom atom) →
        (∃ pathPrefix offset copyPath,
          TreeAtPath rootOutput copyPath (.atom atom) ∧
          path = embedAtomPath pathPrefix offset copyPath) ∨
          TreeAtPath input path (.atom atom))
    (motive_2 := fun rootInput rootOutput inputs outputs _ =>
      ∀ path atom, TreeAtPath (.list outputs) path (.atom atom) →
        (∃ pathPrefix offset copyPath,
          TreeAtPath rootOutput copyPath (.atom atom) ∧
          path = embedAtomPath pathPrefix offset copyPath) ∨
          TreeAtPath (.list inputs) path (.atom atom))
    ?_ ?_ ?_ ?_ context path atom located
  · intro input output path atom located
    exact Or.inl ⟨[], 0, path, located, by
      cases path <;> simp [embedAtomPath, shiftPathHeadBy]
    ⟩
  · intro rootInput rootOutput inputs outputs children ih path atom located
    cases path with
    | nil => cases located
    | cons index rest => exact ih (index :: rest) atom located
  · intro before after rootInput rootOutput input output inner ih path atom located
    cases path with
    | nil => cases located
    | cons index rest =>
        rcases list_selected_atom_path before after input output index rest atom located with
          selected | preserved
        · rcases selected with ⟨indexEq, outputLocated⟩
          have selectedFound : (before ++ input :: after).get? before.length = some input :=
            list_get?_append_self before after input
          rcases ih rest atom outputLocated with copied | source
          · rcases copied with ⟨pathPrefix, offset, copyPath, copyLocated, pathEq⟩
            refine Or.inl ⟨index :: pathPrefix, offset, copyPath, copyLocated, ?_⟩
            simp [embedAtomPath, pathEq, indexEq]
          · exact Or.inr (.child (by simpa [indexEq] using selectedFound) source)
        · exact Or.inr preserved
  · intro head rootInput rootOutput inputs outputs rest ih path atom located
    cases path with
    | nil => cases located
    | cons index tailPath =>
        cases index with
        | zero =>
            cases located with
            | @child _ _ child _ _ found inner =>
                have foundEq : head = child := by simpa using found
                have childEq : child = head := foundEq.symm
                subst child
                exact Or.inr (.child (by simp) inner)
        | succ index =>
            cases located with
            | @child _ _ child _ _ found inner =>
                have tailFound : outputs.get? index = some child := by simpa using found
                rcases ih (index :: tailPath) atom (.child tailFound inner) with
                  copied | source
                · rcases copied with ⟨pathPrefix, offset, copyPath, copyLocated, pathEq⟩
                  obtain ⟨nextPrefix, nextOffset, shiftedEq⟩ :=
                    shiftPathHead_embedAtomPath pathPrefix offset copyPath
                  refine Or.inl ⟨nextPrefix, nextOffset, copyPath, copyLocated, ?_⟩
                  have shiftedPath : (index + 1) :: tailPath = shiftPathHead (index :: tailPath) := rfl
                  rw [shiftedPath, pathEq, shiftedEq]
                · cases source with
                  | @child _ _ sourceChild _ _ sourceFound sourceInner =>
                      exact Or.inr (.child (by simpa using sourceFound) sourceInner)

/-- Transport atom ancestry through any structural expansion context. A
    copied atom is looked up at its exact root-output path; an unchanged atom
    keeps the lineage at the same input path. The embedding witness keeps
    duplicated siblings distinct. -/
theorem ExpansionContext.outputAtomLineage_witness
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input)
    (path : List Nat) (atom : Atom)
    (located : TreeAtPath output path (.atom atom)) :
    ∃ lineage : CallLineage,
      (∃ copyPath, ∃ copyLocated : TreeAtPath rootOutput copyPath (.atom atom),
        lineage = rootLineages copyPath atom copyLocated) ∨
      (∃ inputLocated : TreeAtPath input path (.atom atom),
        lineage = inputLineages path atom inputLocated) := by
  rcases context.output_atom_path path atom located with copied | preserved
  · rcases copied with ⟨_pathPrefix, _offset, copyPath, copyLocated, _pathEq⟩
    exact ⟨rootLineages copyPath atom copyLocated,
      Or.inl ⟨copyPath, copyLocated, rfl⟩⟩
  · exact ⟨inputLineages path atom preserved,
      Or.inr ⟨preserved, rfl⟩⟩

noncomputable def ExpansionContext.outputAtomLineages
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input) : AtomLineageMap output :=
  fun path atom located => Classical.choose
    (context.outputAtomLineage_witness rootLineages inputLineages path atom located)

/-- Expose the exact source selected by `outputAtomLineages`: every output
    atom is either looked up in the root copy at a concrete source path, or
    inherits the lineage at the same path in the surrounding input. This is
    stronger than visible-origin preservation and keeps the occurrence path
    available to later hole and call proofs. -/
theorem ExpansionContext.outputAtomLineages_source
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input)
    (path : List Nat) (atom : Atom)
    (located : TreeAtPath output path (.atom atom)) :
    (∃ (copyPath : List Nat) (copyLocated : TreeAtPath rootOutput copyPath (.atom atom)),
        context.outputAtomLineages rootLineages inputLineages path atom located =
          rootLineages copyPath atom copyLocated) ∨
      (∃ inputLocated : TreeAtPath input path (.atom atom),
        context.outputAtomLineages rootLineages inputLineages path atom located =
          inputLineages path atom inputLocated) := by
  unfold ExpansionContext.outputAtomLineages
  exact Classical.choose_spec
    (context.outputAtomLineage_witness rootLineages inputLineages path atom located)

theorem ExpansionContext.outputAtomLineages_visibleOriginsMatch
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input)
    (rootMatches : AtomLineageMap.VisibleOriginsMatch rootLineages)
    (inputMatches : AtomLineageMap.VisibleOriginsMatch inputLineages) :
    AtomLineageMap.VisibleOriginsMatch
      (context.outputAtomLineages rootLineages inputLineages) := by
  intro path atom located
  rcases context.outputAtomLineages_source rootLineages inputLineages path atom located with
    source | source
  · rcases source with ⟨copyPath, copyLocated, lineageEq⟩
    rw [lineageEq]
    exact rootMatches copyPath atom copyLocated
  · rcases source with ⟨inputLocated, lineageEq⟩
    rw [lineageEq]
    exact inputMatches path atom inputLocated

/-- Structural context transport induces a complete path-indexed call map.
    Because calls are read from their head atom paths, this also covers a
    call whose head came from a copied atom and whose arguments came from the
    surrounding list context. -/
noncomputable def ExpansionContext.outputCallLineages
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input) : CallLineageMap output :=
  CallLineageMap.ofAtomLineages (context.outputAtomLineages rootLineages inputLineages)

/-- The lineage of a call occurrence follows the source of its exact head
    atom through an arbitrary structural context. This keeps the call path
    tied to its own occurrence even when equal calls appear in sibling lists;
    arguments may have come from a different source than the head. -/
theorem ExpansionContext.outputCallLineages_source
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input)
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath output path (.list (.atom head :: arguments))) :
    (∃ copyPath, ∃ copyLocated : TreeAtPath rootOutput copyPath (.atom head),
      context.outputCallLineages rootLineages inputLineages path head arguments located =
        rootLineages copyPath head copyLocated) ∨
    (∃ inputLocated : TreeAtPath input (path ++ [0]) (.atom head),
      context.outputCallLineages rootLineages inputLineages path head arguments located =
        inputLineages (path ++ [0]) head inputLocated) := by
  obtain copied | preserved := context.outputAtomLineages_source rootLineages inputLineages
    (path ++ [0]) head located.call_head
  · rcases copied with ⟨copyPath, copyLocated, lineageEq⟩
    refine Or.inl ⟨copyPath, copyLocated, ?_⟩
    simpa [outputCallLineages, CallLineageMap.ofAtomLineages] using lineageEq
  · rcases preserved with ⟨inputLocated, lineageEq⟩
    refine Or.inr ⟨inputLocated, ?_⟩
    simpa [outputCallLineages, CallLineageMap.ofAtomLineages] using lineageEq

theorem ExpansionContext.outputCallLineages_coversCalls
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (rootLineages : AtomLineageMap rootOutput)
    (inputLineages : AtomLineageMap input)
    (rootMatches : AtomLineageMap.VisibleOriginsMatch rootLineages)
    (inputMatches : AtomLineageMap.VisibleOriginsMatch inputLineages) :
    CallLineageMap.CoversCalls
      (context.outputCallLineages rootLineages inputLineages) := by
  apply CallLineageMap.ofAtomLineages_coversCalls
  exact context.outputAtomLineages_visibleOriginsMatch rootLineages inputLineages
    rootMatches inputMatches

/-- Lift an actual C step to the lineage-carrying machine state. The supplied
    root-output map gives each copied atom's prior ancestry; this transition
    prepends the current rule owner on copied atoms and preserves the full
    source ancestry of unchanged input atoms. -/
noncomputable def ExpansionStateWithLineage.afterCStep
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target)
    (owner : Nat)
    {rootInput rootOutput : Tree}
    (context : ExpansionContext rootInput rootOutput source.execution.tree target.tree)
    (rootLineages : AtomLineageMap rootOutput)
    (rootMatches : AtomLineageMap.VisibleOriginsMatch rootLineages) :
    ExpansionStateWithLineage := by
  let taggedRootLineages := rootLineages.expandedByMap owner
  let taggedRootMatches :=
    AtomLineageMap.expandedByMap_visibleOriginsMatch owner rootLineages rootMatches
  let targetAtoms := context.outputAtomLineages taggedRootLineages source.atomLineages
  let targetCalls := CallLineageMap.ofAtomLineages targetAtoms
  exact {
    execution := target
    lineages := targetCalls
    atomLineages := targetAtoms
    covered := context.outputCallLineages_coversCalls taggedRootLineages source.atomLineages
      taggedRootMatches source.atomOriginsMatch
    atomOriginsMatch := context.outputAtomLineages_visibleOriginsMatch taggedRootLineages
      source.atomLineages taggedRootMatches source.atomOriginsMatch
  }

theorem ExpansionStateWithLineage.afterCStep_execution
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target)
    (owner : Nat)
    {rootInput rootOutput : Tree}
    (context : ExpansionContext rootInput rootOutput source.execution.tree target.tree)
    (rootLineages : AtomLineageMap rootOutput)
    (rootMatches : AtomLineageMap.VisibleOriginsMatch rootLineages) :
    (source.afterCStep rules step owner context rootLineages rootMatches).execution = target := rfl

/-- Transport a copy lineage map that already records its owner through the
    surrounding execution context. Unlike `afterCStep`, this does not add an
    owner a second time; copied atoms keep their copy-derived hole history and
    untouched input atoms keep their existing ancestry. -/
noncomputable def ExpansionStateWithLineage.afterCStep_withRootLineages
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target)
    {rootInput rootOutput : Tree}
    (context : ExpansionContext rootInput rootOutput source.execution.tree target.tree)
    (rootLineages : AtomLineageMap rootOutput)
    (rootMatches : AtomLineageMap.VisibleOriginsMatch rootLineages) :
    ExpansionStateWithLineage := by
  let targetAtoms := context.outputAtomLineages rootLineages source.atomLineages
  let targetCalls := CallLineageMap.ofAtomLineages targetAtoms
  exact {
    execution := target
    lineages := targetCalls
    atomLineages := targetAtoms
    covered := context.outputCallLineages_coversCalls rootLineages source.atomLineages
      rootMatches source.atomOriginsMatch
    atomOriginsMatch := context.outputAtomLineages_visibleOriginsMatch rootLineages
      source.atomLineages rootMatches source.atomOriginsMatch
  }

/-- The lineage-carrying state transition preserves exact call-head ancestry
    for every C step. A target call either uses the lineage at its source path
    in the copied root output, or keeps the lineage at the same path in the
    previous machine state. This is independent of list, lambda, let, match,
    or hole-substitution shape; duplicated occurrences remain path-distinct. -/
theorem ExpansionStateWithLineage.afterCStep_withRootLineages_call_source
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target)
    {rootInput rootOutput : Tree}
    (context : ExpansionContext rootInput rootOutput source.execution.tree target.tree)
    (rootLineages : AtomLineageMap rootOutput)
    (rootMatches : AtomLineageMap.VisibleOriginsMatch rootLineages)
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath target.tree path (.list (.atom head :: arguments))) :
    (∃ copyPath,
      ∃ copyLocated : TreeAtPath rootOutput copyPath (.atom head),
        (source.afterCStep_withRootLineages rules step context rootLineages
          rootMatches).lineages path head arguments located =
            rootLineages copyPath head copyLocated) ∨
    (∃ inputLocated : TreeAtPath source.execution.tree (path ++ [0]) (.atom head),
      (source.afterCStep_withRootLineages rules step context rootLineages
        rootMatches).lineages path head arguments located =
          source.atomLineages (path ++ [0]) head inputLocated) := by
  simpa [ExpansionStateWithLineage.afterCStep_withRootLineages,
    ExpansionContext.outputCallLineages, CallLineageMap.ofAtomLineages] using
    context.outputCallLineages_source rootLineages source.atomLineages
      path head arguments located

/-- A syntax-independent lineage transition for every real machine step.
    Atoms in the copied root output are tagged with the current rule owner,
    while heads preserved by the surrounding list/lambda/let/match context
    retain the lineage already stored in the source state. The visible origin
    continues to agree with `Atom.origin`, including calls supplied by holes. -/
theorem ExpansionStateWithLineage.afterCStep_withHeadOrigins_call_source
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target)
    (owner : Nat) {rootInput rootOutput : Tree}
    (context : ExpansionContext rootInput rootOutput source.execution.tree target.tree)
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath target.tree path (.list (.atom head :: arguments))) :
    (∃ copyPath,
      ∃ copyLocated : TreeAtPath rootOutput copyPath (.atom head),
        (source.afterCStep rules step owner context
          (AtomLineageMap.ofHeadOrigins rootOutput)
          (AtomLineageMap.ofHeadOrigins_visibleOriginsMatch rootOutput)).lineages
            path head arguments located =
          CallLineage.expandedBy owner (CallLineage.ofHeadOrigin head)) ∨
    (∃ inputLocated : TreeAtPath source.execution.tree (path ++ [0]) (.atom head),
      (source.afterCStep rules step owner context
        (AtomLineageMap.ofHeadOrigins rootOutput)
        (AtomLineageMap.ofHeadOrigins_visibleOriginsMatch rootOutput)).lineages
          path head arguments located =
        source.atomLineages (path ++ [0]) head inputLocated) := by
  let taggedRoot : AtomLineageMap rootOutput :=
    (AtomLineageMap.ofHeadOrigins rootOutput).expandedByMap owner
  have taggedMatches : AtomLineageMap.VisibleOriginsMatch taggedRoot := by
    exact AtomLineageMap.expandedByMap_visibleOriginsMatch owner
      (AtomLineageMap.ofHeadOrigins rootOutput)
      (AtomLineageMap.ofHeadOrigins_visibleOriginsMatch rootOutput)
  obtain copied | preserved :=
    source.afterCStep_withRootLineages_call_source rules step context taggedRoot
      taggedMatches path head arguments located
  · rcases copied with ⟨copyPath, copyLocated, lineageEq⟩
    left
    refine ⟨copyPath, copyLocated, ?_⟩
    simpa [taggedRoot, ExpansionStateWithLineage.afterCStep,
      ExpansionStateWithLineage.afterCStep_withRootLineages,
      AtomLineageMap.expandedByMap, CallLineageMap.ofAtomLineages,
      CallLineage.ofHeadOrigin] using lineageEq
  · rcases preserved with ⟨inputLocated, lineageEq⟩
    right
    exact ⟨inputLocated, by
      simpa [ExpansionStateWithLineage.afterCStep,
        ExpansionStateWithLineage.afterCStep_withRootLineages,
        AtomLineageMap.expandedByMap, CallLineageMap.ofAtomLineages] using lineageEq⟩

/-- Every output call's head has an occurrence-level source. Either the atom
    was copied from the root expansion output, or the same call position in
    the input already had that head (its arguments may have changed during
    expansion). This applies uniformly to list, lambda, let, and match trees
    because the context relation follows their underlying list structure. -/
theorem ExpansionContext.output_call_head_source
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath output path (.list (.atom head :: arguments))) :
    (∃ pathPrefix offset copyPath,
      TreeAtPath rootOutput copyPath (.atom head) ∧
      path ++ [0] = embedAtomPath pathPrefix offset copyPath) ∨
      (∃ sourceArguments,
        TreeAtPath input path (.list (.atom head :: sourceArguments))) := by
  have headLocated := located.call_head
  rcases context.output_atom_path (path ++ [0]) head headLocated with copied | preserved
  · exact Or.inl copied
  · obtain ⟨sourceArguments, sourceCall⟩ :=
      TreeAtPath.call_of_head path head preserved
    exact Or.inr ⟨sourceArguments, sourceCall⟩

/-- On the preserved-input branch, transport the exact source call's lineage
    to the output occurrence even if expansion changed its arguments. The
    head path identifies the original call occurrence, so duplicate siblings
    keep their independent lineage entries. -/
theorem ExpansionContext.output_call_lineage_source
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : CallLineageMap input}
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath output path (.list (.atom head :: arguments))) :
    (∃ pathPrefix offset copyPath,
      TreeAtPath rootOutput copyPath (.atom head) ∧
      path ++ [0] = embedAtomPath pathPrefix offset copyPath) ∨
      (∃ (sourceArguments : List Tree) (sourceLocated :
        TreeAtPath input path (.list (.atom head :: sourceArguments)))
        (lineage : CallLineage),
        lineage = lineages path head sourceArguments sourceLocated) := by
  rcases context.output_call_head_source path head arguments located with copied | preserved
  · exact Or.inl copied
  · rcases preserved with ⟨sourceArguments, sourceLocated⟩
    exact Or.inr ⟨sourceArguments, sourceLocated,
      lineages path head sourceArguments sourceLocated, rfl⟩

/-- The source-preserving lineage branch also preserves the visible origin
    invariant for the output call. Thus context transport keeps both the
    exact previous lineage and its consistency with the call head. -/
theorem ExpansionContext.output_call_lineage_source_visibleOrigin
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : CallLineageMap input}
    (covered : CallLineageMap.CoversCalls lineages)
    (path : List Nat) (head : Atom) (arguments : List Tree)
    (located : TreeAtPath output path (.list (.atom head :: arguments))) :
    (∃ pathPrefix offset copyPath,
      TreeAtPath rootOutput copyPath (.atom head) ∧
      path ++ [0] = embedAtomPath pathPrefix offset copyPath) ∨
      (∃ (sourceArguments : List Tree) (sourceLocated :
        TreeAtPath input path (.list (.atom head :: sourceArguments)))
        (lineage : CallLineage),
        lineage = lineages path head sourceArguments sourceLocated ∧
        lineage.visibleOrigin = callOriginOf head) := by
  rcases context.output_call_lineage_source path head arguments located with copied | preserved
  · exact Or.inl copied
  · rcases preserved with ⟨sourceArguments, sourceLocated, lineage, lineageEq⟩
    refine Or.inr ⟨sourceArguments, sourceLocated, lineage, lineageEq, ?_⟩
    rw [lineageEq]
    exact covered path head sourceArguments sourceLocated

/-- If the input tree's lineage map covers call occurrences by exact path,
    then the redex selected inside any structural expansion context inherits
    the lineage attached to that occurrence. The caller supplies only the
    call-shape fact; it need not guess a lineage from an atom's visible
    `origin`, which loses intervening hole-copy parents. -/
theorem ExpansionContext.selected_call_lineage
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : CallLineageMap input}
    (covered : CallLineageMap.CoversCalls lineages)
    {head : Atom} {arguments : List Tree}
    (callShape : rootInput = .list (.atom head :: arguments)) :
    ∃ (path : List Nat)
      (located : TreeAtPath input path (.list (.atom head :: arguments)))
      (lineage : CallLineage),
      lineage = lineages path head arguments located ∧
      CallLineage.visibleOrigin lineage = callOriginOf head := by
  obtain ⟨path, located⟩ := context.root_path
  have callLocated : TreeAtPath input path (.list (.atom head :: arguments)) := by
    simpa [callShape] using located
  let lineage := lineages path head arguments callLocated
  exact ⟨path, callLocated, lineage, rfl, covered path head arguments callLocated⟩

/-- An expansion context transports the complete path-indexed lineage map to
    the selected root call, not just to one call occurrence. This lets later
    matching/copy proofs inspect every argument subtree with its original
    occurrence paths intact. -/
theorem ExpansionContext.root_call_argument_lineages
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : CallLineageMap input}
    (covered : CallLineageMap.CoversCalls lineages) :
    ∃ (path : List Nat) (located : TreeAtPath input path rootInput)
      (rootLineages : CallLineageMap rootInput),
      rootLineages = lineages.subtree path located ∧
      CallLineageMap.CoversCalls rootLineages := by
  obtain ⟨path, located⟩ := context.root_path
  let rootLineages := lineages.subtree path located
  exact ⟨path, located, rootLineages, rfl,
    CallLineageMap.subtree_coversCalls lineages path located covered⟩

/-- Atom-level counterpart of `root_call_argument_lineages`, preserving the
    full per-atom ancestry needed when a captured hole argument is copied. -/
theorem ExpansionContext.root_call_argument_atomLineages
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : AtomLineageMap input}
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages) :
    ∃ (path : List Nat) (located : TreeAtPath input path rootInput)
      (rootLineages : AtomLineageMap rootInput),
      rootLineages = lineages.subtree path located ∧
      AtomLineageMap.VisibleOriginsMatch rootLineages := by
  obtain ⟨path, located⟩ := context.root_path
  let rootLineages := lineages.subtree path located
  exact ⟨path, located, rootLineages, rfl,
    AtomLineageMap.subtree_visibleOriginsMatch lineages path located originsAgree⟩

noncomputable def ExpansionContext.rootCallArgumentAtomLineage
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (lineages : AtomLineageMap input)
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages) :
    {rootLineages : AtomLineageMap rootInput //
      AtomLineageMap.VisibleOriginsMatch rootLineages} :=
  Classical.choice (by
    obtain ⟨_, _, rootLineages, _, rootMatches⟩ :=
      context.root_call_argument_atomLineages originsAgree
    exact ⟨⟨rootLineages, rootMatches⟩⟩)

/-- After a successful positional hole match, obtain the full lineage map of
    any captured argument from the original input map. This connects exact
    execution-context paths to the argument occurrence chosen by
    `holeEntries`, including when the same argument is captured more than
    once. -/
theorem ExpansionContext.matched_hole_argument_lineages
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : CallLineageMap input}
    (covered : CallLineageMap.CoversCalls lineages)
    (head : Atom) (arguments : List Tree)
    (callShape : rootInput = .list (.atom head :: arguments))
    (parameters : List Tree) (holes : Holes)
    (matched : holeEntries parameters arguments = some holes)
    (name : String) (argument : Tree)
    (found : lookup name holes = some argument) :
    ∃ (rootPath : List Nat)
      (rootLocated : TreeAtPath input rootPath (.list (.atom head :: arguments)))
      (index : Nat) (argumentFound : arguments.get? index = some argument)
      (argumentLineages : CallLineageMap argument),
      argumentLineages = CallLineageMap.callArgument head arguments
        (lineages.subtree rootPath rootLocated) index argument argumentFound ∧
      CallLineageMap.CoversCalls argumentLineages := by
  obtain ⟨rootPath, rootLocated, rootLineages, rootLineagesEq, rootCovered⟩ :=
    context.root_call_argument_lineages covered
  have rootLocatedCall : TreeAtPath input rootPath (.list (.atom head :: arguments)) := by
    simpa [callShape] using rootLocated
  let callLineages := lineages.subtree rootPath rootLocatedCall
  have callCovered : CallLineageMap.CoversCalls callLineages :=
    CallLineageMap.subtree_coversCalls lineages rootPath rootLocatedCall covered
  obtain ⟨index, argumentFound, argumentLineages, mapEq, argumentCovered⟩ :=
    holeEntries_lookup_callArgumentLineages parameters arguments holes matched name
      argument found head callLineages callCovered
  exact ⟨rootPath, rootLocatedCall, index, argumentFound, argumentLineages, by
    simpa [callLineages] using mapEq, argumentCovered⟩

/-- Recover a captured hole argument's atom map from the surrounding source
    map, using the successful positional parameter match to choose its exact
    argument index. -/
theorem ExpansionContext.matched_hole_argument_atomLineages
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    {lineages : AtomLineageMap input}
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages)
    (head : Atom) (arguments : List Tree)
    (callShape : rootInput = .list (.atom head :: arguments))
    (parameters : List Tree) (holes : Holes)
    (matched : holeEntries parameters arguments = some holes)
    (name : String) (argument : Tree)
    (found : lookup name holes = some argument) :
    ∃ (rootPath : List Nat)
      (rootLocated : TreeAtPath input rootPath (.list (.atom head :: arguments)))
      (index : Nat) (argumentFound : arguments.get? index = some argument)
      (argumentLineages : AtomLineageMap argument),
      argumentLineages = AtomLineageMap.callArgument head arguments
        (lineages.subtree rootPath rootLocated) index argument argumentFound ∧
      AtomLineageMap.VisibleOriginsMatch argumentLineages := by
  obtain ⟨rootPath, rootLocated, _, rootLineagesEq, rootMatches⟩ :=
    context.root_call_argument_atomLineages originsAgree
  have rootLocatedCall : TreeAtPath input rootPath (.list (.atom head :: arguments)) := by
    simpa [callShape] using rootLocated
  let rootAtoms := lineages.subtree rootPath rootLocatedCall
  obtain ⟨index, argumentFound, argumentLineages, mapEq, argumentMatches⟩ :=
    holeEntries_lookup_callArgumentAtomLineages parameters arguments holes matched name argument
      found head rootAtoms (AtomLineageMap.subtree_visibleOriginsMatch lineages rootPath
        rootLocatedCall originsAgree)
  exact ⟨rootPath, rootLocatedCall, index, argumentFound, argumentLineages, by
    simpa [rootAtoms] using mapEq, argumentMatches⟩

/-- A successful rule match exposes a lineage map for every captured argument
    of the actual call input. Unlike a map reconstructed from atom origins,
    this map preserves the exact source occurrence and therefore remains
    valid when arguments contain nested calls or repeated hole values. -/
theorem RootExpansionEvidence.hole_argument_lineages
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (lineages : CallLineageMap input)
    (covered : CallLineageMap.CoversCalls lineages)
    (name : String) (argument : Tree)
    (found : lookup name evidence.holes = some argument) :
    ∃ (parameters : List Tree) (head : Atom) (arguments : List Tree)
      (rootPath : List Nat)
      (rootLocated : TreeAtPath input rootPath (.list (.atom head :: arguments)))
      (index : Nat) (argumentFound : arguments.get? index = some argument)
      (argumentLineages : CallLineageMap argument),
      input = .list (.atom head :: arguments) ∧
      holeEntries parameters arguments = some evidence.holes ∧
      argumentLineages = CallLineageMap.callArgument head arguments
        (lineages.subtree rootPath rootLocated) index argument argumentFound ∧
      CallLineageMap.CoversCalls argumentLineages := by
  obtain ⟨parameters, head, arguments, inputShape, holesMatched⟩ :=
    MacroTermination.successful_match_has_hole_arguments evidence.rule input
      evidence.holes evidence.template evidence.matched
  let context : ExpansionContext input input input input := .hole input input
  obtain ⟨rootPath, rootLocated, index, argumentFound, argumentLineages, mapEq,
      argumentCovered⟩ :=
    context.matched_hole_argument_lineages (lineages := lineages) covered head arguments inputShape
      parameters evidence.holes holesMatched name argument found
  exact ⟨parameters, head, arguments, rootPath, rootLocated, index, argumentFound,
    argumentLineages, inputShape, holesMatched, mapEq, argumentCovered⟩

/-- Extract the complete atom lineage of any captured argument from the
    current call's atom map. This supplies the argument maps required by the
    successful copy-lineage construction, including arguments duplicated by
    multiple template holes. -/
theorem RootExpansionEvidence.hole_argument_atomLineages
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (lineages : AtomLineageMap input)
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages)
    (name : String) (argument : Tree)
    (found : lookup name evidence.holes = some argument) :
    ∃ (parameters : List Tree) (head : Atom) (arguments : List Tree)
      (rootPath : List Nat)
      (rootLocated : TreeAtPath input rootPath (.list (.atom head :: arguments)))
      (index : Nat) (argumentFound : arguments.get? index = some argument)
      (argumentLineages : AtomLineageMap argument),
      input = .list (.atom head :: arguments) ∧
      holeEntries parameters arguments = some evidence.holes ∧
      argumentLineages = AtomLineageMap.callArgument head arguments
        (lineages.subtree rootPath rootLocated) index argument argumentFound ∧
      AtomLineageMap.VisibleOriginsMatch argumentLineages := by
  obtain ⟨parameters, head, arguments, inputShape, holesMatched⟩ :=
    MacroTermination.successful_match_has_hole_arguments evidence.rule input
      evidence.holes evidence.template evidence.matched
  let context : ExpansionContext input input input input := .hole input input
  obtain ⟨rootPath, rootLocated, index, argumentFound, argumentLineages, mapEq,
      argumentMatches⟩ :=
    context.matched_hole_argument_atomLineages (lineages := lineages) originsAgree head
      arguments inputShape parameters evidence.holes holesMatched name argument found
  exact ⟨parameters, head, arguments, rootPath, rootLocated, index, argumentFound,
    argumentLineages, inputShape, holesMatched, mapEq, argumentMatches⟩

/-- A canonical noncomputable choice of the source atom map for one captured
    argument, retaining its visible-origin proof for later copy construction. -/
noncomputable def RootExpansionEvidence.holeArgumentAtomLineage
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (lineages : AtomLineageMap input)
    (originsAgree : AtomLineageMap.VisibleOriginsMatch lineages)
    (name : String) (argument : Tree)
    (found : lookup name evidence.holes = some argument) :
    { argumentLineages : AtomLineageMap argument //
      AtomLineageMap.VisibleOriginsMatch argumentLineages } :=
  Classical.choice (by
    obtain ⟨_, _, _, _, _, _, _, argumentLineages, _, _, _, argumentMatches⟩ :=
      evidence.hole_argument_atomLineages lineages originsAgree name argument found
    exact ⟨⟨argumentLineages, argumentMatches⟩⟩)

/-- Every call in the result tree of one certified root copy receives the
    current rule as its immediate expansion parent. `ofHeadOrigin` retains the
    visible source marker; the outer `expandedBy` records the parent even when
    hole substitution leaves the atom's own `origin` unchanged. -/
def RootExpansionEvidence.outputLineages
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    CallLineageMap output :=
  CallLineageMap.expandedBy evidence.origin output

theorem RootExpansionEvidence.outputLineages_coverCalls
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    CallLineageMap.CoversCalls evidence.outputLineages := by
  exact CallLineageMap.expandedBy_coversCalls evidence.origin output

theorem TreeAtPath.list_cons_inv {items : List Tree} {index : Nat}
    {path : List Nat} {subtree : Tree}
    (located : TreeAtPath (.list items) (index :: path) subtree) :
    ∃ child, items.get? index = some child ∧ TreeAtPath child path subtree := by
  cases located with
  | child found inner => exact ⟨_, found, inner⟩

theorem ShapePreservingTreeCopy.source_path_of_noHoles
    {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : Tree}
    (copies : ShapePreservingTreeCopy copyOrigin holes renames source copied)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) source)
    {path : List Nat} {copiedSubtree : Tree}
    (located : TreeAtPath copied path copiedSubtree) :
    ∃ sourceSubtree, TreeAtPath source path sourceSubtree ∧
      ShapePreservingTreeCopy copyOrigin holes renames sourceSubtree copiedSubtree := by
  induction located generalizing source noHoles with
  | root tree => exact ⟨source, .root _, copies⟩
  | @child items index child path subtree found inner ih =>
      cases copies with
      | @atom sourceAtom output provenance =>
          cases provenance with
          | inherited argument renameMiss holeHit =>
              have keyMember : sourceAtom.name ∈ holes.map Prod.fst :=
                lookup_some_implies_mem_keys sourceAtom.name holes _ holeHit
              exact False.elim (noHoles sourceAtom (.here sourceAtom) keyMember)
      | list children =>
          obtain ⟨sourceChild, sourceFound, childCopy⟩ :=
            children.get?_source index found
          have childNoHoles : NoHoleOccurrence (holes.map Prod.fst) sourceChild := by
            intro atom occurs
            exact noHoles atom (.inList (tree_mem_of_get?_some sourceFound) occurs)
          obtain ⟨sourceSubtree, sourceInner, subtreeCopy⟩ :=
            ih childCopy childNoHoles
          exact ⟨sourceSubtree, .child sourceFound sourceInner, subtreeCopy⟩

/-- A formal-hole atom at any exact path in a recursively neutral template is
    copied to the captured argument at the corresponding output path. The
    path witnesses distinguish repeated copies of the same hole. -/
theorem CounterNeutralTreeCopies.hole_output_path
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : Tree}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes renames source copied)
    {path : List Nat} {head : Atom} {argument : Tree}
    (sourceSite : TreeAtPath source path (.atom head))
    (renameMiss : lookup head.name renames = none)
    (holeHit : lookup head.name holes = some argument) :
    ∃ outputPath, TreeAtPath copied outputPath argument := by
  induction path generalizing source copied head argument with
  | nil =>
      cases copies with
      | atom sourceAtom copiedAtom provenance =>
          cases sourceSite with
          | root _ =>
              have copiedEq := provenance.output_eq_of_holeHit renameMiss holeHit
              rw [copiedEq]
              exact ⟨[], .root argument⟩
      | list items copiedItems safe children => cases sourceSite
  | cons index rest ih =>
      cases copies with
      | atom sourceAtom copiedAtom provenance => cases sourceSite
      | list items copiedItems safe children =>
          cases sourceSite with
          | child found inner =>
              obtain ⟨sourceChild, sourceChildFound, sourceChildSite⟩ :=
                TreeAtPath.list_cons_inv (.child found inner)
              obtain ⟨copiedChild, copiedChildFound, childCopies⟩ :=
                children.at_index index sourceChildFound
              obtain ⟨suffix, copiedChildSite⟩ :=
                ih childCopies sourceChildSite renameMiss holeHit
              exact ⟨index :: suffix, .child copiedChildFound copiedChildSite⟩

/-- Connect an actual child expansion inside a copied hole argument to the
    parent template's checked static graph row. The hole may occur at any
    depth in a recursively neutral template; duplicated occurrences retain
    their separate exact source and output paths. -/
theorem RootExpansionEvidence.counterNeutral_hole_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    {templatePath : List Nat} {holeHead : Atom} {holeArgument : Tree}
    (templateHoleSite : TreeAtPath parent.template templatePath (.atom holeHead))
    (holeFound : lookup holeHead.name parent.holes = some holeArgument)
    {childPath : List Nat}
    (childInputSite : TreeAtPath holeArgument childPath childInput)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have copies := parent.counterNeutral_template_copies templateSafe
  obtain ⟨outputPath, outputHoleSite⟩ := copies.hole_output_path templateHoleSite
    (by simp [lookup]) holeFound
  obtain ⟨ruleName, arity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member childSignature
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have argumentCall : StaticCall rules [] holeArgument candidate :=
    childInputSite.liftStaticCall childCall
  have outputCall : StaticCall rules [] parentOutput candidate :=
    outputHoleSite.liftStaticCall argumentCall
  have holeKey : holeHead.name ∈ parent.holes.map Prod.fst :=
    lookup_some_implies_mem_keys holeHead.name parent.holes holeArgument holeFound
  have templateCall : StaticCall rules (parent.holes.map Prod.fst)
      parent.template candidate :=
    templateHoleSite.liftStaticCall
      (.substitutedExpression holeKey outputCall.target_mem_targetsOfAnyArity)
  have edge := staticCall_template_graphRows_edge graphFuel rules index parent.origin
    parent.rule tail (parent.holes.map Prod.fst) parent.template candidate edges
    templateCall parsed dependencyCheck graphAccepted
  exact ⟨candidate, edge, checkRanks_decreases ranksAccepted edge⟩

/-- For any child expansion selected at an exact path in the output of a
    neutral template copy, recover its source-template static call and checked
    parent edge. This unifies literal and hole-derived calls at arbitrary
    nesting depth for the ordinary recursive copy path. -/
theorem RootExpansionEvidence.counterNeutral_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    {outputPath : List Nat}
    (childInputSite : TreeAtPath parentOutput outputPath childInput)
    (index : Nat) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  obtain ⟨ruleName, arity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member childSignature
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have outputCall : StaticCall rules [] parentOutput candidate :=
    childInputSite.liftStaticCall childCall
  have copies := parent.counterNeutral_template_copies templateSafe
  have templateCall : StaticCall rules (parent.holes.map Prod.fst)
      parent.template candidate := copies.staticCall_lifts candidate outputCall
  have edge := staticCall_template_graphRows_edge graphFuel rules index parent.origin
    parent.rule tail (parent.holes.map Prod.fst) parent.template candidate edges
    templateCall parsed dependencyCheck graphAccepted
  exact ⟨candidate, edge, checkRanks_decreases ranksAccepted edge⟩

/-- Assemble a lineage map for a list from maps indexed by the exact child
    occurrence. The numeric path chooses the child; `TreeAtPath` is used only
    to justify that the chosen child and suffix really describe the atom. -/
noncomputable def AtomLineageMap.ofList {items : List Tree}
    (childLineages : ∀ (index : Nat) (child : Tree),
      items.get? index = some child → AtomLineageMap child) :
    AtomLineageMap (.list items) := by
  intro path atom located
  cases path with
  | nil => exact .initial
  | cons index suffix =>
      let occurrence := TreeAtPath.list_cons_inv located
      let child := Classical.choose occurrence
      let occurrenceFacts := Classical.choose_spec occurrence
      exact childLineages index child occurrenceFacts.1 suffix atom occurrenceFacts.2

theorem AtomLineageMap.ofList_visibleOriginsMatch {items : List Tree}
    (childLineages : ∀ (index : Nat) (child : Tree),
      items.get? index = some child → AtomLineageMap child)
    (childOriginsMatch : ∀ (index : Nat) (child : Tree)
      (found : items.get? index = some child),
      AtomLineageMap.VisibleOriginsMatch (childLineages index child found)) :
    AtomLineageMap.VisibleOriginsMatch (AtomLineageMap.ofList childLineages) := by
  intro path atom located
  cases path with
  | nil => cases located
  | cons index suffix =>
      let occurrence := TreeAtPath.list_cons_inv located
      let child := Classical.choose occurrence
      let occurrenceFacts := Classical.choose_spec occurrence
      exact childOriginsMatch index child occurrenceFacts.1 suffix atom occurrenceFacts.2

/-- The path-indexed lineage map of the whole copied list, obtained directly
    from its atom-copy derivation and the maps for captured hole arguments. -/
noncomputable def AtomListCopies.outputLineages {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (sourceLineages : ∀ (index : Nat) (head : Atom),
      source.get? index = some (.atom head) → CallLineage)
    (sourceOriginsMatch : ∀ (index : Nat) (head : Atom)
      (found : source.get? index = some (.atom head)),
      (sourceLineages index head found).visibleOrigin = callOriginOf head)
    (argumentLineages : ∀ (index : Nat) (head : Atom) (argument : Tree),
      source.get? index = some (.atom head) → lookup head.name holes = some argument →
        AtomLineageMap argument)
    (argumentOriginsMatch : ∀ (index : Nat) (head : Atom) (argument : Tree)
      (sourceFound : source.get? index = some (.atom head))
      (holeFound : lookup head.name holes = some argument),
      AtomLineageMap.VisibleOriginsMatch
        (argumentLineages index head argument sourceFound holeFound)) :
    AtomLineageMap (.list copied) := by
  let childLineages := Classical.choose (copies.exists_childLineages sourceLineages
    sourceOriginsMatch argumentLineages argumentOriginsMatch)
  exact AtomLineageMap.ofList childLineages

theorem AtomListCopies.outputLineages_visibleOriginsMatch {copyOrigin : Nat} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (sourceLineages : ∀ (index : Nat) (head : Atom),
      source.get? index = some (.atom head) → CallLineage)
    (sourceOriginsMatch : ∀ (index : Nat) (head : Atom)
      (found : source.get? index = some (.atom head)),
      (sourceLineages index head found).visibleOrigin = callOriginOf head)
    (argumentLineages : ∀ (index : Nat) (head : Atom) (argument : Tree),
      source.get? index = some (.atom head) → lookup head.name holes = some argument →
        AtomLineageMap argument)
    (argumentOriginsMatch : ∀ (index : Nat) (head : Atom) (argument : Tree)
      (sourceFound : source.get? index = some (.atom head))
      (holeFound : lookup head.name holes = some argument),
      AtomLineageMap.VisibleOriginsMatch
        (argumentLineages index head argument sourceFound holeFound)) :
    AtomLineageMap.VisibleOriginsMatch
      (copies.outputLineages sourceLineages sourceOriginsMatch argumentLineages
        argumentOriginsMatch) := by
  let childLineages := Classical.choose (copies.exists_childLineages sourceLineages
    sourceOriginsMatch argumentLineages argumentOriginsMatch)
  have childMatches := Classical.choose_spec (copies.exists_childLineages sourceLineages
    sourceOriginsMatch argumentLineages argumentOriginsMatch)
  exact AtomLineageMap.ofList_visibleOriginsMatch childLineages childMatches

/-- Construct the copied flat-list lineage map for a certified root
    expansion using the call's actual atom ancestry for every hole argument.
    This closes the argument-map premises for the atom-list copy case without
    asking a caller to supply unrelated per-hole maps. -/
theorem RootExpansionEvidence.atom_list_copy_lineages
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (inputLineages : AtomLineageMap input)
    (inputOriginsMatch : AtomLineageMap.VisibleOriginsMatch inputLineages)
    {sourceItems copiedItems : List Tree}
    (templateShape : evidence.template = .list sourceItems)
    (outputShape : output = .list copiedItems)
    (copies : AtomListCopies evidence.origin evidence.holes [] sourceItems copiedItems) :
    ∃ outputLineages : AtomLineageMap (.list copiedItems),
      AtomLineageMap.VisibleOriginsMatch outputLineages := by
  let sourceLineages : ∀ (index : Nat) (head : Atom),
      sourceItems.get? index = some (.atom head) → CallLineage :=
    fun _ head _ => CallLineage.ofHeadOrigin head
  have sourceOriginsMatch : ∀ (index : Nat) (head : Atom)
      (found : sourceItems.get? index = some (.atom head)),
      (sourceLineages index head found).visibleOrigin = callOriginOf head := by
    intro index head found
    exact CallLineage.visibleOrigin_ofHeadOrigin head
  let argumentLineages := fun (index : Nat) (head : Atom) (argument : Tree)
      (_ : sourceItems.get? index = some (.atom head))
      (holeFound : lookup head.name evidence.holes = some argument) =>
    (evidence.holeArgumentAtomLineage inputLineages inputOriginsMatch head.name argument
      holeFound).val
  have argumentOriginsMatch : ∀ (index : Nat) (head : Atom) (argument : Tree)
      (sourceFound : sourceItems.get? index = some (.atom head))
      (holeFound : lookup head.name evidence.holes = some argument),
      AtomLineageMap.VisibleOriginsMatch
        (argumentLineages index head argument sourceFound holeFound) := by
    intro index head argument sourceFound holeFound
    exact (evidence.holeArgumentAtomLineage inputLineages inputOriginsMatch head.name argument
      holeFound).property
  exact ⟨copies.outputLineages sourceLineages sourceOriginsMatch argumentLineages
      argumentOriginsMatch,
    copies.outputLineages_visibleOriginsMatch sourceLineages sourceOriginsMatch
      argumentLineages argumentOriginsMatch⟩

/-- Derive the atom-list copy certificate from the actual successful root
    copy whenever its list branch is the ordinary `copyMany` branch. The
    branch equation is explicit so callers must establish that the special
    macro-call/lambda/let/match dispatch did not select another operation. -/
theorem RootExpansionEvidence.atom_list_copy_lineages_of_copyMany
    (rules : List (Nat × Tree)) (copyFuel : Nat)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (inputLineages : AtomLineageMap input)
    (inputOriginsMatch : AtomLineageMap.VisibleOriginsMatch inputLineages)
    {sourceItems copiedItems : List Tree}
    (templateShape : evidence.template = .list sourceItems)
    (outputShape : output = .list copiedItems)
    (allAtoms : ∀ tree, tree ∈ sourceItems → ∃ atom, tree = .atom atom)
    (copyAsMany : copyWithMacros (macroNames rules) (copyFuel + 1)
        evidence.origin evidence.holes []
        fresh (.list sourceItems) =
      (copyManyWithMacros (macroNames rules) copyFuel evidence.origin evidence.holes []
        fresh sourceItems).map (fun result => (.list result.1, result.2))) :
    ∃ outputLineages : AtomLineageMap (.list copiedItems),
      AtomLineageMap.VisibleOriginsMatch outputLineages := by
  have rootCopy : copyWithMacros (macroNames rules) (copyFuel + 1)
      evidence.origin evidence.holes []
      fresh (.list sourceItems) = some (.list copiedItems, final) := by
    simpa [templateShape, outputShape] using evidence.copied
  rw [copyAsMany] at rootCopy
  have manyAccepted : copyManyWithMacros (macroNames rules) copyFuel evidence.origin
      evidence.holes [] fresh sourceItems = some (copiedItems, final) := by
    cases manyResult : copyManyWithMacros (macroNames rules) copyFuel evidence.origin
        evidence.holes [] fresh sourceItems with
    | none => simp [manyResult] at rootCopy
    | some result =>
        rcases result with ⟨manyItems, manyFinal⟩
        have pairEq : manyItems = copiedItems ∧ manyFinal = final := by
          simpa [manyResult] using rootCopy
        rcases pairEq with ⟨rfl, rfl⟩
        rfl
  exact evidence.atom_list_copy_lineages inputLineages inputOriginsMatch templateShape
    outputShape (copyMany_atom_list_success_has_provenance_any_fuel
      (macroNames rules) copyFuel evidence.origin fresh evidence.holes [] sourceItems copiedItems
      final allAtoms manyAccepted)

theorem RootExpansionEvidence.atom_list_copy_provenance_of_copyMany
    (rules : List (Nat × Tree)) (copyFuel : Nat)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    {sourceItems copiedItems : List Tree}
    (templateShape : evidence.template = .list sourceItems)
    (outputShape : output = .list copiedItems)
    (allAtoms : ∀ tree, tree ∈ sourceItems → ∃ atom, tree = .atom atom)
    (copyAsMany : copyWithMacros (macroNames rules) (copyFuel + 1)
        evidence.origin evidence.holes [] fresh (.list sourceItems) =
      (copyManyWithMacros (macroNames rules) copyFuel evidence.origin evidence.holes []
        fresh sourceItems).map (fun result => (.list result.1, result.2))) :
    AtomListCopies evidence.origin evidence.holes [] sourceItems copiedItems := by
  have rootCopy : copyWithMacros (macroNames rules) (copyFuel + 1)
      evidence.origin evidence.holes [] fresh (.list sourceItems) =
      some (.list copiedItems, final) := by
    simpa [templateShape, outputShape] using evidence.copied
  rw [copyAsMany] at rootCopy
  have manyAccepted : copyManyWithMacros (macroNames rules) copyFuel evidence.origin
      evidence.holes [] fresh sourceItems = some (copiedItems, final) := by
    cases manyResult : copyManyWithMacros (macroNames rules) copyFuel evidence.origin
        evidence.holes [] fresh sourceItems with
    | none => simp [manyResult] at rootCopy
    | some result =>
        rcases result with ⟨manyItems, manyFinal⟩
        have pairEq : manyItems = copiedItems ∧ manyFinal = final := by
          simpa [manyResult] using rootCopy
        rcases pairEq with ⟨rfl, rfl⟩
        rfl
  exact copyMany_atom_list_success_has_provenance_any_fuel (macroNames rules) copyFuel
    evidence.origin fresh evidence.holes [] sourceItems copiedItems final allAtoms manyAccepted

/-- Obtain the flat-list hole-child rank edge directly from a successful
    root copy, discharging `AtomListCopies` from the ordinary `copyMany`
    branch equation. -/
theorem RootExpansionEvidence.atom_list_hole_child_rank_edge_of_copyMany
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput childFresh)
    {sourceItems copiedItems : List Tree}
    (templateShape : parent.template = .list sourceItems)
    (outputShape : parentOutput = .list copiedItems)
    (allAtoms : ∀ tree, tree ∈ sourceItems → ∃ atom, tree = .atom atom)
    (copyAsMany : copyWithMacros (macroNames rules) (copyFuel + 1)
        parent.origin parent.holes [] parentFresh (.list sourceItems) =
      (copyManyWithMacros (macroNames rules) copyFuel parent.origin parent.holes []
        parentFresh sourceItems).map (fun result => (.list result.1, result.2)))
    (index : Nat) (holeHead : Atom) (holeArgument : Tree)
    (sourceAt : sourceItems.get? index = some (.atom holeHead))
    (holeFound : lookup holeHead.name parent.holes = some holeArgument)
    (childSubtree : TreeSubtree childInput holeArgument)
    (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule = some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have copies := parent.atom_list_copy_provenance_of_copyMany rules copyFuel
    templateShape outputShape allAtoms copyAsMany
  exact parent.atom_list_hole_child_rank_edge graphFuel rules copyFuel parentFresh
    child templateShape outputShape copies index holeHead holeArgument sourceAt holeFound
    childSubtree tail dependencies edges ranks parsed dependencyCheck graphAccepted ranksAccepted

/-- A successful executable copy of an atom-only list yields a complete
    output lineage map. Hole occurrences inherit the supplied argument map,
    while copied template atoms are attributed to the current rule. -/
theorem copyMany_atom_list_success_lineages (macros : List String)
    (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (sourceLineages : ∀ (index : Nat) (head : Atom),
      source.get? index = some (.atom head) → CallLineage)
    (sourceOriginsMatch : ∀ (index : Nat) (head : Atom)
      (found : source.get? index = some (.atom head)),
      (sourceLineages index head found).visibleOrigin = callOriginOf head)
    (argumentLineages : ∀ (index : Nat) (head : Atom) (argument : Tree),
      source.get? index = some (.atom head) → lookup head.name holes = some argument →
        AtomLineageMap argument)
    (argumentOriginsMatch : ∀ (index : Nat) (head : Atom) (argument : Tree)
      (sourceFound : source.get? index = some (.atom head))
      (holeFound : lookup head.name holes = some argument),
      AtomLineageMap.VisibleOriginsMatch
        (argumentLineages index head argument sourceFound holeFound))
    (accepted : copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    ∃ outputLineages : AtomLineageMap (.list copied),
      AtomLineageMap.VisibleOriginsMatch outputLineages := by
  have copies := copyMany_atom_list_success_has_provenance_any_fuel macros fuel copyOrigin
    fresh holes renames source copied final allAtoms accepted
  exact ⟨copies.outputLineages sourceLineages sourceOriginsMatch argumentLineages
      argumentOriginsMatch,
    copies.outputLineages_visibleOriginsMatch sourceLineages sourceOriginsMatch
      argumentLineages argumentOriginsMatch⟩

/-- Project the atom map from a successful atom-list copy to every call head
    in that output list. This is the call-level map consumed by the CStep
    selected-call extractor. -/
theorem copyMany_atom_list_success_callLineages (macros : List String)
    (fuel copyOrigin fresh : Nat) (holes : Holes) (renames : Renames)
    (source copied : List Tree) (final : Nat)
    (allAtoms : ∀ tree, tree ∈ source → ∃ atom, tree = .atom atom)
    (sourceLineages : ∀ (index : Nat) (head : Atom),
      source.get? index = some (.atom head) → CallLineage)
    (sourceOriginsMatch : ∀ (index : Nat) (head : Atom)
      (found : source.get? index = some (.atom head)),
      (sourceLineages index head found).visibleOrigin = callOriginOf head)
    (argumentLineages : ∀ (index : Nat) (head : Atom) (argument : Tree),
      source.get? index = some (.atom head) → lookup head.name holes = some argument →
        AtomLineageMap argument)
    (argumentOriginsMatch : ∀ (index : Nat) (head : Atom) (argument : Tree)
      (sourceFound : source.get? index = some (.atom head))
      (holeFound : lookup head.name holes = some argument),
      AtomLineageMap.VisibleOriginsMatch
        (argumentLineages index head argument sourceFound holeFound))
    (accepted : copyManyWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    ∃ callLineages : CallLineageMap (.list copied),
      CallLineageMap.CoversCalls callLineages := by
  obtain ⟨atomLineages, atomMatches⟩ := copyMany_atom_list_success_lineages macros fuel
    copyOrigin fresh holes renames source copied final allAtoms sourceLineages
    sourceOriginsMatch argumentLineages argumentOriginsMatch accepted
  let callLineages := CallLineageMap.ofAtomLineages atomLineages
  exact ⟨callLineages, CallLineageMap.ofAtomLineages_coversCalls atomLineages atomMatches⟩

/-- In the singleton atom-list case, when the head is not itself expanded as
    a macro call, the executable list copier is exactly its `copyMany` branch.
    This supplies the operational equation required to derive provenance from
    a root expansion certificate for a one-hole list. -/
theorem copyWithMacros_single_atom_list_eq_copyMany
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (head : Atom)
    (rootMacroBranch : (macros.contains head.name && (lookup head.name holes).isNone) = false) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.list [.atom head]) =
      (copyManyWithMacros macros fuel origin holes renames fresh [.atom head]).map
        (fun result => (.list result.1, result.2)) := by
  have rootMacroNo : ¬ (macros.contains head.name = true ∧
      (lookup head.name holes).isNone = true) := by
    intro branch
    have branchTrue : (macros.contains head.name && (lookup head.name holes).isNone) = true := by
      simp [branch]
    rw [rootMacroBranch] at branchTrue
    cases branchTrue
  have bindMap : ∀ (result : Option (List Tree × Nat)),
      result.bind (fun pair : List Tree × Nat => some (Tree.list pair.1, pair.2)) =
        result.map (fun pair : List Tree × Nat => (Tree.list pair.1, pair.2)) := by
    intro result
    cases result <;> rfl
  simpa [copyWithMacros, operations, rootMacroNo, copyManyWithMacros] using
    bindMap (copyManyWithMacros macros fuel origin holes renames fresh [.atom head])

def atomTreesRootMacroBranchDisabled (macros : List String) (holes : Holes) :
    List Atom → Prop
  | [] => True
  | head :: _ =>
      (macros.contains head.name && (lookup head.name holes).isNone) = false

/-- The ordinary list-copy equation for any flat atom list. The guards rule
    out the two cases handled by different copy operations: a macro call at
    the list root and the special `match` dispatcher. Lambda and let dispatch
    cannot match because their required parameter/binding child is a list. -/
theorem copyWithMacros_atomTrees_eq_copyMany
    (macros : List String) (fuel origin fresh : Nat) (holes : Holes)
    (renames : Renames) (atoms : List Atom)
    (headSafe : atomTreesHeadNotMatch atoms)
    (rootBranchDisabled : atomTreesRootMacroBranchDisabled macros holes atoms) :
    copyWithMacros macros (fuel + 1) origin holes renames fresh (.list (atomTrees atoms)) =
      (copyManyWithMacros macros fuel origin holes renames fresh (atomTrees atoms)).map
        (fun result => (.list result.1, result.2)) := by
  have bindMap : ∀ (result : Option (List Tree × Nat)),
      result.bind (fun pair : List Tree × Nat => some (Tree.list pair.1, pair.2)) =
        result.map (fun pair : List Tree × Nat => (Tree.list pair.1, pair.2)) := by
    intro result
    cases result <;> rfl
  cases atoms with
  | nil =>
      simpa [copyWithMacros, operations, atomTrees, copyManyWithMacros] using
        bindMap (copyManyWithMacros macros fuel origin holes renames fresh [])
  | cons head tail =>
      have rootMacroBranch :
          (macros.contains head.name && (lookup head.name holes).isNone) = false := by
        simpa [atomTreesRootMacroBranchDisabled] using rootBranchDisabled
      have rootMacroNo : ¬ (macros.contains head.name = true ∧
          (lookup head.name holes).isNone = true) := by
        intro branch
        have branchTrue :
            (macros.contains head.name && (lookup head.name holes).isNone) = true := by
          simp [branch]
        rw [rootMacroBranch] at branchTrue
        cases branchTrue
      cases tail with
      | nil =>
          simpa [atomTrees] using copyWithMacros_single_atom_list_eq_copyMany macros fuel
            origin fresh holes renames head rootMacroBranch
      | cons second rest =>
          cases rest with
          | nil =>
              simpa [copyWithMacros, operations, atomTrees, rootMacroNo,
                copyManyWithMacros] using bindMap
                  (copyManyWithMacros macros fuel origin holes renames fresh
                    [.atom head, .atom second])
          | cons third rest =>
              have headNotMatch : head.name ≠ "match" := by
                simpa [atomTreesHeadNotMatch] using headSafe
              simpa [copyWithMacros, operations, atomTrees, rootMacroNo,
                copyManyWithMacros, named, headNotMatch] using bindMap
                  (copyManyWithMacros macros fuel origin holes renames fresh
                    (.atom head :: .atom second :: .atom third :: atomTrees rest))

theorem atomTrees_member_is_atom (atoms : List Atom) (tree : Tree)
    (member : tree ∈ atomTrees atoms) : ∃ atom, tree = .atom atom := by
  induction atoms with
  | nil => simp [atomTrees] at member
  | cons head tail ih =>
      simp only [atomTrees, List.mem_cons] at member
      rcases member with same | inTail
      · exact ⟨head, same⟩
      · exact ih inTail

/-- Specialize root-copy lineage construction to a flat atom-list template.
    Unlike the more general decomposition theorem, the ordinary-copy branch
    equation is proved here from the executable copier and its two dispatch
    guards. -/
theorem RootExpansionEvidence.atomTrees_copy_lineages
    (rules : List (Nat × Tree))
    (evidence : RootExpansionEvidence rules (fuel + 1) fresh input output final)
    (inputLineages : AtomLineageMap input)
    (inputOriginsMatch : AtomLineageMap.VisibleOriginsMatch inputLineages)
    (atoms : List Atom) (copiedItems : List Tree)
    (templateShape : evidence.template = .list (atomTrees atoms))
    (outputShape : output = .list copiedItems)
    (headSafe : atomTreesHeadNotMatch atoms)
    (rootBranchDisabled : atomTreesRootMacroBranchDisabled (macroNames rules)
      evidence.holes atoms) :
    ∃ outputLineages : AtomLineageMap (.list copiedItems),
      AtomLineageMap.VisibleOriginsMatch outputLineages := by
  have allAtoms : ∀ tree, tree ∈ atomTrees atoms → ∃ atom, tree = .atom atom := by
    intro tree member
    exact atomTrees_member_is_atom atoms tree member
  have copyAsMany := copyWithMacros_atomTrees_eq_copyMany (macroNames rules) fuel
    evidence.origin fresh evidence.holes [] atoms headSafe rootBranchDisabled
  exact evidence.atom_list_copy_lineages_of_copyMany rules fuel inputLineages
    inputOriginsMatch templateShape outputShape allAtoms copyAsMany

theorem RootExpansionEvidence.atomTrees_copy_provenance
    (rules : List (Nat × Tree))
    (evidence : RootExpansionEvidence rules (fuel + 1) fresh input output final)
    (atoms : List Atom) (copiedItems : List Tree)
    (templateShape : evidence.template = .list (atomTrees atoms))
    (outputShape : output = .list copiedItems)
    (headSafe : atomTreesHeadNotMatch atoms)
    (rootBranchDisabled : atomTreesRootMacroBranchDisabled (macroNames rules)
      evidence.holes atoms) :
    AtomListCopies evidence.origin evidence.holes [] (atomTrees atoms) copiedItems := by
  have allAtoms : ∀ tree, tree ∈ atomTrees atoms → ∃ atom, tree = .atom atom := by
    intro tree member
    exact atomTrees_member_is_atom atoms tree member
  have copyAsMany := copyWithMacros_atomTrees_eq_copyMany (macroNames rules) fuel
    evidence.origin fresh evidence.holes [] atoms headSafe rootBranchDisabled
  exact evidence.atom_list_copy_provenance_of_copyMany rules fuel templateShape outputShape
    allAtoms copyAsMany

/-- A flat atom-list root copy can now initialize the next lineage-carrying
    machine state from the actual source state's atom map and copy evidence.
    The context locates the selected call and transports the constructed
    output map while preserving unrelated calls elsewhere in the tree. -/
noncomputable def CStep.after_atomTrees_copy_lineages
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target)
    (copyFuel : Nat) (sourceFuel : source.execution.fuel = copyFuel + 1)
    (rootInput rootOutput : Tree)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) source.execution.fresh
      rootInput rootOutput target.fresh)
    (context : ExpansionContext rootInput rootOutput source.execution.tree target.tree)
    (atoms : List Atom) (copiedItems : List Tree)
    (templateShape : evidence.template = .list (atomTrees atoms))
    (outputShape : rootOutput = .list copiedItems)
    (headSafe : atomTreesHeadNotMatch atoms)
    (rootBranchDisabled : atomTreesRootMacroBranchDisabled (macroNames rules)
      evidence.holes atoms) : ExpansionStateWithLineage := by
  let inputMapSpec := context.rootCallArgumentAtomLineage source.atomLineages
    source.atomOriginsMatch
  let inputLineages := inputMapSpec.val
  let inputMatches := inputMapSpec.property
  let outputLineages := evidence.atomTrees_copy_lineages rules inputLineages inputMatches
    atoms copiedItems templateShape outputShape headSafe rootBranchDisabled
  let rootLineages := Classical.choose outputLineages
  have rootMatches := Classical.choose_spec outputLineages
  let rootLineagesInOutput : AtomLineageMap rootOutput := outputShape ▸ rootLineages
  have rootMatchesInOutput : AtomLineageMap.VisibleOriginsMatch rootLineagesInOutput := by
    cases outputShape
    exact rootMatches
  exact source.afterCStep_withRootLineages rules step context rootLineagesInOutput
    rootMatchesInOutput

/-- For a nonempty selected path, a static call beneath an atom-list copy
    must have come from the exact hole occurrence at its first path index.
    Literal and renamed atoms cannot contain a static call under the empty
    hole environment. -/
theorem AtomListCopies.inherited_static_call_at_nonempty_path {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (index : Nat) (path : List Nat) (rootInput : Tree) (target : Nat)
    (located : TreeAtPath (.list copied) (index :: path) rootInput)
    (call : StaticCall rules [] rootInput target) :
    ∃ holeHead holeArgument,
      source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧
      lookup holeHead.name holes = some holeArgument ∧
      TreeAtPath holeArgument path rootInput := by
  obtain ⟨copiedAtIndex, copiedAtIndexFound, nestedPath⟩ :=
    TreeAtPath.list_cons_inv located
  obtain ⟨holeHead, sourceAt, provenance⟩ :=
    copies.provenance_at_index index copiedAtIndexFound
  have callAtCopiedIndex : StaticCall rules [] copiedAtIndex target :=
    nestedPath.liftStaticCall call
  cases copiedAtIndex with
  | atom atom =>
      cases callAtCopiedIndex with
      | substitutedExpression headIsHole _ => simp at headIsHole
  | list items =>
      obtain ⟨argument, outputEq, renameMiss, holeHit⟩ :=
        provenance.inherited_of_list ⟨items, rfl⟩
      cases outputEq
      exact ⟨holeHead, .list items, sourceAt, renameMiss, holeHit, nestedPath⟩

/-- Lift the exact source-call lineage through one hole-copy occurrence. The
    destination path keeps the selected list index, so two uses of the same
    hole receive separate occurrence records even when their subtrees are
    structurally equal. -/
theorem AtomListCopies.inherited_call_lineage_at_nonempty_path {copyOrigin : Nat}
    {rules : List (Nat × Tree)} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (index : Nat) (path : List Nat) (rootInput : Tree) (target : Nat)
    (located : TreeAtPath (.list copied) (index :: path) rootInput)
    (call : StaticCall rules [] rootInput target)
    (head : Atom) (arguments : List Tree)
    (callShape : rootInput = .list (.atom head :: arguments))
    (sourceLineage : CallLineage)
    (sourceVisible : sourceLineage.visibleOrigin = callOriginOf head) :
    ∃ holeHead holeArgument,
      source.get? index = some (.atom holeHead) ∧
      lookup holeHead.name renames = none ∧
      lookup holeHead.name holes = some holeArgument ∧
      TreeAtPath holeArgument path rootInput ∧
      ∃ lineage,
        lineage = CallLineage.throughHole copyOrigin sourceLineage ∧
        CallLineage.visibleOrigin lineage = callOriginOf head := by
  obtain ⟨holeHead, holeArgument, sourceAt, renameMiss, holeHit, argumentPath⟩ :=
    copies.inherited_static_call_at_nonempty_path index path rootInput target located call
  let lineage := CallLineage.throughHole copyOrigin sourceLineage
  have visible : CallLineage.visibleOrigin lineage = callOriginOf head := by
    simp [lineage, CallLineage.visibleOrigin, sourceVisible]
  exact ⟨holeHead, holeArgument, sourceAt, renameMiss, holeHit, argumentPath,
    lineage, rfl, visible⟩

/-- Resolve the inherited lineage from the exact source argument path instead
    of accepting an unrelated lineage witness. The argument may contain any
    syntax, and the destination list index distinguishes repeated copies of
    the same hole value. -/
theorem AtomListCopies.inherited_call_lineage_from_map_at_nonempty_path
    {copyOrigin : Nat} {rules : List (Nat × Tree)} {holes : Holes}
    {renames : Renames} {source copied : List Tree}
    (copies : AtomListCopies copyOrigin holes renames source copied)
    (index : Nat) (path : List Nat) (rootInput : Tree) (target : Nat)
    (located : TreeAtPath (.list copied) (index :: path) rootInput)
    (call : StaticCall rules [] rootInput target)
    (head : Atom) (arguments : List Tree)
    (callShape : rootInput = .list (.atom head :: arguments))
    (lineagesFor : ∀ (holeHead : Atom) (holeArgument : Tree),
      source.get? index = some (.atom holeHead) →
      lookup holeHead.name holes = some holeArgument → CallLineageMap holeArgument)
    (lineagesCover : ∀ (holeHead : Atom) (holeArgument : Tree)
      (sourceAt : source.get? index = some (.atom holeHead))
      (holeHit : lookup holeHead.name holes = some holeArgument),
      CallLineageMap.CoversCalls (lineagesFor holeHead holeArgument sourceAt holeHit)) :
    ∃ (holeHead : Atom) (holeArgument : Tree)
      (sourceAt : source.get? index = some (.atom holeHead))
      (renameMiss : lookup holeHead.name renames = none)
      (holeHit : lookup holeHead.name holes = some holeArgument)
      (argumentCall : TreeAtPath holeArgument path (.list (.atom head :: arguments)))
      (sourceLineage lineage : CallLineage),
      sourceLineage = lineagesFor holeHead holeArgument sourceAt holeHit
        path head arguments argumentCall ∧
      lineage = CallLineage.throughHole copyOrigin sourceLineage ∧
      CallLineage.visibleOrigin lineage = callOriginOf head := by
  obtain ⟨holeHead, holeArgument, sourceAt, renameMiss, holeHit, argumentPath⟩ :=
    copies.inherited_static_call_at_nonempty_path index path rootInput target located call
  have argumentCall : TreeAtPath holeArgument path (.list (.atom head :: arguments)) := by
    simpa [callShape] using argumentPath
  let argumentLineages := lineagesFor holeHead holeArgument sourceAt holeHit
  let sourceLineage := argumentLineages path head arguments argumentCall
  let lineage := CallLineage.throughHole copyOrigin sourceLineage
  have sourceVisible : CallLineage.visibleOrigin sourceLineage = callOriginOf head :=
    lineagesCover holeHead holeArgument sourceAt holeHit path head arguments argumentCall
  have visible : CallLineage.visibleOrigin lineage = callOriginOf head := by
    simp [lineage, CallLineage.visibleOrigin, sourceVisible]
  exact ⟨holeHead, holeArgument, sourceAt, renameMiss, holeHit, argumentCall,
    sourceLineage, lineage, rfl, rfl, visible⟩

private theorem mem_append_or_context {α : Type} (item : α) (left right : List α)
    (member : item ∈ left ++ right) : item ∈ left ∨ item ∈ right := by
  induction left with
  | nil => simp at member ⊢; exact member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | member
      · exact Or.inl (Or.inl same)
      · rcases ih member with inLeft | inRight
        · exact Or.inl (Or.inr inLeft)
        · exact Or.inr inRight

theorem ExpansionContext.origins_valid {rules : List (Nat × Tree)}
    {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output)
    (inputValid : TreeOriginsValid rules input)
    (rootOutputValid : TreeOriginsValid rules rootOutput) :
    TreeOriginsValid rules output := by
  refine ExpansionContext.rec
    (motive_1 := fun _ rootOutput input output _ =>
      TreeOriginsValid rules input → TreeOriginsValid rules rootOutput →
        TreeOriginsValid rules output)
    (motive_2 := fun _ rootOutput inputs outputs _ =>
      TreeListOriginsValid rules inputs → TreeOriginsValid rules rootOutput →
        TreeListOriginsValid rules outputs)
    ?_ ?_ ?_ ?_ context inputValid rootOutputValid
  · intro input output inputValid rootOutputValid
    exact rootOutputValid
  · intro rootInput rootOutput inputs outputs children childrenValid inputValid rootOutputValid
    have inputItemsValid : TreeListOriginsValid rules inputs := by
      intro item member atom occurs
      exact inputValid atom (.inList member occurs)
    have outputItemsValid := childrenValid inputItemsValid rootOutputValid
    intro atom occurs
    cases occurs with
    | inList member nested => exact outputItemsValid _ member atom nested
  · intro before after rootInput rootOutput selectedInput selectedOutput inner innerValid
      inputValid rootOutputValid
    have selectedInputValid : TreeOriginsValid rules selectedInput :=
      inputValid selectedInput (List.mem_append_of_mem_right before (by simp))
    have selectedOutputValid := innerValid selectedInputValid rootOutputValid
    intro tree member
    rcases mem_append_or_context tree before (selectedOutput :: after) member with
      beforeMember | selectedAndAfter
    · exact inputValid tree (List.mem_append_of_mem_left _ beforeMember)
    · simp only [List.mem_cons] at selectedAndAfter
      rcases selectedAndAfter with selected | afterMember
      · subst tree
        exact selectedOutputValid
      · exact inputValid tree (List.mem_append_of_mem_right before
          (List.mem_cons_of_mem _ afterMember))
  · intro head rootInput rootOutput inputs outputs rest restValid inputValid rootOutputValid
    intro tree member
    simp only [List.mem_cons] at member
    rcases member with same | inTail
    · subst tree
      exact inputValid head (by simp)
    · have tailInputValid : TreeListOriginsValid rules inputs := by
        intro item itemMember
        exact inputValid item (List.mem_cons_of_mem _ itemMember)
      exact restValid tailInputValid rootOutputValid tree inTail

theorem ExpansionContext.root_subtree {rootInput rootOutput input output : Tree}
    (context : ExpansionContext rootInput rootOutput input output) :
    TreeSubtree rootInput input := by
  refine ExpansionContext.rec
    (motive_1 := fun rootInput _ input _ _ => TreeSubtree rootInput input)
    (motive_2 := fun rootInput _ inputs _ _ =>
      ∃ selected, selected ∈ inputs ∧ TreeSubtree rootInput selected)
    ?_ ?_ ?_ ?_ context
  · intro input output
    exact .refl input
  · intro rootInput rootOutput inputs outputs children childrenRoot
    obtain ⟨selected, member, subtree⟩ := childrenRoot
    exact .child subtree (.listMember selected inputs member)
  · intro before after rootInput rootOutput selectedInput selectedOutput inner innerRoot
    exact ⟨selectedInput, List.mem_append_of_mem_right before (by simp), innerRoot⟩
  · intro head rootInput rootOutput inputs outputs rest restRoot
    obtain ⟨selected, member, subtree⟩ := restRoot
    exact ⟨selected, List.mem_cons_of_mem head member, subtree⟩

mutual
  inductive RootLocatedStep (rules : List (Nat × Tree)) (fuel fresh final : Nat) :
      Tree → Tree → Prop where
    | root {input output : Tree} :
        RootExpansionEvidence rules fuel fresh input output final →
        RootLocatedStep rules fuel fresh final input output
    | inList {items outputs : List Tree} :
        RootLocatedItems rules fuel fresh final items outputs →
        RootLocatedStep rules fuel fresh final (.list items) (.list outputs)

  inductive RootLocatedItems (rules : List (Nat × Tree)) (fuel fresh final : Nat) :
      List Tree → List Tree → Prop where
    | head {input output : Tree} {tail : List Tree} :
        RootLocatedStep rules fuel fresh final input output →
        RootLocatedItems rules fuel fresh final (input :: tail) (output :: tail)
    | tail {head input output : Tree} {before after : List Tree} :
        stepAtStructural rules fuel fresh head = .noRedex →
        RootLocatedItems rules fuel fresh final (before ++ input :: after)
          (before ++ output :: after) →
        RootLocatedItems rules fuel fresh final (head :: (before ++ input :: after))
          (head :: (before ++ output :: after))
end

/- The location proof also carries an exact one-hole context shared by the
input and output trees. This exposes untouched siblings as the same list
positions for provenance and frontier updates. -/
mutual
  theorem RootLocatedStep.expansionContext
      (located : RootLocatedStep rules fuel fresh final input output) :
      ∃ rootInput rootOutput,
        Nonempty (RootExpansionEvidence rules fuel fresh rootInput rootOutput final) ∧
        ExpansionContext rootInput rootOutput input output := by
    cases located with
    | root evidence => exact ⟨_, _, ⟨evidence⟩, .hole _ _⟩
    | inList children =>
        obtain ⟨rootInput, rootOutput, evidence, listContext⟩ :=
          children.expansionListContext
        exact ⟨rootInput, rootOutput, evidence, .listWrap listContext⟩

  theorem RootLocatedItems.expansionListContext
      (located : RootLocatedItems rules fuel fresh final inputs outputs) :
      ∃ rootInput rootOutput,
        Nonempty (RootExpansionEvidence rules fuel fresh rootInput rootOutput final) ∧
        ExpansionListContext rootInput rootOutput inputs outputs := by
    cases located with
    | head child =>
        obtain ⟨rootInput, rootOutput, evidence, context⟩ :=
          child.expansionContext
        exact ⟨rootInput, rootOutput, evidence, .selected [] _ context⟩
    | @tail head input output before after _ rest =>
        obtain ⟨rootInput, rootOutput, evidence, context⟩ := rest.expansionListContext
        exact ⟨rootInput, rootOutput, evidence, .preserveHead head context⟩
end

mutual
  theorem RootLocatedStep.exists_root
      (located : RootLocatedStep rules fuel fresh final input output) :
      ∃ rootInput rootOutput,
        Nonempty (RootExpansionEvidence rules fuel fresh rootInput rootOutput final) := by
    cases located with
    | root evidence => exact ⟨_, _, ⟨evidence⟩⟩
    | inList children => exact RootLocatedItems.exists_root children

  theorem RootLocatedItems.exists_root
      (located : RootLocatedItems rules fuel fresh final inputs outputs) :
      ∃ rootInput rootOutput,
        Nonempty (RootExpansionEvidence rules fuel fresh rootInput rootOutput final) := by
    cases located with
    | head child => exact RootLocatedStep.exists_root child
    | tail _ rest => exact RootLocatedItems.exists_root rest
end

/- Choose a concrete root certificate from the same location proof. The
   sigma package lets downstream typed edges retain the selected subtree and
   certificate together, instead of supplying an unrelated root expansion. -/
noncomputable def RootLocatedStep.rootPackage
    (located : RootLocatedStep rules fuel fresh final input output) :
    Σ rootInput : Tree, Σ rootOutput : Tree,
      RootExpansionEvidence rules fuel fresh rootInput rootOutput final := by
  let roots := located.exists_root
  let rootInput := Classical.choose roots
  let outputs := Classical.choose_spec roots
  let rootOutput := Classical.choose outputs
  let evidence := Classical.choice (Classical.choose_spec outputs)
  exact ⟨rootInput, rootOutput, evidence⟩

theorem stepAtStructural_progressed_rootLocated
    (rules : List (Nat × Tree)) (input : Tree) (fuel fresh : Nat)
    (output : Tree) (final : Nat)
    (accepted : stepAtStructural rules fuel fresh input = .progressed output final) :
    RootLocatedStep rules fuel fresh final input output := by
  refine Tree.rec
    (motive_1 := fun input => ∀ fuel fresh output final,
      stepAtStructural rules fuel fresh input = .progressed output final →
        RootLocatedStep rules fuel fresh final input output)
    (motive_2 := fun trees => ∀ fuel fresh output final,
      stepItemsStructural rules fuel fresh trees = .progressed output final →
        ∃ outputs, output = .list outputs ∧
          RootLocatedItems rules fuel fresh final trees outputs)
    ?_ ?_ ?_ ?_ input fuel fresh output final accepted
  · intro atom fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.atom atom) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.atom atom) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        exact .root (RootExpansionEvidence.ofProgressed rules fuel fresh
          (.atom atom) output final root')
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex => simp [stepAtStructural, stepAtRootResult, root] at accepted
  · intro items childrenIH fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.list items) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.list items) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        exact .root (RootExpansionEvidence.ofProgressed rules fuel fresh
          (.list items) output final root')
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex =>
        have childrenProgress : stepItemsStructural rules fuel fresh items =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        obtain ⟨outputs, outerOutputShape⟩ := stepItemsStructural_progressed_output_list
          rules fuel fresh items output final childrenProgress
        have childrenProgress' : stepItemsStructural rules fuel fresh items =
            .progressed (.list outputs) final := by
          simpa [outerOutputShape] using childrenProgress
        obtain ⟨childOutputs, childOutputShape, located⟩ :=
          childrenIH fuel fresh (.list outputs) final childrenProgress'
        have childOutputsEq : outputs = childOutputs := by injection childOutputShape
        subst outputs
        rw [outerOutputShape]
        exact .inList located
  · intro fuel fresh output final accepted
    simp [stepItemsStructural] at accepted
  · intro head tail headIH tailIH fuel fresh output final accepted
    cases headStep : stepAtStructural rules fuel fresh head with
    | progressed headOutput middle =>
        cases output with
        | atom atom => simp [stepItemsStructural, headStep] at accepted
        | list outputItems =>
            have headAccepted : StepResult.progressed (.list (headOutput :: tail)) middle =
                StepResult.progressed (.list outputItems) final := by
              simpa [stepItemsStructural, headStep] using accepted
            have childLocated := headIH fuel fresh headOutput middle headStep
            cases headAccepted
            exact ⟨headOutput :: tail, rfl, .head childLocated⟩
    | failed => simp [stepItemsStructural, headStep] at accepted
    | noRedex =>
        cases tailStep : stepItemsStructural rules fuel fresh tail with
        | progressed tailOutput middle =>
            obtain ⟨tailItems, tailOutputShape⟩ := stepItemsStructural_progressed_output_list
              rules fuel fresh tail tailOutput middle tailStep
            have tailStep' : stepItemsStructural rules fuel fresh tail =
                .progressed (.list tailItems) middle := by
              simpa [tailOutputShape] using tailStep
            obtain ⟨items, itemsShape, tailLocated⟩ :=
              tailIH fuel fresh (.list tailItems) middle tailStep'
            have itemsEq : tailItems = items := by injection itemsShape
            subst tailItems
            cases output with
            | atom atom => simp [stepItemsStructural, headStep, tailStep, tailOutputShape] at accepted
            | list outputItems =>
                have tailAccepted : StepResult.progressed (.list (head :: items)) middle =
                    StepResult.progressed (.list outputItems) final := by
                  simpa [stepItemsStructural, headStep, tailStep, tailOutputShape] using accepted
                injection tailAccepted with treesEq countersEq
                have outputItemsEq : head :: items = outputItems := by injection treesEq
                subst outputItems
                subst final
                cases tailLocated with
                | @head childInput childOutput childTail childLocated =>
                    exact ⟨head :: childOutput :: childTail, rfl,
                      .tail (before := []) (after := childTail) headStep
                        (.head childLocated)⟩
                | @tail tailHead childInput childOutput before after tailHeadNoRedex childLocated =>
                    exact ⟨head :: (tailHead :: (before ++ childOutput :: after)), rfl,
                      .tail (before := tailHead :: before) (after := after)
                        headStep (.tail tailHeadNoRedex childLocated)⟩
        | failed => simp [stepItemsStructural, headStep, tailStep] at accepted
        | noRedex => simp [stepItemsStructural, headStep, tailStep] at accepted

theorem CStep.rootLocated
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    RootLocatedStep rules source.fuel source.fresh target.fresh
      source.tree target.tree := by
  cases source with
  | mk sourceFuel sourceFresh sourceTree =>
    cases target with
    | mk targetFuel targetFresh targetTree =>
      rcases edge with ⟨output, final, fuelEq, progressed, targetEq⟩
      simp only [ExpansionState.mk.injEq] at targetEq
      rcases targetEq with ⟨fuelEq', freshEq, treeEq⟩
      subst targetFresh
      subst targetTree
      exact stepAtStructural_progressed_rootLocated rules sourceTree sourceFuel
        sourceFresh output final progressed

theorem CStep.expansionContext
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    ∃ rootInput rootOutput,
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree :=
  (CStep.rootLocated rules edge).expansionContext

/-! A real machine edge carries enough evidence to build its lineage state:
    the structural dispatcher identifies the selected redex and the unchanged
    context, while the successful root certificate identifies the owning rule.
    This canonical transition removes those witnesses from the caller's
    obligations. -/
noncomputable def CStep.withLineage
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target) :
    ExpansionStateWithLineage := by
  let rootInput := Classical.choose (CStep.expansionContext rules step)
  let rootInputSpec := Classical.choose_spec (CStep.expansionContext rules step)
  let rootOutput := Classical.choose rootInputSpec
  let rootOutputSpec := Classical.choose_spec rootInputSpec
  let evidenceNonempty := rootOutputSpec.1
  let context := rootOutputSpec.2
  let evidence := Classical.choice evidenceNonempty
  exact source.afterCStep rules step evidence.origin context
    (AtomLineageMap.ofHeadOrigins rootOutput)
    (AtomLineageMap.ofHeadOrigins_visibleOriginsMatch rootOutput)

theorem CStep.withLineage_execution
    (rules : List (Nat × Tree)) (source : ExpansionStateWithLineage)
    {target : ExpansionState} (step : CStep rules source.execution target) :
    (step.withLineage rules source).execution = target := by
  rfl

theorem CStep.rootCertificate
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    ∃ rootInput rootOutput,
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) :=
  (CStep.rootLocated rules edge).exists_root

/-- Every successful machine step expands an actual selected redex somewhere
    in its input tree.  The selected root certificate exposes the rule match,
    and the termination model classifies that redex as a static call
    candidate.  The candidate is intentionally not yet claimed to be an edge
    from a caller template; that requires call-site provenance. -/
theorem CStep.rootStaticCandidate
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      StaticCall rules [] rootInput candidate := by
  obtain ⟨rootInput, rootOutput, evidenceNonempty⟩ := CStep.rootCertificate rules edge
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨candidate, staticCandidate⟩ := MacroTermination.macroStep_has_static_call
    rules evidence.origin source.fuel source.fresh target.fresh evidence.rule rootInput
    evidence.template rootOutput evidence.holes evidence.member evidence.matched
    evidence.copied
  exact ⟨rootInput, rootOutput, candidate, evidenceNonempty, staticCandidate⟩

/-- Keep the actual structural location together with the root macro match.
    A later provenance argument can now relate the selected call to its parent
    template without losing the unchanged siblings around the selected path. -/
theorem CStep.locatedStaticCandidate
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree ∧
      StaticCall rules [] rootInput candidate := by
  obtain ⟨rootInput, rootOutput, evidenceNonempty, context⟩ :=
    CStep.expansionContext rules edge
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨candidate, staticCandidate⟩ := MacroTermination.macroStep_has_static_call
    rules evidence.origin source.fuel source.fresh target.fresh evidence.rule rootInput
    evidence.template rootOutput evidence.holes evidence.member evidence.matched evidence.copied
  exact ⟨rootInput, rootOutput, candidate, evidenceNonempty, context, staticCandidate⟩

/-- Every actual C step selects a call occurrence that can be recovered from
    a complete path-indexed lineage map of the source tree. The call shape is
    derived from the successful `matchRule` certificate, so this bridge works
    at arbitrary nesting depth and across lambda/let/match/list contexts. -/
theorem CStep.selected_call_lineage_from_map
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target)
    (lineages : CallLineageMap source.tree)
    (covered : CallLineageMap.CoversCalls lineages) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (head : Atom)
      (arguments : List Tree) (path : List Nat)
      (located : TreeAtPath source.tree path (.list (.atom head :: arguments)))
      (lineage : CallLineage),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree ∧
      StaticCall rules [] rootInput candidate ∧
      rootInput = .list (.atom head :: arguments) ∧
      lineage = lineages path head arguments located ∧
      CallLineage.visibleOrigin lineage = callOriginOf head := by
  obtain ⟨rootInput, rootOutput, candidate, evidenceNonempty, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨head, arguments, callShape⟩ := evidence.input_call_shape
  obtain ⟨path, callLocated, lineage, lineageEq, visible⟩ :=
    context.selected_call_lineage covered callShape
  exact ⟨rootInput, rootOutput, candidate, head, arguments, path, callLocated, lineage,
    evidenceNonempty, context, staticCall, callShape, lineageEq, visible⟩

/-- The candidate selected by a real C step occurs in the complete static-call
    frontier of its source state. The extractor fuel is derived from the
    source syntax size, so unrelated deep branches cannot make the frontier
    partial. -/
theorem CStep.selected_candidate_in_source_frontier
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (frontier : List Nat),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree ∧
      StaticCall rules [] rootInput candidate ∧
      calls (2 * treeNodeCount source.tree) rules [] source.tree = some frontier ∧
      candidate ∈ frontier := by
  obtain ⟨rootInput, rootOutput, candidate, evidence, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  have sourceCall : StaticCall rules [] source.tree candidate :=
    context.root_subtree.liftStaticCall staticCall
  let frontier := callsFrontier rules source.tree
  have frontierAccepted :
      calls (2 * treeNodeCount source.tree) rules [] source.tree = some frontier :=
    callsFrontier_spec rules source.tree
  have candidateMember : candidate ∈ frontier :=
    callsFrontier_covers_staticCall rules sourceCall
  exact ⟨rootInput, rootOutput, candidate, frontier, evidence, context,
    staticCall, frontierAccepted, candidateMember⟩

/-- Recover a particular frontier occurrence for the selected C-step call.
    The decomposition retains duplicate candidates, as required when two
    distinct call sites have the same rule index. -/
theorem CStep.selected_candidate_frontier_occurrence
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (frontier before after : List Nat),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree ∧
      StaticCall rules [] rootInput candidate ∧
      calls (2 * treeNodeCount source.tree) rules [] source.tree = some frontier ∧
      frontier = before ++ candidate :: after := by
  obtain ⟨rootInput, rootOutput, candidate, frontier, evidence, context, staticCall,
      frontierAccepted, candidateMember⟩ :=
    step.selected_candidate_in_source_frontier rules
  obtain ⟨before, after, frontierShape⟩ := List.mem_decompose_append candidateMember
  exact ⟨rootInput, rootOutput, candidate, frontier, before, after, evidence,
    context, staticCall, frontierAccepted, frontierShape⟩

/-- Recover the whole candidate block for the exact call occurrence expanded
    by a C step. The block is located in the canonical frontier of the source
    state, and the runtime-selected rule index belongs to it. This retains
    sibling candidates for the same syntax occurrence as one replaceable
    unit in a ranked frontier proof. -/
theorem CStep.selected_candidate_block_frontier_occurrence
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (frontier block before after : List Nat)
      (evidence : Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (staticCall : StaticCall rules [] rootInput candidate),
      callsFrontier rules source.tree = frontier ∧
      frontier = before ++ block ++ after ∧
      MacroTermination.StaticCallCandidateBlock
        (context.root_subtree.liftStaticCall staticCall) block ∧
      candidate ∈ block := by
  obtain ⟨rootInput, rootOutput, candidate, evidence, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  have sourceCall : StaticCall rules [] source.tree candidate :=
    context.root_subtree.liftStaticCall staticCall
  let frontier := callsFrontier rules source.tree
  have frontierAccepted :
      calls (2 * treeNodeCount source.tree) rules [] source.tree = some frontier :=
    callsFrontier_spec rules source.tree
  obtain ⟨block, before, after, blockProof, frontierShape⟩ :=
    sourceCall.candidateBlock_occurs (2 * treeNodeCount source.tree) frontier frontierAccepted
  exact ⟨rootInput, rootOutput, candidate, frontier, block, before, after, evidence,
    context, staticCall, rfl, frontierShape, blockProof,
    MacroTermination.StaticCallCandidateBlock.target_mem blockProof⟩

/-- For every real C step, project the source lineage map through the selected
    execution context and expose a covered lineage map for each argument
    captured by the selected rule. This is the general call-to-hole bridge;
    it does not depend on whether the selected call is at the root or nested
    under list, lambda, let, or match syntax. -/
theorem CStep.selected_hole_argument_lineages
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target)
    (lineages : CallLineageMap source.tree)
    (covered : CallLineageMap.CoversCalls lineages) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (head : Atom)
      (arguments : List Tree) (selectedPath : List Nat)
      (selectedLocated : TreeAtPath source.tree selectedPath
        (.list (.atom head :: arguments))) (selectedLineage : CallLineage)
      (evidence : RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh)
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (staticCall : StaticCall rules [] rootInput candidate)
      (rootPath : List Nat) (rootLocated : TreeAtPath source.tree rootPath rootInput)
      (rootLineages : CallLineageMap rootInput),
      rootInput = .list (.atom head :: arguments) ∧
      selectedLineage = lineages selectedPath head arguments selectedLocated ∧
      CallLineage.visibleOrigin selectedLineage = callOriginOf head ∧
      rootLineages = lineages.subtree rootPath rootLocated ∧
      CallLineageMap.CoversCalls rootLineages ∧
      (∀ (name : String) (argument : Tree), lookup name evidence.holes = some argument →
        ∃ (parameters : List Tree) (argumentHead : Atom)
          (argumentArguments : List Tree) (argumentPath : List Nat)
          (argumentLocated : TreeAtPath rootInput argumentPath
            (.list (.atom argumentHead :: argumentArguments)))
          (index : Nat) (argumentFound : argumentArguments.get? index = some argument)
          (argumentLineages : CallLineageMap argument),
          rootInput = .list (.atom argumentHead :: argumentArguments) ∧
          holeEntries parameters argumentArguments = some evidence.holes ∧
          argumentLineages = CallLineageMap.callArgument argumentHead argumentArguments
            (rootLineages.subtree argumentPath argumentLocated) index argument argumentFound ∧
          CallLineageMap.CoversCalls argumentLineages) := by
  obtain ⟨rootInput, rootOutput, candidate, head, arguments, selectedPath, selectedLocated,
      selectedLineage, evidenceNonempty, context, staticCall, callShape, lineageEq,
      visible⟩ := step.selected_call_lineage_from_map rules lineages covered
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨rootPath, rootLocated, rootLineages, rootLineagesEq, rootCovered⟩ :=
    context.root_call_argument_lineages covered
  refine ⟨rootInput, rootOutput, candidate, head, arguments, selectedPath, selectedLocated,
    selectedLineage, evidence, context, staticCall, rootPath, rootLocated, rootLineages,
    callShape, lineageEq, visible, rootLineagesEq, rootCovered, ?_⟩
  intro name argument found
  obtain ⟨parameters, argumentHead, argumentArguments, argumentPath, argumentLocated,
      index, argumentFound, argumentLineages, inputShape, holesMatched, argumentMapEq,
      argumentCovered⟩ :=
    evidence.hole_argument_lineages rootLineages rootCovered name argument found
  exact ⟨parameters, argumentHead, argumentArguments, argumentPath, argumentLocated,
    index, argumentFound, argumentLineages, inputShape, holesMatched, argumentMapEq,
    argumentCovered⟩

/-- If the current source tree is exactly the output of a certified macro
    copy, then every call selected by the next C step retains that copy's rule
    as its immediate parent. The result is independent of call nesting depth
    and of whether the head atom itself was supplied through a hole. -/
theorem CStep.selected_call_parent_of_root_copy
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target)
    {fuel fresh final : Nat} {input output : Tree}
    (parent : RootExpansionEvidence rules fuel fresh input output final)
    (sourceTree : source.tree = output)
    (lineages : CallLineageMap source.tree)
    (lineagesFromParent : ∀ (path : List Nat) (head : Atom) (arguments : List Tree)
      (located : TreeAtPath source.tree path (.list (.atom head :: arguments))),
      lineages path head arguments located =
        parent.outputLineages path head arguments (by simpa [sourceTree] using located)) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (head : Atom)
      (arguments : List Tree) (path : List Nat)
      (located : TreeAtPath source.tree path (.list (.atom head :: arguments)))
      (lineage : CallLineage),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree ∧
      StaticCall rules [] rootInput candidate ∧
      rootInput = .list (.atom head :: arguments) ∧
      lineage = lineages path head arguments located ∧
      lineage.immediateOwner = some parent.origin := by
  have lineagesCoverCalls : CallLineageMap.CoversCalls lineages := by
    intro path head arguments located
    rw [lineagesFromParent path head arguments located]
    exact parent.outputLineages_coverCalls path head arguments
      (by simpa [sourceTree] using located)
  obtain ⟨rootInput, rootOutput, candidate, head, arguments, path, located, lineage,
      evidence, context, staticCall, callShape, lineageEq, _visible⟩ :=
    step.selected_call_lineage_from_map rules lineages lineagesCoverCalls
  have ownerEq : lineage.immediateOwner = some parent.origin := by
    rw [lineageEq, lineagesFromParent path head arguments located]
    simp [RootExpansionEvidence.outputLineages, CallLineageMap.expandedBy,
      CallLineageMap.expandedByMap, CallLineage.immediateOwner]
  exact ⟨rootInput, rootOutput, candidate, head, arguments, path, located, lineage,
    evidence, context, staticCall, callShape, lineageEq, ownerEq⟩

/-- Specialize `selected_call_parent_of_root_copy` to the actual output map
    produced by the previous certified expansion. Thus every call selected in
    the next step inherits the immediately preceding rule without an
    externally supplied lineage-map invariant. -/
theorem CStep.selected_call_parent_of_root_copy_output_map
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target)
    {fuel fresh final : Nat} {input output : Tree}
    (parent : RootExpansionEvidence rules fuel fresh input output final)
    (sourceTree : source.tree = output) :
    ∃ (rootInput rootOutput : Tree) (candidate : Nat) (head : Atom)
      (arguments : List Tree) (path : List Nat)
      (located : TreeAtPath source.tree path (.list (.atom head :: arguments)))
      (lineage : CallLineage),
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) ∧
      ExpansionContext rootInput rootOutput source.tree target.tree ∧
      StaticCall rules [] rootInput candidate ∧
      rootInput = .list (.atom head :: arguments) ∧
      lineage = parent.outputLineages path head arguments
        (by simpa [sourceTree] using located) ∧
      lineage.immediateOwner = some parent.origin := by
  let lineages : CallLineageMap source.tree := fun path head arguments located =>
    parent.outputLineages path head arguments (by simpa [sourceTree] using located)
  have lineagesFromParent : ∀ (path : List Nat) (head : Atom) (arguments : List Tree)
      (located : TreeAtPath source.tree path (.list (.atom head :: arguments))),
      lineages path head arguments located =
        parent.outputLineages path head arguments (by simpa [sourceTree] using located) := by
    intro path head arguments located
    rfl
  obtain ⟨rootInput, rootOutput, candidate, head, arguments, path, located, lineage,
      _evidence, context, staticCall, callShape, lineageEq, ownerEq⟩ :=
    step.selected_call_parent_of_root_copy rules parent sourceTree lineages lineagesFromParent
  exact ⟨rootInput, rootOutput, candidate, head, arguments, path, located, lineage,
    _evidence, context, staticCall, callShape, lineageEq, ownerEq⟩

/-- If a machine step selects a redex inside the parsed template of a parent
    rule, its actual candidate index is present in that parent's checked
    `graphRows` block. The remaining general bridge is to establish the
    template correspondence from preserved call provenance. -/
theorem CStep.staticCandidate_graphRows_edge_of_template
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target)
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (edges : List Edge)
    (dependencies : List Nat)
    (sourceIsTemplate : source.tree = template)
    (parsed : parameters rule = some (holes, template))
    (callsChecked : calls (source.fuel + 1) rules holes template = some dependencies)
    (graphAccepted : graphRows (source.fuel + 1) rules index
      ((owner, rule) :: tail) = some edges) :
    ∃ candidate, (candidate, index) ∈ edges := by
  obtain ⟨rootInput, _, candidate, _, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules edge
  have rootSubtree : TreeSubtree rootInput source.tree := context.root_subtree
  rw [sourceIsTemplate] at rootSubtree
  have compatibleCall : StaticCall rules holes rootInput candidate :=
    staticCall.weaken_from_empty_holes holes
  have templateCall : StaticCall rules holes template candidate :=
    rootSubtree.liftStaticCall compatibleCall
  exact ⟨candidate, staticCall_template_graphRows_edge (source.fuel + 1) rules index
    owner rule tail holes template candidate edges templateCall parsed callsChecked graphAccepted⟩

/-- The same CStep-to-graph bridge works when the whole machine state is
    nested under a larger parent template. The selected redex is first lifted
    through the execution context, then through the enclosing template path. -/
theorem CStep.staticCandidate_rank_edge_of_enclosing_template
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target)
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (edges : List Edge)
    (dependencies ranks : List Nat)
    (sourceTemplate : TreeSubtree source.tree template)
    (parsed : parameters rule = some (holes, template))
    (callsChecked : calls (source.fuel + 1) rules holes template = some dependencies)
    (graphAccepted : graphRows (source.fuel + 1) rules index
      ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧ rank ranks candidate < rank ranks index := by
  obtain ⟨rootInput, _, candidate, _, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules edge
  have rootSubtree : TreeSubtree rootInput source.tree := context.root_subtree
  have withinTemplate : TreeSubtree rootInput template := rootSubtree.trans sourceTemplate
  have compatibleCall : StaticCall rules holes rootInput candidate :=
    staticCall.weaken_from_empty_holes holes
  have templateCall : StaticCall rules holes template candidate :=
    withinTemplate.liftStaticCall compatibleCall
  have graphEdge := staticCall_template_graphRows_edge (source.fuel + 1) rules index
    owner rule tail holes template candidate edges templateCall parsed callsChecked graphAccepted
  exact ⟨candidate, graphEdge, checkRanks_decreases ranksAccepted graphEdge⟩

/-- Combine occurrence-level lineage recovery with the checked static graph
    edge for an arbitrary C step nested anywhere in a parent template. The
    exact path and call shape are retained, so equal calls in duplicated
    siblings are not conflated. The caller supplies only the checked parent
    template context and a lineage map covering the source tree. -/
theorem CStep.selected_call_lineage_rank_edge_of_enclosing_template
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (step : CStep rules source target)
    (lineages : CallLineageMap source.tree)
    (lineagesCoverCalls : CallLineageMap.CoversCalls lineages)
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (edges : List Edge)
    (dependencies ranks : List Nat)
    (sourceTemplate : TreeSubtree source.tree template)
    (parsed : parameters rule = some (holes, template))
    (callsChecked : calls (source.fuel + 1) rules holes template = some dependencies)
    (graphAccepted : graphRows (source.fuel + 1) rules index
      ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ (candidate : Nat) (head : Atom) (arguments : List Tree) (path : List Nat)
      (located : TreeAtPath source.tree path (.list (.atom head :: arguments)))
      (lineage : CallLineage),
      lineage = lineages path head arguments located ∧
      CallLineage.visibleOrigin lineage = callOriginOf head ∧
      (candidate, index) ∈ edges ∧ rank ranks candidate < rank ranks index := by
  obtain ⟨rootInput, _rootOutput, candidate, head, arguments, path, located, lineage,
      _evidence, context, staticCall, callShape, lineageEq, visible⟩ :=
    step.selected_call_lineage_from_map rules lineages lineagesCoverCalls
  have withinTemplate : TreeSubtree rootInput template :=
    context.root_subtree.trans sourceTemplate
  have compatibleCall : StaticCall rules holes rootInput candidate :=
    staticCall.weaken_from_empty_holes holes
  have templateCall : StaticCall rules holes template candidate :=
    withinTemplate.liftStaticCall compatibleCall
  have graphEdge := staticCall_template_graphRows_edge (source.fuel + 1) rules index
    owner rule tail holes template candidate edges templateCall parsed callsChecked graphAccepted
  exact ⟨candidate, head, arguments, path, located, lineage, lineageEq, visible,
    graphEdge, checkRanks_decreases ranksAccepted graphEdge⟩

/-- If a successful C step selects a call copied from a hole in an earlier
    rule's template, recover that hole occurrence and attach the current step
    to the earlier rule's checked graph edge and rank decrease. -/
theorem CStep.inherited_hole_list_graph_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index owner copyOrigin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (template : Tree) (sourceItems copiedItems : List Tree)
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (copies : AtomListCopies copyOrigin holes renames sourceItems copiedItems)
    (sourceTemplate : TreeSubtree (.list sourceItems) template)
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true)
    (selectedRootsInCopy : ∀ rootInput rootOutput candidate,
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh rootInput rootOutput
        target.fresh) →
      ExpansionContext rootInput rootOutput source.tree target.tree →
      StaticCall rules [] rootInput candidate → rootInput ∈ copiedItems) :
    ∃ holeHead argument, .atom holeHead ∈ sourceItems ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      ∃ child, (child, index) ∈ edges ∧ rank ranks child < rank ranks index := by
  obtain ⟨rootInput, rootOutput, candidate, evidence, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  have rootMember := selectedRootsInCopy rootInput rootOutput candidate evidence context staticCall
  have copiedCall : HasStaticCall rules [] copiedItems candidate :=
    ⟨rootInput, rootMember, staticCall⟩
  obtain ⟨holeHead, argument, sourceMember, renameMiss, holeHit, edge, rankDecrease⟩ :=
    copies.inherited_call_graph_edge copiedCall sourceTemplate parsed dependencyCheck
      graphAccepted ranksAccepted
  exact ⟨holeHead, argument, sourceMember, renameMiss, holeHit,
    candidate, edge, rankDecrease⟩

/-- The common nested-redex case needs no caller-supplied selected-root
    membership proof: `ExpansionContext` locates the redex under the copied
    list, and its static call lifts to the containing copied list element. -/
theorem CStep.nested_inherited_hole_list_graph_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index owner copyOrigin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (template : Tree) (sourceItems copiedItems : List Tree)
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (copies : AtomListCopies copyOrigin holes renames sourceItems copiedItems)
    (sourceTree : source.tree = .list copiedItems)
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (sourceTemplate : TreeSubtree (.list sourceItems) template)
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true)
    (rootInput rootOutput : Tree) (candidate : Nat)
    (evidence : Nonempty (RootExpansionEvidence rules source.fuel source.fresh
      rootInput rootOutput target.fresh))
    (context : ExpansionContext rootInput rootOutput source.tree target.tree)
    (staticCall : StaticCall rules [] rootInput candidate)
    (selectedIsNested : rootInput ≠ .list copiedItems) :
    ∃ holeHead argument child, .atom holeHead ∈ sourceItems ∧
      lookup holeHead.name renames = none ∧ lookup holeHead.name holes = some argument ∧
      (child, index) ∈ edges ∧ rank ranks child < rank ranks index := by
  have proper : rootInput ≠ .list copiedItems := selectedIsNested
  obtain ⟨path, located⟩ := context.root_path
  have locatedInCopy : TreeAtPath (.list copiedItems) path rootInput := by
    simpa [sourceTree] using located
  have pathNonempty : path ≠ [] := by
    intro pathEq
    subst path
    cases locatedInCopy with
    | root _ => exact proper rfl
  cases path with
  | nil => exact False.elim (pathNonempty rfl)
  | cons first rest =>
      obtain ⟨holeHead, argument, sourceAt, renameMiss, holeHit, callInArgument⟩ :=
        copies.inherited_static_call_at_nonempty_path first rest rootInput candidate
          locatedInCopy staticCall
      have argumentCall : StaticCall rules [] argument candidate :=
        callInArgument.liftStaticCall staticCall
      have holeKey : holeHead.name ∈ holes.map Prod.fst :=
        lookup_some_implies_mem_keys holeHead.name holes argument holeHit
      have sourceMember : .atom holeHead ∈ sourceItems := mem_of_get?_tree sourceAt
      have holeSite : TreeSubtree (.atom holeHead) template :=
        (TreeSubtree.child (TreeSubtree.refl (.atom holeHead))
          (.listMember (.atom holeHead) sourceItems sourceMember)).trans sourceTemplate
      obtain ⟨graphEdge, rankDecrease⟩ :=
        hole_argument_template_call_rank_decreases graphFuel rules index owner rule template
          argument tail (holes.map Prod.fst) holeHead candidate edges ranks dependencies parsed
          dependencyCheck graphAccepted ranksAccepted holeKey holeSite argumentCall
      exact ⟨holeHead, argument, candidate, sourceMember, renameMiss, holeHit,
        graphEdge, rankDecrease⟩

/-- The same nested-hole edge proof also transports the source occurrence's
    lineage and records the exact destination path. A caller can therefore
    update a path-indexed lineage map for one selected hole copy, including
    each of several duplicated uses independently. -/
theorem CStep.nested_inherited_hole_list_lineage_graph_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index owner copyOrigin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (template : Tree)
    (sourceItems copiedItems : List Tree)
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (copies : AtomListCopies copyOrigin holes renames sourceItems copiedItems)
    (sourceTree : source.tree = .list copiedItems)
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (sourceTemplate : TreeSubtree (.list sourceItems) template)
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true)
    (lineages : CallLineageMap source.tree)
    (lineagesCoverCalls : CallLineageMap.CoversCalls lineages)
    (selectedIsNested : ∀ rootInput rootOutput candidate,
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh
        rootInput rootOutput target.fresh) →
      ExpansionContext rootInput rootOutput source.tree target.tree →
      StaticCall rules [] rootInput candidate →
      rootInput ≠ .list copiedItems) :
    ∃ rootInput sourceLineage holeHead holeArgument child copyIndex rest head arguments lineage,
      sourceItems.get? copyIndex = some (.atom holeHead) ∧
      .atom holeHead ∈ sourceItems ∧
      lookup holeHead.name renames = none ∧
      lookup holeHead.name holes = some holeArgument ∧
      TreeAtPath (.list copiedItems) (copyIndex :: rest) rootInput ∧
      TreeAtPath holeArgument rest rootInput ∧
      rootInput = .list (.atom head :: arguments) ∧
      lineage = CallLineage.throughHole copyOrigin sourceLineage ∧
      CallLineage.visibleOrigin lineage = callOriginOf head ∧
      (child, index) ∈ edges ∧ rank ranks child < rank ranks index := by
  obtain ⟨rootInput, rootOutput, candidate, evidence, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  have proper := selectedIsNested rootInput rootOutput candidate evidence context staticCall
  let selectedLineage : ∃ (head : Atom) (arguments : List Tree) (lineage : CallLineage),
      rootInput = .list (.atom head :: arguments) ∧
      lineage.visibleOrigin = callOriginOf head := by
    let rootEvidence := Classical.choice evidence
    obtain ⟨head, arguments, callShape⟩ := rootEvidence.input_call_shape
    obtain ⟨_lineagePath, _lineageLocated, lineage, _lineageEq, visible⟩ :=
      context.selected_call_lineage lineagesCoverCalls callShape
    exact ⟨head, arguments, lineage, callShape, visible⟩
  obtain ⟨head, arguments, sourceLineage, callShape, sourceVisible⟩ := selectedLineage
  obtain ⟨path, located⟩ := context.root_path
  have locatedInCopy : TreeAtPath (.list copiedItems) path rootInput := by
    simpa [sourceTree] using located
  have pathNonempty : path ≠ [] := by
    intro pathEq
    subst path
    cases locatedInCopy with
    | root _ => exact proper rfl
  cases path with
  | nil => exact False.elim (pathNonempty rfl)
  | cons first rest =>
      have destinationLocated : TreeAtPath (.list copiedItems) (first :: rest) rootInput :=
        locatedInCopy
      obtain ⟨holeHead, holeArgument, sourceAt, renameMiss, holeHit, argumentPath,
          lineage, lineageEq, visible⟩ :=
        copies.inherited_call_lineage_at_nonempty_path first rest rootInput candidate
          destinationLocated staticCall head arguments callShape sourceLineage sourceVisible
      have holeKey : holeHead.name ∈ holes.map Prod.fst :=
        lookup_some_implies_mem_keys holeHead.name holes holeArgument holeHit
      have holeCall : StaticCall rules (holes.map Prod.fst) (.atom holeHead) candidate :=
        .substitutedExpression holeKey staticCall.target_mem_targetsOfAnyArity
      have sourceMember : .atom holeHead ∈ sourceItems := mem_of_get?_tree sourceAt
      have sourceItemsCall : StaticCall rules (holes.map Prod.fst)
          (.list sourceItems) candidate := .nested sourceMember holeCall
      have templateCall : StaticCall rules (holes.map Prod.fst) template candidate :=
        sourceTemplate.liftStaticCall sourceItemsCall
      have graphEdge := staticCall_template_graphRows_edge graphFuel rules index owner rule tail
        (holes.map Prod.fst) template candidate edges templateCall parsed dependencyCheck
        graphAccepted
      exact ⟨rootInput, sourceLineage, holeHead, holeArgument, candidate, first, rest,
        head, arguments, lineage,
        sourceAt, sourceMember, renameMiss, holeHit, destinationLocated, argumentPath,
        callShape,
        lineageEq, visible, graphEdge, checkRanks_decreases ranksAccepted graphEdge⟩

/-- When the selected redex is the whole atom-list produced by a parent's
    hole substitution, recover its static call at the source template list.
    This complements `nested_inherited_hole_list_graph_edge`: it handles the
    root call, including a head supplied by a hole, and yields the checked
    parent edge and strict rank decrease. Renamed identifiers are excluded
    from macro signatures by the freshness side condition. -/
theorem CStep.root_inherited_hole_list_graph_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index owner copyOrigin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (template : Tree)
    (sourceItems copiedItems : List Tree)
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (copies : AtomListCopies copyOrigin holes renames sourceItems copiedItems)
    (sourceTemplate : TreeSubtree (.list sourceItems) template)
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [])
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true)
    (selectedIsCopiedRoot : ∀ rootInput rootOutput candidate,
      Nonempty (RootExpansionEvidence rules source.fuel source.fresh rootInput rootOutput
        target.fresh) →
      ExpansionContext rootInput rootOutput source.tree target.tree →
      StaticCall rules [] rootInput candidate → rootInput = .list copiedItems) :
    ∃ child, (child, index) ∈ edges ∧ rank ranks child < rank ranks index := by
  obtain ⟨rootInput, rootOutput, candidate, evidence, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  have rootEq := selectedIsCopiedRoot rootInput rootOutput candidate evidence context staticCall
  have copiedRootCall : StaticCall rules [] (.list copiedItems) candidate := by
    simpa [rootEq] using staticCall
  have templateCall : StaticCall rules (holes.map Prod.fst) (.list sourceItems) candidate :=
    copies.root_static_call_in_template noRenamedCandidates copiedRootCall
  have edge := staticCall_template_graphRows_edge graphFuel rules index owner rule tail
    (holes.map Prod.fst) template candidate edges
    (sourceTemplate.liftStaticCall templateCall) parsed dependencyCheck graphAccepted
  exact ⟨candidate, edge, checkRanks_decreases ranksAccepted edge⟩

/-- Cover an arbitrary selected call inside a copied argument list without
    asking the caller to classify it as the list root or a nested redex. A
    root redex is traced through the copied head; a proper subtree redex is
    traced through the corresponding hole occurrence. Both yield a checked
    graph edge and rank decrease for the actual selected candidate. -/
theorem CStep.copied_hole_list_graph_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index owner copyOrigin : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : Holes) (renames : Renames) (template : Tree)
    (sourceItems copiedItems : List Tree)
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (copies : AtomListCopies copyOrigin holes renames sourceItems copiedItems)
    (sourceTree : source.tree = .list copiedItems)
    (sourceTemplate : TreeSubtree (.list sourceItems) template)
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [])
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ child, (child, index) ∈ edges ∧ rank ranks child < rank ranks index := by
  obtain ⟨rootInput, rootOutput, candidate, evidence, context, staticCall⟩ :=
    CStep.locatedStaticCandidate rules step
  by_cases rootEq : rootInput = .list copiedItems
  · have copiedRootCall : StaticCall rules [] (.list copiedItems) candidate := by
      simpa [rootEq] using staticCall
    have templateCall : StaticCall rules (holes.map Prod.fst) (.list sourceItems) candidate :=
      copies.root_static_call_in_template noRenamedCandidates copiedRootCall
    have edge := staticCall_template_graphRows_edge graphFuel rules index owner rule tail
      (holes.map Prod.fst) template candidate edges
      (sourceTemplate.liftStaticCall templateCall) parsed dependencyCheck graphAccepted
    exact ⟨candidate, edge, checkRanks_decreases ranksAccepted edge⟩
  · obtain ⟨_, _, child, _, _, _, edge, rankDecrease⟩ :=
      CStep.nested_inherited_hole_list_graph_edge graphFuel rules step index owner
      copyOrigin rule tail holes renames template sourceItems copiedItems dependencies edges
      ranks copies sourceTree parsed sourceTemplate dependencyCheck graphAccepted ranksAccepted
      rootInput rootOutput candidate evidence context staticCall rootEq
    exact ⟨child, edge, rankDecrease⟩

/-- Rank bridge for an actual child step whose entire source tree is the output
    of a flat atom-list parent template. The previous root copy certificate
    supplies `AtomListCopies`; the current C step is then classified by the
    existing root-or-nested hole-call theorem, yielding a checked graph edge. -/
theorem CStep.atomTrees_parent_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index : Nat) (tail : List (Nat × Tree))
    (parent : RootExpansionEvidence rules (source.fuel + 1) parentFresh parentInput
      source.tree source.fresh)
    (atoms : List Atom) (copiedItems : List Tree)
    (sourceShape : source.tree = .list copiedItems)
    (templateShape : parent.template = .list (atomTrees atoms))
    (headSafe : atomTreesHeadNotMatch atoms)
    (rootBranchDisabled : atomTreesRootMacroBranchDisabled (macroNames rules)
      parent.holes atoms)
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule = some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst) parent.template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ child, (child, index) ∈ edges ∧ rank ranks child < rank ranks index := by
  have copyProvenance := parent.atomTrees_copy_provenance rules atoms copiedItems
    templateShape sourceShape headSafe rootBranchDisabled
  have sourceTemplate : TreeSubtree (.list (atomTrees atoms)) parent.template := by
    rw [templateShape]
    exact .refl _
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name ([] : Renames) = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    simp [lookup] at found
  exact step.copied_hole_list_graph_edge graphFuel rules index parent.origin parent.origin
    parent.rule tail parent.holes [] parent.template (atomTrees atoms) copiedItems dependencies
    edges ranks copyProvenance sourceShape sourceTemplate noRenamedCandidates parsed
    dependencyCheck graphAccepted ranksAccepted

/-- Origin validity is preserved by a real machine step once its selected copy
    result is known valid. The context induction proves that all untouched
    ancestors and siblings retain their previous provenance. -/
theorem CStep.origins_valid
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target)
    (sourceValid : TreeOriginsValid rules source.tree)
    (selectedCopyValid : ∀ rootInput rootOutput,
      RootExpansionEvidence rules source.fuel source.fresh rootInput rootOutput target.fresh →
        TreeOriginsValid rules rootOutput) :
    TreeOriginsValid rules target.tree := by
  obtain ⟨rootInput, rootOutput, evidenceNonempty, context⟩ :=
    CStep.expansionContext rules edge
  exact context.origins_valid sourceValid
    (selectedCopyValid rootInput rootOutput (Classical.choice evidenceNonempty))

theorem stepAtStructural_progressed_expands
    (rules : List (Nat × Tree)) (input : Tree) (fuel fresh : Nat)
    (output : Tree) (final : Nat)
    (accepted : stepAtStructural rules fuel fresh input = .progressed output final) :
    Expands rules input output := by
  refine Tree.rec
    (motive_1 := fun input => ∀ fuel fresh output final,
      stepAtStructural rules fuel fresh input = .progressed output final →
        Expands rules input output)
    (motive_2 := fun trees => ∀ fuel fresh output final,
      stepItemsStructural rules fuel fresh trees = .progressed output final →
        Expands rules (.list trees) output)
    ?_ ?_ ?_ ?_ input fuel fresh output final accepted
  · intro atom fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.atom atom) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.atom atom) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        obtain ⟨origin, rule, holes, template, member, matched, copied⟩ :=
          tryRoot_progressed_decomposition rules fuel fresh (.atom atom) output final root'
        exact .macroStep origin fuel fresh final rule (.atom atom) template output holes
          member matched copied
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex => simp [stepAtStructural, stepAtRootResult, root] at accepted
  · intro items childrenIH fuel fresh output final accepted
    cases root : tryRoot rules fuel fresh (.list items) with
    | progressed rootOutput rootFinal =>
        have root' : tryRoot rules fuel fresh (.list items) =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        obtain ⟨origin, rule, holes, template, member, matched, copied⟩ :=
          tryRoot_progressed_decomposition rules fuel fresh (.list items)
            output final root'
        exact .macroStep origin fuel fresh final rule (.list items) template output holes
          member matched copied
    | failed => simp [stepAtStructural, stepAtRootResult, root] at accepted
    | noRedex =>
        have childrenProgress : stepItemsStructural rules fuel fresh items =
            .progressed output final := by
          simpa [stepAtStructural, stepAtRootResult, root] using accepted
        exact childrenIH fuel fresh output final childrenProgress
  · intro fuel fresh output final accepted
    simp [stepItemsStructural] at accepted
  · intro head tail headIH tailIH fuel fresh output final accepted
    cases headStep : stepAtStructural rules fuel fresh head with
    | progressed headOutput middle =>
        cases output with
        | atom atom => simp [stepItemsStructural, headStep] at accepted
        | list items =>
            have headAccepted : StepResult.progressed (.list (headOutput :: tail)) middle =
                StepResult.progressed (.list items) final := by
              simpa [stepItemsStructural, headStep] using accepted
            have headExpands := headIH fuel fresh headOutput middle headStep
            cases headAccepted
            exact .cons headExpands (.refl (.list tail))
    | failed => simp [stepItemsStructural, headStep] at accepted
    | noRedex =>
        cases tailStep : stepItemsStructural rules fuel fresh tail with
        | progressed tailOutput middle =>
            obtain ⟨items, tailOutputEq⟩ :=
              stepItemsStructural_progressed_output_list rules fuel fresh tail
                tailOutput middle tailStep
            subst tailOutput
            cases output with
            | atom atom => simp [stepItemsStructural, headStep, tailStep] at accepted
            | list outItems =>
                have tailAccepted : StepResult.progressed (.list (head :: items)) middle =
                    StepResult.progressed (.list outItems) final := by
                  simpa [stepItemsStructural, headStep, tailStep] using accepted
                have tailExpands := tailIH fuel fresh (.list items) middle tailStep
                cases tailAccepted
                exact .cons (.refl head) tailExpands
        | failed => simp [stepItemsStructural, headStep, tailStep] at accepted
        | noRedex => simp [stepItemsStructural, headStep, tailStep] at accepted

theorem cStep_expands
    (rules : List (Nat × Tree)) {source target : ExpansionState}
    (edge : CStep rules source target) :
    Expands rules source.tree target.tree := by
  cases target with
  | mk targetFuel targetFresh targetTree =>
      rcases edge with ⟨output, final, _fuelEq, progressed, targetEq⟩
      simp only [ExpansionState.mk.injEq] at targetEq
      rcases targetEq with ⟨_fuelEq, freshEq, treeEq⟩
      subst targetTree
      subst targetFresh
      exact stepAtStructural_progressed_expands rules source.tree source.fuel source.fresh
        output final progressed

theorem run_completed_expands
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (final : Nat),
      run rules fuel fresh input = .completed output final →
        Expands rules input output := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output final accepted
      cases redex : hasRedex rules input with
      | false =>
          have resultEq : (input, fresh) = (output, final) := by
            simpa [run, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact .refl input
      | true => simp [run, redex] at accepted
  | succ fuel ih =>
      intro fresh input output final accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .completed output final := by
            simpa [run, step] using accepted
          exact .trans
            (stepAtStructural_progressed_expands rules input (fuel + 1) fresh
              middle next step)
            (ih next middle output final rest)
      | failed => simp [run, step] at accepted
      | noRedex =>
          have resultEq : (input, fresh) = (output, final) := by
            simpa [run, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact .refl input

partial def normalize : Tree → Tree
  | .atom a => .atom { a with origin := none, token := 0 }
  | .list items => .list (items.map normalize)

def completedTree : RunResult → Option Tree
  | .completed tree _ => some (normalize tree)
  | .fuelExhausted _ _ => none
  | .failed _ _ => none

def status : RunResult → String
  | .completed _ _ => "completed"
  | .fuelExhausted _ _ => "fuel-exhausted"
  | .failed _ _ => "failed"

/- A metadata-free, deterministic serialization used by the external C bridge.
   It intentionally serializes only syntax names and list shape. -/
partial def syntaxKey : Tree → String
  | .atom a => "A" ++ a.name ++ ";"
  | .list items => "L" ++ items.foldl (fun acc item => acc ++ syntaxKey item) "" ++ "E"

def resultKey : RunResult → String
  | .completed tree _ => "completed|" ++ syntaxKey (normalize tree)
  | .fuelExhausted _ _ => "fuel-exhausted"
  | .failed _ _ => "failed"

inductive RankStatus where
  | proven
  | unproved
  deriving DecidableEq, Repr

def rankStatus (edges : List Edge) (ranks : List Nat) : RankStatus :=
  if checkRanks edges ranks then .proven else .unproved

def rankStatusName : RankStatus → String
  | .proven => "proven"
  | .unproved => "unproved"

/-! A graph rank alone decreases along a single call chain, but finite
siblings require a frontier measure.  Each rule receives weight one plus the
weights of every statically possible child occurrence, counting duplicates. -/
def staticChildren (edges : List Edge) (parent : Nat) : List Nat :=
  (edges.filter fun edge => decide (edge.2 = parent)).map Prod.fst

private theorem option_bind_some_local {α β : Type} {source : Option α}
    {f : α → Option β} {result : β} (accepted : source.bind f = some result) :
    ∃ value, source = some value ∧ f value = some result := by
  cases source with
  | none => simp at accepted
  | some value => exact ⟨value, rfl, accepted⟩

/-- Split a checked graph run at an arbitrary row boundary. This retains the
    concrete prefix offset, so later arguments can refer to the exact row
    selected by a membership witness even when rule entries repeat. -/
theorem graphRows_append_parts (fuel : Nat) (rules : List (Nat × Tree)) :
    ∀ (index : Nat) (beforeRows suffix : List (Nat × Tree)) (edges : List Edge),
      graphRows fuel rules index (beforeRows ++ suffix) = some edges →
      ∃ prefixEdges suffixEdges,
        graphRows fuel rules index beforeRows = some prefixEdges ∧
        graphRows fuel rules (index + beforeRows.length) suffix = some suffixEdges ∧
        edges = prefixEdges ++ suffixEdges := by
  intro index beforeRows suffix edges accepted
  induction beforeRows generalizing index suffix edges with
  | nil =>
      change graphRows fuel rules index suffix = some edges at accepted
      exact ⟨[], edges, by simp [graphRows], by simpa using accepted, by simp⟩
  | cons entry tail ih =>
      rcases entry with ⟨owner, rule⟩
      simp only [List.cons_append, graphRows, bind, Option.bind] at accepted
      obtain ⟨parsed, parsedAccepted, restAccepted⟩ := option_bind_some_local accepted
      rcases parsed with ⟨holes, template⟩
      have parsedRule : parameters rule = some (holes, template) := parsedAccepted
      obtain ⟨dependencies, dependencyAccepted, rowsAccepted⟩ :=
        option_bind_some_local restAccepted
      obtain ⟨remaining, remainingAccepted, edgeShapeRaw⟩ :=
        option_bind_some_local rowsAccepted
      obtain ⟨tailEdges, suffixEdges, tailAccepted, suffixAccepted, remainingEq⟩ :=
        ih (index + 1) suffix remaining remainingAccepted
      let rowEdges := dependencies.map (fun child => (child, index)) ++
        (rootLiteralAtomTargets rules holes template).map (fun child => (child, index))
      have fullEdgeShape : rowEdges ++ remaining = edges := by
        simpa [rowEdges, List.append_assoc] using edgeShapeRaw
      have prefixAccepted : graphRows fuel rules index
          ((owner, rule) :: tail) = some (rowEdges ++ tailEdges) := by
        simp [graphRows, parsedRule, dependencyAccepted, tailAccepted, rowEdges,
          List.append_assoc]
      refine ⟨rowEdges ++ tailEdges, suffixEdges, prefixAccepted, ?_, ?_⟩
      · have offsetEq : index + 1 + tail.length =
            index + ((owner, rule) :: tail).length := by simp <;> omega
        rw [← offsetEq]
        exact suffixAccepted
      · rw [remainingEq] at fullEdgeShape
        calc
          edges = rowEdges ++ (tailEdges ++ suffixEdges) := fullEdgeShape.symm
          _ = (rowEdges ++ tailEdges) ++ suffixEdges :=
            (List.append_assoc rowEdges tailEdges suffixEdges).symm

/-- A successful graph extraction has successfully parsed the parameters of
    every row it traversed. -/
theorem graphRows_rows_parameters (fuel : Nat) (rules : List (Nat × Tree)) :
    ∀ (index : Nat) (rows : List (Nat × Tree)) (edges : List Edge),
      graphRows fuel rules index rows = some edges →
      ∀ owner rule, (owner, rule) ∈ rows →
        ∃ holes template, parameters rule = some (holes, template) := by
  intro index rows
  induction rows generalizing index with
  | nil =>
      intro edges accepted owner rule member
      simp at member
  | cons row tail ih =>
      rcases row with ⟨rowOwner, rowRule⟩
      intro edges accepted owner rule member
      simp only [graphRows, bind, Option.bind] at accepted
      obtain ⟨parsed, parsedAccepted, restAccepted⟩ :=
        option_bind_some_local accepted
      rcases parsed with ⟨holes, template⟩
      obtain ⟨dependencies, dependencyAccepted, restAccepted⟩ :=
        option_bind_some_local restAccepted
      obtain ⟨remaining, remainingAccepted, _edgesShape⟩ :=
        option_bind_some_local restAccepted
      simp only [List.mem_cons] at member
      rcases member with same | inTail
      · cases same
        exact ⟨holes, template, parsedAccepted⟩
      · exact ih (index + 1) remaining remainingAccepted owner rule inTail

private def parsedParameterName : Tree → Option String
  | .atom atom => some atom.name
  | _ => none

private theorem holeEntries_some_of_parsed_parameters :
    ∀ (formals : List Tree) (names : List String),
      formals.mapM parsedParameterName = some names →
      ∀ arguments, formals.length = arguments.length →
        ∃ holes, holeEntries formals arguments = some holes := by
  intro formals
  induction formals with
  | nil =>
      intro names parsed arguments lengths
      cases arguments with
      | nil => exact ⟨[], by simp [holeEntries]⟩
      | cons argument tail => simp at lengths
  | cons formal tail ih =>
      cases formal with
      | list items =>
          intro names parsed arguments lengths
          simp [parsedParameterName] at parsed
      | atom atom =>
          intro names parsed arguments lengths
          cases arguments with
          | nil => simp at lengths
          | cons argument arguments =>
              simp only [List.mapM_cons] at parsed
              have tailParsed : tail.mapM parsedParameterName =
                  some (names.drop 1) := by
                cases result : tail.mapM parsedParameterName with
                | none => simp [parsedParameterName, result] at parsed
                | some tailNames =>
                    have namesEq' : atom.name :: tailNames = names := by
                      simpa [parsedParameterName, result] using parsed
                    have namesEq : names = atom.name :: tailNames := by
                      exact namesEq'.symm
                    subst names
                    simpa using result
              have lengths' : tail.length = arguments.length := by
                simpa only [List.length_cons] using Nat.succ.inj lengths
              obtain ⟨holes, holesAccepted⟩ :=
                ih (names.drop 1) tailParsed arguments lengths'
              refine ⟨(atom.name, argument) :: holes, ?_⟩
              simp [holeEntries, holesAccepted]

/-- If a graph-checked rule has the same signature as a redex, the runtime
    matcher succeeds on that redex. The graph parser guarantees atom-only
    formal parameters; equal signature arity then makes `holeEntries` total. -/
theorem matchRule_isSome_of_parsed_signature
    (rule : Tree) (formalNames : List String) (template : Tree)
    (head : Atom) (arguments : List Tree)
    (parsed : parameters rule = some (formalNames, template))
    (signatureAccepted : signature rule = some (head.name, arguments.length)) :
    (matchRule rule (.list (.atom head :: arguments))).isSome = true := by
  cases rule with
  | atom atom => simp [signature] at signatureAccepted
  | list items =>
      cases items with
      | nil => simp [signature] at signatureAccepted
      | cons pattern rest =>
          cases rest with
          | nil => simp [signature] at signatureAccepted
          | cons second rest =>
              cases rest with
              | nil => simp [signature] at signatureAccepted
              | cons third rest =>
                  cases rest with
                  | nil => simp [signature] at signatureAccepted
                  | cons ruleTemplate rest =>
                      cases rest with
                      | cons extra trailing => simp [signature] at signatureAccepted
                      | nil =>
                          cases pattern with
                          | atom atom => simp [signature] at signatureAccepted
                          | list patternItems =>
                              cases patternItems with
                              | nil => simp [signature] at signatureAccepted
                              | cons patternHead formals =>
                                  cases patternHead with
                                  | list nested => simp [signature] at signatureAccepted
                                  | atom macroHead =>
                                      have parsedNames :
                                          (formals.mapM (fun tree => match tree with
                                            | Tree.atom atom => some atom.name
                                            | _ => none)).map
                                            (fun names => (names, ruleTemplate)) =
                                            some (formalNames, template) := by
                                        simpa [MacroTermination.parameters] using parsed
                                      obtain ⟨names, namesAccepted, pairEq⟩ :=
                                        Option.map_eq_some'.mp parsedNames
                                      have namesAccepted' :
                                          formals.mapM parsedParameterName = some names := by
                                        simpa [parsedParameterName] using namesAccepted
                                      have signaturePair := Option.some.inj signatureAccepted
                                      have headNameEq : macroHead.name = head.name :=
                                        congrArg Prod.fst signaturePair
                                      have arityEq : formals.length = arguments.length :=
                                        congrArg Prod.snd signaturePair
                                      obtain ⟨actualHoles, holesAccepted⟩ :=
                                        holeEntries_some_of_parsed_parameters formals names
                                          namesAccepted' arguments arityEq
                                      have templateEq : ruleTemplate = template :=
                                        congrArg (fun pair : List String × Tree => pair.2) pairEq
                                      subst template
                                      simp [matchRule, headNameEq, holesAccepted]

/-- Every list position is included in the conservative all-arities target
    set. The prefix length is the graph-row index of the first suffix rule. -/
theorem targetsOfAnyArity_before_row_mem (start : Nat) (beforeRows : List (Nat × Tree))
    (row : Nat × Tree) (afterRows : List (Nat × Tree)) :
    start + beforeRows.length ∈ targetsOfAnyArity start (beforeRows ++ row :: afterRows) := by
  induction beforeRows generalizing start with
  | nil => simp [targetsOfAnyArity]
  | cons entry tail ih =>
      change start + (tail.length + 1) ∈
        start :: targetsOfAnyArity (start + 1) (tail ++ row :: afterRows)
      simp only [List.mem_cons]
      right
      have offsetEq : start + (tail.length + 1) = (start + 1) + tail.length := by omega
      rw [offsetEq]
      exact ih (start + 1)

/-- A formal atom occurring anywhere inside a template is a static call to
    every rule when interpreted as a hole substitution. -/
theorem AtomOccurs.staticCall_of_hole {rules : List (Nat × Tree)} {holes : List String}
    {atom : Atom} {tree : Tree} {target : Nat}
    (occurs : AtomOccurs atom tree) (isHole : atom.name ∈ holes)
    (targetMember : target ∈ targetsOfAnyArity 0 rules) :
    StaticCall rules holes tree target := by
  induction occurs with
  | here => exact .substitutedExpression isHole targetMember
  | inList childMember nested ih => exact .nested childMember ih

/-- An accepted rank graph cannot contain a formal parameter occurrence in
    any rule template: scanning that hole emits the current rule's own row
    index as a dependency, producing an impossible self edge. This applies to
    holes at any tree position, including operands and nested lambda/let/match
    bodies. -/
theorem CheckedMacroGraph.no_template_hole_occurrence
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (owner : Nat) (rule : Tree) (holes : List String) (template : Tree)
    (member : (owner, rule) ∈ rules)
    (parsed : parameters rule = some (holes, template)) :
    ∀ atom, AtomOccurs atom template → atom.name ∈ holes → False := by
  intro atom occurs holeMember
  obtain ⟨beforeRows, afterRows, split⟩ := List.mem_decompose_append member
  let rowIndex := beforeRows.length
  have rowsAccepted : graphRows graph.graphFuel rules 0
      (beforeRows ++ (owner, rule) :: afterRows) = some graph.edges := by
    simpa [split] using graph.rowsAccepted
  obtain ⟨beforeEdges, rowAndAfterEdges, beforeAccepted, rowAndAfterAccepted,
      edgesSplit⟩ := graphRows_append_parts graph.graphFuel rules 0 beforeRows
        ((owner, rule) :: afterRows) graph.edges rowsAccepted
  have rowAccepted : graphRows graph.graphFuel rules rowIndex
      ((owner, rule) :: afterRows) = some rowAndAfterEdges := by
    simpa [rowIndex] using rowAndAfterAccepted
  have parsedRow : parameters rule = some (holes, template) := parsed
  have rowAcceptedRaw := rowAccepted
  simp only [graphRows, parsedRow, bind, Option.bind] at rowAccepted
  obtain ⟨dependencies, dependencyAccepted, restAccepted⟩ :=
    option_bind_some_local rowAccepted
  obtain ⟨remaining, remainingAccepted, _rowEdgesEq⟩ :=
    option_bind_some_local restAccepted
  have selfIndexMember : rowIndex ∈ targetsOfAnyArity 0 rules := by
    simpa [rowIndex, split] using
      (targetsOfAnyArity_before_row_mem 0 beforeRows (owner, rule) afterRows)
  have holeCall : StaticCall rules holes template rowIndex :=
    AtomOccurs.staticCall_of_hole occurs holeMember selfIndexMember
  have selfEdgeLocal : (rowIndex, rowIndex) ∈ rowAndAfterEdges :=
    graphRows_static_call_edge graph.graphFuel rules rowIndex owner rule afterRows
      holes template rowIndex rowAndAfterEdges parsedRow dependencyAccepted holeCall rowAcceptedRaw
  have selfEdge : (rowIndex, rowIndex) ∈ graph.edges := by
    rw [edgesSplit]
    exact List.mem_append_of_mem_right beforeEdges selfEdgeLocal
  have impossibleRank := checkRanks_decreases graph.ranksAccepted selfEdge
  exact (Nat.lt_irrefl _ impossibleRank)

/-- Every edge emitted by a row prefix has a parent index strictly before the
    row where that prefix ends. This complements the lower-bound lemma used
    for graph suffixes and lets a rule's row be isolated in the full graph. -/
private theorem mem_append_or_local_early {α : Type} (item : α) (left right : List α)
    (member : item ∈ left ++ right) : item ∈ left ∨ item ∈ right := by
  induction left with
  | nil => simp at member ⊢; exact member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | member
      · exact Or.inl (Or.inl same)
      · rcases ih member with inLeft | inRight
        · exact Or.inl (Or.inr inLeft)
        · exact Or.inr inRight

theorem graphRows_parent_index_upper_bound (fuel : Nat) (rules : List (Nat × Tree)) :
    ∀ (index : Nat) (rows : List (Nat × Tree)) (edges : List Edge),
      graphRows fuel rules index rows = some edges →
      ∀ edge, edge ∈ edges → edge.2 < index + rows.length := by
  intro index rows
  induction rows generalizing index with
  | nil =>
      intro edges accepted edge member
      have edgesNil : [] = edges := by simpa [graphRows] using accepted
      subst edges
      simp at member
  | cons row tail ih =>
      rcases row with ⟨owner, rule⟩
      intro edges accepted edge member
      simp only [graphRows, bind, Option.bind] at accepted
      obtain ⟨parsed, parsedResult, restCheck⟩ := option_bind_some_local accepted
      rcases parsed with ⟨holes, template⟩
      obtain ⟨dependencies, dependencyCheck, restCheck⟩ := option_bind_some_local restCheck
      obtain ⟨remaining, remainingCheck, edgesEqRaw⟩ := option_bind_some_local restCheck
      let latent := rootLiteralAtomTargets rules holes template
      have edgesEq : dependencies.map (fun child => (child, index)) ++
          (latent.map (fun child => (child, index)) ++ remaining) = edges :=
        by simpa [latent] using edgesEqRaw
      have member' : edge ∈ dependencies.map (fun child => (child, index)) ++
          (latent.map (fun child => (child, index)) ++ remaining) := by
        rw [edgesEq]
        exact member
      rcases mem_append_or_local_early edge _ _ member' with inHead | inTail
      · obtain ⟨child, childMember, edgeEq⟩ := List.mem_map.mp inHead
        cases edgeEq
        simp only [List.length_cons]
        omega
      · rcases mem_append_or_local_early edge _ _ inTail with atomEdge | tailEdge
        · obtain ⟨child, childMember, edgeEq⟩ := List.mem_map.mp atomEdge
          cases edgeEq
          simp only [List.length_cons]
          omega
        · have upper := ih (index + 1) remaining remainingCheck edge tailEdge
          simp only [List.length_cons]
          omega

theorem RootExpansionEvidence.checked_counterNeutral_output_frontier_eq_dependencies
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel parentFresh : Nat} {parentInput parentOutput : Tree}
    {parentFinal : Nat} (parent : RootExpansionEvidence rules (copyFuel + 1)
      parentFresh parentInput parentOutput parentFinal)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graph.graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies) :
    MacroTermination.callsFrontier rules parentOutput = dependencies := by
  apply parent.counterNeutral_output_frontier_eq_dependencies graph templateSafe parsed
    dependencyCheck
  intro atom occurs holeMember
  exact graph.no_template_hole_occurrence parent.origin parent.rule
    (parent.holes.map Prod.fst) parent.template parent.member parsed atom occurs holeMember

private theorem mem_append_or_local {α : Type} (item : α) (left right : List α)
    (member : item ∈ left ++ right) : item ∈ left ∨ item ∈ right := by
  induction left with
  | nil => simp at member ⊢; exact member
  | cons head tail ih =>
      simp only [List.cons_append, List.mem_cons] at member ⊢
      rcases member with same | member
      · exact Or.inl (Or.inl same)
      · rcases ih member with inLeft | inRight
        · exact Or.inl (Or.inr inLeft)
        · exact Or.inr inRight

private theorem filter_append_local {α : Type} (predicate : α → Bool)
    (left right : List α) :
    (left ++ right).filter predicate = left.filter predicate ++ right.filter predicate := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
      by_cases keeps : predicate head <;> simp [List.filter, keeps, ih]

private theorem pair_children_filter (children : List Nat) (parent : Nat) :
    (((children.map (fun child => (child, parent))).filter
      (fun edge => decide (edge.2 = parent))).map Prod.fst) = children := by
  induction children with
  | nil => rfl
  | cons head tail ih => simp [List.filter, ih]

private theorem filter_nil_of_false {α : Type} (predicate : α → Bool)
    (items : List α) (falseOnItems : ∀ item, item ∈ items → predicate item = false) :
    items.filter predicate = [] := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      have headFalse := falseOnItems head (by simp)
      have tailFalse : ∀ item, item ∈ tail → predicate item = false := by
        intro item member
        exact falseOnItems item (by simp [member])
      simp [List.filter, headFalse, ih tailFalse]

theorem staticChildren_member (edges : List Edge) {parent child : Nat}
    (member : child ∈ staticChildren edges parent) :
    ∃ edge, edge ∈ edges ∧ edge.1 = child ∧ edge.2 = parent := by
  unfold staticChildren at member
  obtain ⟨edge, edgeFiltered, childEq⟩ := List.mem_map.mp member
  obtain ⟨edgeMember, parentCheck⟩ := List.mem_filter.mp edgeFiltered
  have parentEq : edge.2 = parent := of_decide_eq_true parentCheck
  exact ⟨edge, edgeMember, childEq, parentEq⟩

/- A successful hole substitution is an inherited tree occurrence. Keep this
   separate from template-created calls: copying the same hole several times
   creates several output occurrences with one common source tree. -/
inductive HoleAtomCopies (holes : Holes) : List Tree → List Tree → Prop where
  | nil : HoleAtomCopies holes [] []
  | cons (head : Atom) (argument : Tree) (tail copiedTail : List Tree) :
      lookup head.name holes = some argument →
      HoleAtomCopies holes tail copiedTail →
      HoleAtomCopies holes (.atom head :: tail) (argument :: copiedTail)

theorem HoleAtomCopies.of_all_hole_atoms (holes : Holes) (source : List Tree)
    (allHoleAtoms : ∀ tree, tree ∈ source →
      ∃ head argument, tree = .atom head ∧ lookup head.name holes = some argument) :
    ∃ copied, HoleAtomCopies holes source copied := by
  induction source with
  | nil => exact ⟨[], .nil⟩
  | cons tree tail ih =>
      obtain ⟨head, argument, treeEq, found⟩ := allHoleAtoms tree (by simp)
      subst tree
      have tailProperty : ∀ item, item ∈ tail →
          ∃ head argument, item = .atom head ∧ lookup head.name holes = some argument := by
        intro item member
        exact allHoleAtoms item (List.mem_cons_of_mem _ member)
      obtain ⟨copiedTail, tailCopies⟩ := ih tailProperty
      exact ⟨argument :: copiedTail, .cons head argument tail copiedTail found tailCopies⟩

theorem copyMany_hole_atom_copies (macros : List String) (origin fresh : Nat)
    (holes : Holes) {source copied : List Tree}
    (copies : HoleAtomCopies holes source copied) :
    copyManyWithMacros macros (source.length + 1) origin holes [] fresh source =
      some (copied, fresh) := by
  induction copies with
  | nil => simp [copyManyWithMacros, operations]
  | @cons head argument tail copiedTail found tailCopies ih =>
      have headCopied : copyWithMacros macros (tail.length + 1) origin holes [] fresh
          (.atom head) = some (argument, fresh) := by
        simp [copyWithMacros, operations, lookup, found]
      have headCopied' : (operations macros (tail.length + 1)).copy origin holes [] fresh
          (.atom head) = some (argument, fresh) := by
        simpa [copyWithMacros] using headCopied
      have tailCopied' : (operations macros (tail.length + 1)).copyMany origin holes [] fresh tail =
          some (copiedTail, fresh) := by
        simpa [copyManyWithMacros] using ih
      change (operations macros (tail.length + 2)).copyMany origin holes [] fresh
        (.atom head :: tail) = some (argument :: copiedTail, fresh)
      change ((operations macros (tail.length + 1)).copy origin holes [] fresh (.atom head)).bind
          (fun pair => ((operations macros (tail.length + 1)).copyMany origin holes [] pair.2 tail).bind
            (fun tailPair => some (pair.1 :: tailPair.1, tailPair.2))) = _
      simp [headCopied', tailCopied']

theorem HoleAtomCopies.origin_of_mem {holes : Holes} {source copied : List Tree}
    (copies : HoleAtomCopies holes source copied) {argument : Tree}
    (member : argument ∈ copied) :
    ∃ head, .atom head ∈ source ∧ lookup head.name holes = some argument := by
  induction copies with
  | nil => simp at member
  | @cons head copiedArgument tail copiedTail found tailCopies ih =>
      simp only [List.mem_cons] at member
      rcases member with same | inTail
      · subst argument
        exact ⟨head, by simp, found⟩
      · obtain ⟨sourceHead, sourceMember, sourceLookup⟩ := ih inTail
        exact ⟨sourceHead, List.mem_cons_of_mem _ sourceMember, sourceLookup⟩

theorem HoleAtomCopies.origin_at_index {holes : Holes} {source copied : List Tree}
    (copies : HoleAtomCopies holes source copied) (index : Nat) {argument : Tree}
    (found : copied.get? index = some argument) :
    ∃ head, source.get? index = some (.atom head) ∧
      lookup head.name holes = some argument := by
  induction copies generalizing index argument with
  | nil => simp [List.get?] at found
  | @cons head copiedArgument tail copiedTail holeFound tailCopies ih =>
      cases index with
      | zero =>
          simp [List.get?] at found
          subst argument
          exact ⟨head, rfl, holeFound⟩
      | succ index =>
          simp [List.get?] at found
          obtain ⟨sourceHead, sourceFound, sourceLookup⟩ := ih index found
          exact ⟨sourceHead, by simpa [List.get?] using sourceFound, sourceLookup⟩

theorem HoleAtomCopies.mem_of_origin {holes : Holes} {source copied : List Tree}
    (copies : HoleAtomCopies holes source copied) (head : Atom) (argument : Tree)
    (sourceMember : .atom head ∈ source)
    (sourceLookup : lookup head.name holes = some argument) :
    argument ∈ copied := by
  induction copies with
  | nil => simp at sourceMember
  | @cons copiedHead copiedArgument tail copiedTail found tailCopies ih =>
      simp only [List.mem_cons] at sourceMember
      rcases sourceMember with same | inTail
      · have headEq : copiedHead = head := (Tree.atom.inj same).symm
        subst copiedHead
        have argumentEq : copiedArgument = argument :=
          Option.some.inj (found.symm.trans sourceLookup)
        subst copiedArgument
        simp
      · exact List.mem_cons_of_mem _ (ih inTail)

theorem HoleAtomCopies.inherited_static_call {rules : List (Nat × Tree)}
    {holes : Holes} {source copied : List Tree} {target : Nat}
    (copies : HoleAtomCopies holes source copied)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target := by
  obtain ⟨argument, member, argumentCall⟩ := call
  obtain ⟨holeHead, sourceMember, sourceLookup⟩ := copies.origin_of_mem member
  exact ⟨holeHead, argument, sourceMember, sourceLookup, argumentCall⟩

theorem HoleAtomCopies.static_calls_iff {rules : List (Nat × Tree)}
    {holes : Holes} {source copied : List Tree} {target : Nat}
    (copies : HoleAtomCopies holes source copied) :
    HasStaticCall rules [] copied target ↔
      ∃ holeHead argument, .atom holeHead ∈ source ∧
        lookup holeHead.name holes = some argument ∧
        StaticCall rules [] argument target := by
  constructor
  · exact copies.inherited_static_call
  · rintro ⟨holeHead, argument, sourceMember, sourceLookup, argumentCall⟩
    exact ⟨argument, copies.mem_of_origin holeHead argument sourceMember sourceLookup,
      argumentCall⟩

/-- For an all-hole source list, an actual successful `copyManyWithMacros`
   call preserves exactly the static calls found in the substituted argument
   trees. This packages the operational copy result with the occurrence
   correspondence, including repeated uses of the same hole. -/
theorem copyMany_all_hole_atoms_static_calls_iff (macros : List String)
    (origin fresh : Nat) (holes : Holes) (source copied : List Tree)
    (allHoleAtoms : ∀ tree, tree ∈ source →
      ∃ head argument, tree = .atom head ∧ lookup head.name holes = some argument)
    (accepted : copyManyWithMacros macros (source.length + 1) origin holes [] fresh source =
      some (copied, fresh)) (rules : List (Nat × Tree)) (target : Nat) :
    HasStaticCall rules [] copied target ↔
      ∃ holeHead argument, .atom holeHead ∈ source ∧
        lookup holeHead.name holes = some argument ∧ StaticCall rules [] argument target := by
  obtain ⟨expected, copies⟩ := HoleAtomCopies.of_all_hole_atoms holes source allHoleAtoms
  have actual : copyManyWithMacros macros (source.length + 1) origin holes [] fresh source =
      some (expected, fresh) := copyMany_hole_atom_copies macros origin fresh holes copies
  have copiedEq : expected = copied := by
    have pairEq := Option.some.inj (actual.symm.trans accepted)
    exact congrArg Prod.fst pairEq
  subst copied
  exact copies.static_calls_iff

theorem copyMany_all_hole_atoms_calls_have_inherited_provenance
    (macros : List String) (copyOrigin fresh : Nat) (holes : Holes)
    (source copied : List Tree)
    (allHoleAtoms : ∀ tree, tree ∈ source →
      ∃ head argument, tree = .atom head ∧ lookup head.name holes = some argument)
    (accepted : copyManyWithMacros macros (source.length + 1) copyOrigin holes [] fresh source =
      some (copied, fresh)) (rules : List (Nat × Tree)) (target : Nat)
    (call : HasStaticCall rules [] copied target) :
    ∃ holeHead argument, .atom holeHead ∈ source ∧
      lookup holeHead.name holes = some argument ∧
      StaticCall rules [] argument target ∧
      AtomCopyProvenance copyOrigin holes [] holeHead argument := by
  have correspondence := copyMany_all_hole_atoms_static_calls_iff macros copyOrigin fresh
    holes source copied allHoleAtoms accepted rules target
  obtain ⟨holeHead, argument, sourceMember, sourceLookup, inheritedCall⟩ :=
    correspondence.mp call
  have provenance := copyWithMacros_hole_atom_is_inherited macros copyOrigin fresh holes []
    holeHead argument rfl sourceLookup
  exact ⟨holeHead, argument, sourceMember, sourceLookup, inheritedCall, provenance⟩

/- `graphRows` emits one contiguous edge block per row. Since later rows
   increment the parent index, a checked suffix cannot add edges to the
   current row. This exposes the row's dependency occurrences, including
   duplicates, as precisely its graph children. -/
theorem graphRows_parent_index_lower_bound (fuel : Nat) (rules : List (Nat × Tree)) :
    ∀ (index : Nat) (rows : List (Nat × Tree)) (edges : List Edge),
      graphRows fuel rules index rows = some edges →
      ∀ edge, edge ∈ edges → index ≤ edge.2 := by
  intro index rows
  induction rows generalizing index with
  | nil =>
      intro edges accepted edge member
      have edgesNil : [] = edges := by simpa [graphRows] using accepted
      subst edges
      simp at member
  | cons row tail ih =>
      rcases row with ⟨owner, rule⟩
      intro edges accepted edge member
      simp only [graphRows, bind, Option.bind] at accepted
      obtain ⟨parsed, parsedResult, restCheck⟩ := option_bind_some_local accepted
      rcases parsed with ⟨holes, template⟩
      obtain ⟨dependencies, dependencyCheck, restCheck⟩ := option_bind_some_local restCheck
      obtain ⟨remaining, remainingCheck, edgesEqRaw⟩ := option_bind_some_local restCheck
      let latent := rootLiteralAtomTargets rules holes template
      have edgesEq : dependencies.map (fun child => (child, index)) ++
          (latent.map (fun child => (child, index)) ++ remaining) = edges :=
        by simpa [latent] using edgesEqRaw
      have member' : edge ∈ dependencies.map (fun child => (child, index)) ++
          (latent.map (fun child => (child, index)) ++ remaining) := by
        rw [edgesEq]
        exact member
      rcases mem_append_or_local edge _ _ member' with inHead | inTail
      · obtain ⟨child, childMember, edgeEq⟩ := List.mem_map.mp inHead
        cases edgeEq
        exact Nat.le_refl index
      · rcases mem_append_or_local edge _ _ inTail with atomEdge | tailEdge
        · obtain ⟨child, childMember, edgeEq⟩ := List.mem_map.mp atomEdge
          cases edgeEq
          exact Nat.le_refl index
        · have lower := ih (index + 1) remaining remainingCheck edge tailEdge
          omega

theorem graphRows_children_eq_dependencies (fuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (edges : List Edge) (dependencies : List Nat) (holes : List String) (template : Tree)
    (parsed : parameters rule = some (holes, template))
    (callsChecked : calls fuel rules holes template = some dependencies)
    (accepted : graphRows fuel rules index ((owner, rule) :: tail) = some edges) :
    staticChildren edges index = dependencies ++ rootLiteralAtomTargets rules holes template := by
  simp only [graphRows, parsed, bind, Option.bind] at accepted
  obtain ⟨actualDependencies, actualCalls, restCheck⟩ := option_bind_some_local accepted
  obtain ⟨remaining, remainingCheck, edgesEqRaw⟩ := option_bind_some_local restCheck
  have sameDependencies : actualDependencies = dependencies :=
    Option.some.inj (actualCalls.symm.trans callsChecked)
  let latent := rootLiteralAtomTargets rules holes template
  have edgesEqActual : actualDependencies.map (fun child => (child, index)) ++
      (latent.map (fun child => (child, index)) ++ remaining) = edges :=
    by simpa [latent] using edgesEqRaw
  rw [sameDependencies] at edgesEqActual
  have edgesEq := edgesEqActual
  subst actualDependencies
  have remainingIndex : ∀ edge, edge ∈ remaining → edge.2 ≠ index := by
    intro edge member
    have lower := graphRows_parent_index_lower_bound fuel rules (index + 1) tail
      remaining remainingCheck edge member
    omega
  unfold staticChildren
  rw [← edgesEq]
  rw [filter_append_local]
  rw [filter_append_local]
  have tailFiltered : remaining.filter (fun edge => decide (edge.2 = index)) = [] :=
    filter_nil_of_false _ remaining (by
      intro edge member
      have notIndex := remainingIndex edge member
      simp [notIndex])
  simp only [List.map_append, pair_children_filter, tailFiltered]
  simp [latent]

/-- Recover a rule's complete checked child list from its membership in the
    ordered program table. Prefix rows and later rows are excluded by their
    parent indices, while duplicate dependency occurrences are preserved. -/
theorem CheckedMacroGraph.rule_staticChildren
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (owner : Nat) (rule : Tree) (holes : List String) (template : Tree)
    (member : (owner, rule) ∈ rules)
    (parsed : parameters rule = some (holes, template)) :
    ∃ (index : Nat) (dependencies : List Nat),
      (∃ beforeRows afterRows, rules = beforeRows ++ (owner, rule) :: afterRows ∧
        index = beforeRows.length) ∧
      calls graph.graphFuel rules holes template = some dependencies ∧
      staticChildren graph.edges index =
        dependencies ++ rootLiteralAtomTargets rules holes template := by
  obtain ⟨beforeRows, afterRows, split⟩ := List.mem_decompose_append member
  let index := beforeRows.length
  have rowsAccepted : graphRows graph.graphFuel rules 0
      (beforeRows ++ (owner, rule) :: afterRows) = some graph.edges := by
    simpa [split] using graph.rowsAccepted
  obtain ⟨beforeEdges, rowAndAfterEdges, beforeAccepted, rowAndAfterAccepted,
      edgesSplit⟩ := graphRows_append_parts graph.graphFuel rules 0 beforeRows
        ((owner, rule) :: afterRows) graph.edges rowsAccepted
  have rowAccepted : graphRows graph.graphFuel rules index
      ((owner, rule) :: afterRows) = some rowAndAfterEdges := by
    simpa [index] using rowAndAfterAccepted
  have beforeUpper := graphRows_parent_index_upper_bound graph.graphFuel rules 0
    beforeRows beforeEdges beforeAccepted
  have beforeFiltered : beforeEdges.filter (fun edge => decide (edge.2 = index)) = [] :=
    filter_nil_of_false _ beforeEdges (by
      intro edge edgeMember
      have upper := beforeUpper edge edgeMember
      have parentLt : edge.2 < beforeRows.length := by simpa [index] using upper
      simp [index, Nat.ne_of_lt parentLt])
  have globalChildren : staticChildren graph.edges index =
      staticChildren rowAndAfterEdges index := by
    unfold staticChildren
    rw [edgesSplit, filter_append_local, beforeFiltered]
    simp
  have rowAcceptedRaw := rowAccepted
  simp only [graphRows, parsed, bind, Option.bind] at rowAccepted
  obtain ⟨dependencies, dependencyAccepted, _restAccepted⟩ :=
    option_bind_some_local rowAccepted
  have children := graphRows_children_eq_dependencies graph.graphFuel rules
    index owner rule afterRows rowAndAfterEdges dependencies holes template
    parsed dependencyAccepted rowAcceptedRaw
  refine ⟨index, dependencies, ⟨beforeRows, afterRows, split, rfl⟩,
    dependencyAccepted, ?_⟩
  rw [globalChildren]
  exact children

/-- Recover a checked rule's static children at a caller-supplied row split.
    This variant preserves the exact position selected by `tryRoot`, even if
    an identical rule entry occurs later in the table. -/
theorem CheckedMacroGraph.rule_staticChildren_at_split
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (beforeRows afterRows : List (Nat × Tree)) (owner : Nat) (rule : Tree)
    (holes : List String) (template : Tree)
    (split : rules = beforeRows ++ (owner, rule) :: afterRows)
    (parsed : parameters rule = some (holes, template)) :
    ∃ dependencies,
      calls graph.graphFuel rules holes template = some dependencies ∧
      staticChildren graph.edges beforeRows.length =
        dependencies ++ rootLiteralAtomTargets rules holes template := by
  let index := beforeRows.length
  have rowsAccepted : graphRows graph.graphFuel rules 0
      (beforeRows ++ (owner, rule) :: afterRows) = some graph.edges := by
    simpa [split] using graph.rowsAccepted
  obtain ⟨beforeEdges, rowAndAfterEdges, beforeAccepted, rowAndAfterAccepted,
      edgesSplit⟩ := graphRows_append_parts graph.graphFuel rules 0 beforeRows
        ((owner, rule) :: afterRows) graph.edges rowsAccepted
  have rowAccepted : graphRows graph.graphFuel rules index
      ((owner, rule) :: afterRows) = some rowAndAfterEdges := by
    simpa [index] using rowAndAfterAccepted
  have beforeUpper := graphRows_parent_index_upper_bound graph.graphFuel rules 0
    beforeRows beforeEdges beforeAccepted
  have beforeFiltered : beforeEdges.filter (fun edge => decide (edge.2 = index)) = [] :=
    filter_nil_of_false _ beforeEdges (by
      intro edge edgeMember
      have upper := beforeUpper edge edgeMember
      have parentLt : edge.2 < beforeRows.length := by simpa [index] using upper
      simp [index, Nat.ne_of_lt parentLt])
  have globalChildren : staticChildren graph.edges index =
      staticChildren rowAndAfterEdges index := by
    unfold staticChildren
    rw [edgesSplit, filter_append_local, beforeFiltered]
    simp
  have rowAcceptedRaw := rowAccepted
  simp only [graphRows, parsed, bind, Option.bind] at rowAccepted
  obtain ⟨dependencies, dependencyAccepted, _restAccepted⟩ :=
    option_bind_some_local rowAccepted
  have children := graphRows_children_eq_dependencies graph.graphFuel rules
    index owner rule afterRows rowAndAfterEdges dependencies holes template
    parsed dependencyAccepted rowAcceptedRaw
  refine ⟨dependencies, dependencyAccepted, ?_⟩
  rw [globalChildren]
  exact children

/-- A rule's row position is one of the static candidates for its own
    signature. The explicit index is the table position used by both
    `targetsOfSignature` and `graphRows`, independent of the rule's owner tag. -/
private theorem targetsOfSignature_mem_at_row
    (name : String) (arity : Nat) (beforeRows : List (Nat × Tree))
    (owner : Nat) (rule : Tree) (suffix : List (Nat × Tree))
    (signatureAccepted : signature rule = some (name, arity)) :
    beforeRows.length ∈ targetsOfSignature name arity 0
      (beforeRows ++ (owner, rule) :: suffix) := by
  have general : ∀ start,
      start + beforeRows.length ∈ targetsOfSignature name arity start
        (beforeRows ++ (owner, rule) :: suffix) := by
    intro start
    induction beforeRows generalizing start with
    | nil =>
        simp [MacroTermination.targetsOfSignature, signatureAccepted]
    | cons first tail ih =>
        rcases first with ⟨firstOwner, firstRule⟩
        change start + (tail.length + 1) ∈
          targetsOfSignature name arity start
            ((firstOwner, firstRule) :: (tail ++ (owner, rule) :: suffix))
        simp only [MacroTermination.targetsOfSignature]
        split
        · have tailMember := ih (start + 1)
          have indexEq : start + (tail.length + 1) = (start + 1) + tail.length := by omega
          rw [indexEq]
          exact List.mem_cons_of_mem _ tailMember
        · have tailMember := ih (start + 1)
          have indexEq : start + (tail.length + 1) = (start + 1) + tail.length := by omega
          rw [indexEq]
          exact tailMember
  simpa using general 0

private theorem targetsOfSignature_first_of_misses
    (name : String) (arity start : Nat) (beforeRows : List (Nat × Tree))
    (owner : Nat) (rule : Tree) (afterRows : List (Nat × Tree))
    (beforeMiss : ∀ row, row ∈ beforeRows →
      signature row.2 ≠ some (name, arity))
    (selectedMatches : signature rule = some (name, arity)) :
    targetsOfSignature name arity start (beforeRows ++ (owner, rule) :: afterRows) =
      (start + beforeRows.length) ::
        targetsOfSignature name arity (start + beforeRows.length + 1) afterRows := by
  induction beforeRows generalizing start with
  | nil =>
      simp [MacroTermination.targetsOfSignature, selectedMatches]
  | cons first tail ih =>
      rcases first with ⟨firstOwner, firstRule⟩
      have firstMiss : signature firstRule ≠ some (name, arity) := by
        exact beforeMiss (firstOwner, firstRule) (by simp)
      have tailMiss : ∀ row, row ∈ tail → signature row.2 ≠ some (name, arity) := by
        intro row member
        exact beforeMiss row (List.mem_cons_of_mem _ member)
      have tailEq := ih (start + 1) tailMiss
      have indexEq : start + (tail.length + 1) = start + 1 + tail.length := by omega
      have nextEq : start + 1 + tail.length + 1 = start + (tail.length + 1) + 1 := by omega
      change (if signature firstRule = some (name, arity) then
          start :: targetsOfSignature name arity (start + 1)
            (tail ++ (owner, rule) :: afterRows)
        else targetsOfSignature name arity (start + 1)
          (tail ++ (owner, rule) :: afterRows)) =
        (start + (tail.length + 1)) ::
          targetsOfSignature name arity (start + (tail.length + 1) + 1) afterRows
      rw [if_neg firstMiss, tailEq]
      rw [← indexEq]

/-- Combining runtime first-match evidence with successful graph parsing shows
    that the selected rule row is the first static candidate for that redex.
    This is the ordering fact needed by `FrontierExpansionBlock`. -/
theorem CheckedMacroGraph.selected_row_is_first_candidate
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    ∃ (selected : RootExpansionEvidence rules fuel fresh input output final)
      (beforeRows afterRows : List (Nat × Tree)) (index : Nat)
      (head : Atom) (arguments : List Tree),
      rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
      index = beforeRows.length ∧
      input = .list (.atom head :: arguments) ∧
      targetsOfSignature head.name arguments.length 0 rules =
        index :: targetsOfSignature head.name arguments.length (index + 1) afterRows := by
  obtain ⟨beforeRows, afterRows, selected, split, priorMisses⟩ :=
    evidence.first_match_prefix
  obtain ⟨ruleName, arity, head, arguments, selectedSignature, inputShape,
      nameMatch, arityMatch⟩ := MacroTermination.successful_match_has_signature
    selected.rule input selected.holes selected.template selected.matched
  have signatureAtInput : signature selected.rule =
      some (head.name, arguments.length) := by
    simpa [nameMatch, arityMatch] using selectedSignature
  have graphAccepted : graphRows graph.graphFuel rules 0
      (beforeRows ++ (selected.origin, selected.rule) :: afterRows) =
        some graph.edges := by
    simpa [split] using graph.rowsAccepted
  obtain ⟨beforeEdges, _suffixEdges, beforeAccepted, _suffixAccepted, _edgesSplit⟩ :=
    graphRows_append_parts graph.graphFuel rules 0 beforeRows
      ((selected.origin, selected.rule) :: afterRows) graph.edges graphAccepted
  have beforeMiss : ∀ row, row ∈ beforeRows →
      signature row.2 ≠ some (head.name, arguments.length) := by
    intro row member
    obtain ⟨formalNames, rowTemplate, parsed⟩ :=
      graphRows_rows_parameters graph.graphFuel rules 0 beforeRows beforeEdges
        beforeAccepted row.1 row.2 member
    intro sameSignature
    have priorMatch : (matchRule row.2 input).isSome = true :=
      by
        simpa [inputShape] using
          matchRule_isSome_of_parsed_signature row.2 formalNames rowTemplate head arguments
            parsed sameSignature
    have misses := priorMisses row member
    cases result : matchRule row.2 input with
    | none => simp [result] at priorMatch
    | some pair => simp [result] at misses
  have candidatesShape := targetsOfSignature_first_of_misses head.name arguments.length 0
    beforeRows selected.origin selected.rule afterRows beforeMiss signatureAtInput
  exact ⟨selected, beforeRows, afterRows, beforeRows.length, head, arguments,
    split, rfl, inputShape, by simpa [split] using candidatesShape⟩

/- The selected row is part of the actual redex candidate block. -/
theorem RootExpansionEvidence.rowIndex_mem_input_candidates
    {rules : List (Nat × Tree)} {fuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    ∃ (index : Nat) (head : Atom) (arguments : List Tree)
      (beforeRows afterRows : List (Nat × Tree)),
      input = .list (.atom head :: arguments) ∧
      rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows ∧
      index = beforeRows.length ∧
      index ∈ targetsOfSignature head.name arguments.length 0 rules := by
  obtain ⟨ruleName, arity, head, arguments, signatureMatch, inputShape,
      nameMatch, arityMatch⟩ := MacroTermination.successful_match_has_signature
    evidence.rule input evidence.holes evidence.template evidence.matched
  obtain ⟨beforeRows, afterRows, rulesSplit⟩ :=
    List.mem_decompose_append evidence.member
  have rowMember := targetsOfSignature_mem_at_row ruleName arity beforeRows
    evidence.origin evidence.rule afterRows signatureMatch
  rw [← nameMatch, arityMatch] at rowMember
  exact ⟨beforeRows.length, head, arguments, beforeRows, afterRows,
    inputShape, rulesSplit, rfl, by simpa [rulesSplit] using rowMember⟩

def natSum : List Nat → Nat
  | [] => 0
  | head :: tail => head + natSum tail

def rankWeightFuel (edges : List Edge) (ranks : List Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, parent =>
      1 + natSum ((staticChildren edges parent).map
        (rankWeightFuel edges ranks fuel))

def rankWeight (edges : List Edge) (ranks : List Nat) (node : Nat) : Nat :=
  rankWeightFuel edges ranks (rank ranks node) node

private theorem list_map_eq_of_pointwise {α β : Type} (items : List α)
    (left right : α → β) (same : ∀ item, item ∈ items → left item = right item) :
    items.map left = items.map right := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      have headSame := same head (by simp)
      have tailSame : ∀ item, item ∈ tail → left item = right item := by
        intro item member
        exact same item (by simp [member])
      simp [headSame, ih tailSame]

theorem rankWeightFuel_stable (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) :
    ∀ fuel node, rank ranks node ≤ fuel →
      rankWeightFuel edges ranks (fuel + 1) node =
        rankWeightFuel edges ranks fuel node := by
  intro fuel
  induction fuel with
  | zero =>
      intro node nodeRank
      have rankZero : rank ranks node = 0 := by omega
      have noChildren : staticChildren edges node = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro child childMember
        obtain ⟨edge, edgeMember, childEq, parentEq⟩ :=
          staticChildren_member edges childMember
        subst child
        subst node
        have strict := checkRanks_decreases accepted
          (show Calls edges edge.1 edge.2 from edgeMember)
        omega
      simp [rankWeightFuel, rankZero, noChildren, natSum]
  | succ fuel ih =>
      intro node nodeRank
      have eachChild : ∀ child, child ∈ staticChildren edges node →
          rankWeightFuel edges ranks (fuel + 1) child =
            rankWeightFuel edges ranks fuel child := by
        intro child childMember
        obtain ⟨edge, edgeMember, childEq, parentEq⟩ :=
          staticChildren_member edges childMember
        subst child
        subst node
        have strict := checkRanks_decreases accepted
          (show Calls edges edge.1 edge.2 from edgeMember)
        exact ih edge.1 (by omega)
      change 1 + natSum ((staticChildren edges node).map
          (rankWeightFuel edges ranks (fuel + 1))) =
        1 + natSum ((staticChildren edges node).map
          (rankWeightFuel edges ranks fuel))
      rw [list_map_eq_of_pointwise _ _ _ eachChild]

theorem rankWeightFuel_eq_rankWeight_of_bound (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) :
    ∀ fuel node, rank ranks node ≤ fuel →
      rankWeightFuel edges ranks fuel node = rankWeight edges ranks node := by
  intro fuel
  induction fuel with
  | zero =>
      intro node bound
      have rankZero : rank ranks node = 0 := by omega
      simp [rankWeight, rankZero]
  | succ fuel ih =>
      intro node bound
      by_cases atTop : rank ranks node = fuel + 1
      · simp [rankWeight, atTop]
      · have below : rank ranks node ≤ fuel := by omega
        rw [rankWeightFuel_stable edges ranks accepted fuel node below]
        exact ih node below

theorem rankWeight_eq_one_add_staticChildren (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) (parent : Nat) :
    rankWeight edges ranks parent =
      1 + natSum ((staticChildren edges parent).map
        (rankWeight edges ranks)) := by
  cases parentRank : rank ranks parent with
  | zero =>
      have noChildren : staticChildren edges parent = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro child childMember
        obtain ⟨edge, edgeMember, childEq, parentEq⟩ :=
          staticChildren_member edges childMember
        subst child
        subst parent
        have strict := checkRanks_decreases accepted
          (show Calls edges edge.1 edge.2 from edgeMember)
        omega
      simp [rankWeight, parentRank, rankWeightFuel, noChildren, natSum]
  | succ fuel =>
      have eachChild : ∀ child, child ∈ staticChildren edges parent →
          rankWeightFuel edges ranks fuel child = rankWeight edges ranks child := by
        intro child childMember
        obtain ⟨edge, edgeMember, childEq, parentEq⟩ :=
          staticChildren_member edges childMember
        subst child
        subst parent
        have strict := checkRanks_decreases accepted
          (show Calls edges edge.1 edge.2 from edgeMember)
        exact rankWeightFuel_eq_rankWeight_of_bound edges ranks accepted fuel edge.1
          (by omega)
      change rankWeightFuel edges ranks (rank ranks parent) parent =
        1 + natSum ((staticChildren edges parent).map (rankWeight edges ranks))
      rw [parentRank]
      change 1 + natSum ((staticChildren edges parent).map
          (rankWeightFuel edges ranks fuel)) =
        1 + natSum ((staticChildren edges parent).map (rankWeight edges ranks))
      rw [list_map_eq_of_pointwise _ _ _ eachChild]

inductive ListSubbag {α : Type} : List α → List α → Prop where
  | nil (large : List α) : ListSubbag [] large
  | skip (head : α) (small large : List α) :
      ListSubbag small large → ListSubbag small (head :: large)
  | keep (head : α) (small large : List α) :
      ListSubbag small large → ListSubbag (head :: small) (head :: large)

theorem ListSubbag.member {α : Type} {small large : List α} {item : α}
    (contained : ListSubbag small large) (member : item ∈ small) : item ∈ large := by
  induction contained with
  | nil large => simp at member
  | skip head small large contained ih =>
      simp only [List.mem_cons] at member ⊢
      exact Or.inr (ih member)
  | keep head small large contained ih =>
      simp only [List.mem_cons] at member ⊢
      rcases member with same | inTail
      · exact Or.inl same
      · exact Or.inr (ih inTail)

theorem ListSubbag.append_right {α : Type} (left right : List α) :
    ListSubbag left (left ++ right) := by
  induction left with
  | nil => exact .nil right
  | cons head tail ih =>
      exact .keep head tail (tail ++ right) ih

theorem ListSubbag.refl {α : Type} (items : List α) : ListSubbag items items := by
  induction items with
  | nil => exact .nil []
  | cons head tail ih => exact .keep head tail tail ih

theorem ListSubbag.append {α : Type} {smallLeft largeLeft smallRight largeRight : List α}
    (left : ListSubbag smallLeft largeLeft) (right : ListSubbag smallRight largeRight) :
    ListSubbag (smallLeft ++ smallRight) (largeLeft ++ largeRight) := by
  induction left generalizing smallRight largeRight with
  | nil largeLeft =>
      induction largeLeft with
      | nil => simpa using right
      | cons head tail ih => exact .skip head smallRight (tail ++ largeRight) ih
  | skip head smallLeft largeLeft left ih =>
      simpa [List.cons_append] using
        (ListSubbag.skip head (smallLeft ++ smallRight) (largeLeft ++ largeRight)
          (ih right))
  | keep head smallLeft largeLeft left ih =>
      simpa [List.cons_append] using
        (ListSubbag.keep head (smallLeft ++ smallRight) (largeLeft ++ largeRight)
          (ih right))

def rootCallTargets (rules : List (Nat × Tree)) : List Tree → List Nat
  | .atom head :: arguments => targetsOfSignature head.name arguments.length 0 rules
  | _ => []

theorem ShapePreservingTreesCopy.length_eq
    {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : List Tree}
    (copies : ShapePreservingTreesCopy copyOrigin holes renames source copied) :
    source.length = copied.length := by
  induction source generalizing copied with
  | nil => cases copies with | nil => rfl
  | cons sourceHead sourceTail ih =>
      cases copies with
      | cons headCopy tailCopy => simp [ih tailCopy]

theorem ShapePreservingTreesCopy.rootCallTargets_subbag
    {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {rules : List (Nat × Tree)} {source copied : List Tree}
    (copies : ShapePreservingTreesCopy copyOrigin holes renames source copied)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) (.list source))
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = []) :
    ListSubbag (rootCallTargets rules copied) (rootCallTargets rules source) := by
  induction source generalizing copied with
  | nil => cases copies with | nil => exact .nil []
  | cons sourceHead sourceTail ih =>
      cases copies with
      | @cons _ copiedHead _ copiedTail headCopy tailCopy =>
          have headNoHoles : NoHoleOccurrence (holes.map Prod.fst) sourceHead := by
            intro atom occurs
            exact noHoles atom (.inList (by simp) occurs)
          cases sourceHead with
          | atom sourceAtom =>
              cases headCopy with
              | atom provenance =>
                  cases provenance with
                  | renamed replacement renameFound =>
                      have noTargets := noRenamedCandidates sourceAtom replacement
                        renameFound sourceTail.length
                      have tailLength := ShapePreservingTreesCopy.length_eq tailCopy
                      have noTargetsCopied :
                          targetsOfSignature replacement.name copiedTail.length 0 rules = [] := by
                        rw [← tailLength]
                        exact noTargets
                      simp only [rootCallTargets, noTargetsCopied]
                      exact .nil _
                  | inherited argument renameMiss holeHit =>
                      have keyMember : sourceAtom.name ∈ holes.map Prod.fst :=
                        lookup_some_implies_mem_keys sourceAtom.name holes _ holeHit
                      exact False.elim
                        (headNoHoles sourceAtom (.here sourceAtom) keyMember)
                  | templateAtom renameMiss holeMiss =>
                      have tailLength := ShapePreservingTreesCopy.length_eq tailCopy
                      simp [rootCallTargets, tailLength]
                      exact ListSubbag.refl _
              | unchangedAtom =>
                  have tailLength := ShapePreservingTreesCopy.length_eq tailCopy
                  simp [rootCallTargets, tailLength]
                  exact ListSubbag.refl _
              | macroHeadAtom _ =>
                  have tailLength := ShapePreservingTreesCopy.length_eq tailCopy
                  simp [rootCallTargets, tailLength]
                  exact ListSubbag.refl _
          | list sourceItems =>
              cases headCopy with
              | list _ => exact .nil []

theorem calls_list_of_callsMany (fuel : Nat) (rules : List (Nat × Tree))
    (items : List Tree) (targets : List Nat)
    (nestedAccepted : callsMany fuel rules [] items = some targets) :
    calls (fuel + 1) rules [] (.list items) =
      some (rootCallTargets rules items ++ targets) := by
  have nestedResult : (callOperations fuel).callsMany rules [] items = some targets := by
    simpa [callsMany] using nestedAccepted
  cases items with
  | nil =>
      simp only [calls, callOperations]
      rw [nestedResult]
      simp [rootCallTargets]
  | cons first rest =>
      cases first with
      | atom head =>
          simp only [calls, callOperations]
          rw [nestedResult]
          simp [rootCallTargets]
      | list nested =>
          simp only [calls, callOperations]
          rw [nestedResult]
          simp [rootCallTargets]

theorem ShapePreservingTreeCopy.calls_subbag_of_noHoles
    {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {rules : List (Nat × Tree)} {source copied : Tree}
    (copies : ShapePreservingTreeCopy copyOrigin holes renames source copied)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) source)
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = []) :
    ∀ fuel targets, calls fuel rules [] copied = some targets →
      ∃ sourceTargets, calls fuel rules [] source = some sourceTargets ∧
        ListSubbag targets sourceTargets := by
  refine ShapePreservingTreeCopy.rec
    (motive_1 := fun source copied _ =>
      NoHoleOccurrence (holes.map Prod.fst) source →
      ∀ fuel targets, calls fuel rules [] copied = some targets →
        ∃ sourceTargets, calls fuel rules [] source = some sourceTargets ∧
          ListSubbag targets sourceTargets)
    (motive_2 := fun source copied _ =>
      NoHoleOccurrence (holes.map Prod.fst) (.list source) →
      ∀ fuel targets, callsMany fuel rules [] copied = some targets →
        ∃ sourceTargets, callsMany fuel rules [] source = some sourceTargets ∧
          ListSubbag targets sourceTargets)
    ?_ ?_ ?_ ?_ ?_ ?_ copies noHoles
  · intro sourceAtom copiedTree provenance noHole fuel targets accepted
    cases provenance with
    | renamed replacement renameFound =>
        cases fuel with
        | zero => simp [calls, callOperations] at accepted
        | succ fuel =>
            have targetsEq : targets = [] := by
              simpa [calls, callOperations] using accepted.symm
            subst targets
            exact ⟨[], by simp [calls, callOperations], .nil []⟩
    | inherited argument renameMiss holeHit =>
        have keyMember : sourceAtom.name ∈ holes.map Prod.fst :=
          lookup_some_implies_mem_keys sourceAtom.name holes _ holeHit
        exact False.elim (noHole sourceAtom (.here sourceAtom) keyMember)
    | templateAtom renameMiss holeMiss =>
        cases fuel with
        | zero => simp [calls, callOperations] at accepted
        | succ fuel =>
            have targetsEq : targets = [] := by
              simpa [calls, callOperations] using accepted.symm
            subst targets
            exact ⟨[], by simp [calls, callOperations], .nil []⟩
  · intro sourceAtom noHole fuel targets accepted
    cases fuel with
    | zero => simp [calls, callOperations] at accepted
    | succ fuel =>
        have targetsEq : targets = [] := by
          simpa [calls, callOperations] using accepted.symm
        subst targets
        exact ⟨[], by simp [calls, callOperations], .nil []⟩
  · intro sourceAtom holeMiss noHole fuel targets accepted
    cases fuel with
    | zero => simp [calls, callOperations] at accepted
    | succ fuel =>
        have targetsEq : targets = [] := by
          simpa [calls, callOperations] using accepted.symm
        subst targets
        exact ⟨[], by simp [calls, callOperations], .nil []⟩
  · intro items copiedItems children childrenIH noHole fuel targets accepted
    cases fuel with
    | zero => simp [calls, callOperations] at accepted
    | succ fuel =>
        have childrenNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list items) := noHole
        have rootCovered := children.rootCallTargets_subbag childrenNoHoles
          noRenamedCandidates
        obtain ⟨rootBlock, nested, nestedAccepted, frontierEq, rootEq⟩ :=
          MacroTermination.calls_list_root_block fuel rules [] copiedItems targets accepted
        have rootBlockEq : rootBlock = rootCallTargets rules copiedItems := by
          rw [rootEq]
          cases copiedItems with
          | nil => rfl
          | cons first rest => cases first <;>
              simp [MacroTermination.rootCallCandidates, rootCallTargets]
        have copiedNested : callsMany fuel rules [] copiedItems = some nested :=
          nestedAccepted
        obtain ⟨sourceNested, sourceNestedAccepted, nestedCovered⟩ :=
          childrenIH noHole fuel nested copiedNested
        have outputEq : rootCallTargets rules copiedItems ++ nested = targets := by
          calc
            rootCallTargets rules copiedItems ++ nested = rootBlock ++ nested := by
              rw [rootBlockEq]
            _ = targets := frontierEq.symm
        have sourceAccepted := calls_list_of_callsMany fuel rules items sourceNested
          sourceNestedAccepted
        refine ⟨rootCallTargets rules items ++ sourceNested, sourceAccepted, ?_⟩
        rw [← outputEq]
        exact ListSubbag.append rootCovered nestedCovered
  · intro noHole fuel targets accepted
    cases fuel with
    | zero => simp [callsMany, callOperations] at accepted
    | succ fuel =>
        have targetsEq : targets = [] := by
          simpa [callsMany, callOperations] using accepted.symm
        subst targets
        exact ⟨[], by simp [callsMany, callOperations], .nil []⟩
  · intro sourceHead copiedHead sourceTail copiedTail headCopy tailCopy headIH tailIH
      noHole fuel targets accepted
    cases fuel with
    | zero => simp [callsMany, callOperations] at accepted
    | succ fuel =>
        change (match (callOperations fuel).calls rules [] copiedHead with
          | none => none
          | some headTargets =>
              match (callOperations fuel).callsMany rules [] copiedTail with
              | none => none
              | some tailTargets => some (headTargets ++ tailTargets)) =
            some targets at accepted
        cases headResult : (callOperations fuel).calls rules [] copiedHead with
        | none => simp [headResult] at accepted
        | some headTargets =>
            cases tailResult : (callOperations fuel).callsMany rules [] copiedTail with
            | none => simp [headResult, tailResult] at accepted
            | some tailTargets =>
                have targetsEq : headTargets ++ tailTargets = targets := by
                  simpa [headResult, tailResult] using accepted
                have headAccepted : calls fuel rules [] copiedHead = some headTargets := by
                  simpa [calls] using headResult
                have tailAccepted : callsMany fuel rules [] copiedTail = some tailTargets := by
                  simpa [callsMany] using tailResult
                have headNoHoles : NoHoleOccurrence (holes.map Prod.fst) sourceHead := by
                  intro atom occurs
                  exact noHole atom (.inList (by simp) occurs)
                have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list sourceTail) := by
                  intro atom occurs
                  cases occurs with
                  | inList member inner =>
                      exact noHole atom
                        (.inList (List.mem_cons_of_mem sourceHead member) inner)
                obtain ⟨sourceHeadTargets, sourceHeadAccepted, headCovered⟩ :=
                  headIH headNoHoles fuel headTargets headAccepted
                obtain ⟨sourceTailTargets, sourceTailAccepted, tailCovered⟩ :=
                  tailIH tailNoHoles fuel tailTargets tailAccepted
                have sourceAccepted : callsMany (fuel + 1) rules []
                    (sourceHead :: sourceTail) = some (sourceHeadTargets ++ sourceTailTargets) := by
                  have headResult : (callOperations fuel).calls rules [] sourceHead =
                      some sourceHeadTargets := by simpa [calls] using sourceHeadAccepted
                  have tailResult : (callOperations fuel).callsMany rules [] sourceTail =
                      some sourceTailTargets := by
                    simpa [callsMany] using sourceTailAccepted
                  simp only [callsMany, callOperations, headResult, tailResult]
                refine ⟨sourceHeadTargets ++ sourceTailTargets, sourceAccepted, ?_⟩
                rw [← targetsEq]
                exact ListSubbag.append headCovered tailCovered

/-- In the ordinary counter-neutral copy branch, the complete output call
    frontier is a subbag of the checked rule row's static children. The row
    position is recovered from the rule's membership in the full program. -/
theorem RootExpansionEvidence.checked_counterNeutral_output_frontier_subbag_staticChildren
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel parentFresh : Nat} {parentInput parentOutput : Tree}
    {parentFinal : Nat} (parent : RootExpansionEvidence rules (copyFuel + 1)
      parentFresh parentInput parentOutput parentFinal)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template)) :
    ∃ (index : Nat) (dependencies : List Nat),
      (∃ beforeRows afterRows,
        rules = beforeRows ++ (parent.origin, parent.rule) :: afterRows ∧
        index = beforeRows.length) ∧
      ListSubbag (MacroTermination.callsFrontier rules parentOutput)
        (staticChildren graph.edges index) := by
  obtain ⟨index, dependencies, rowPosition, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren parent.origin parent.rule (parent.holes.map Prod.fst)
      parent.template parent.member parsed
  have frontierEq := parent.checked_counterNeutral_output_frontier_eq_dependencies
    graph templateSafe parsed dependencyCheck
  refine ⟨index, dependencies, rowPosition, ?_⟩
  rw [frontierEq, childrenEq]
  exact ListSubbag.append_right dependencies
    (rootLiteralAtomTargets rules (parent.holes.map Prod.fst) parent.template)

theorem ListSubbag.append_suffix {α : Type} {small large suffix : List α}
    (contained : ListSubbag small large) : ListSubbag small (large ++ suffix) := by
  induction contained with
  | nil large => exact .nil (large ++ suffix)
  | skip head small large _ ih =>
      simpa [List.cons_append] using ListSubbag.skip head small (large ++ suffix) ih
  | keep head small large _ ih =>
      simpa [List.cons_append] using ListSubbag.keep head small (large ++ suffix) ih

theorem ListSubbag.append_prefix {α : Type} {small large : List α}
    (contained : ListSubbag small large) (pre : List α) :
    ListSubbag small (pre ++ large) := by
  induction pre with
  | nil => simpa using contained
  | cons head tail ih =>
      simpa [List.cons_append] using ListSubbag.skip head small (tail ++ large) ih

theorem RootExpansionEvidence.checked_shapePreserving_output_frontier_subbag_staticChildren
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel parentFresh : Nat} {parentInput parentOutput : Tree}
    {parentFinal : Nat} (parent : RootExpansionEvidence rules (copyFuel + 1)
      parentFresh parentInput parentOutput parentFinal)
    (shapeCopies : ShapePreservingTreeCopy parent.origin parent.holes []
      parent.template parentOutput)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template)) :
    ∃ (index : Nat) (dependencies : List Nat),
      (∃ beforeRows afterRows,
        rules = beforeRows ++ (parent.origin, parent.rule) :: afterRows ∧
        index = beforeRows.length) ∧
      ListSubbag (MacroTermination.callsFrontier rules parentOutput)
        (staticChildren graph.edges index) := by
  obtain ⟨index, dependencies, rowPosition, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren parent.origin parent.rule (parent.holes.map Prod.fst)
      parent.template parent.member parsed
  have noTemplateHoles : NoHoleOccurrence (parent.holes.map Prod.fst) parent.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence parent.origin parent.rule
      (parent.holes.map Prod.fst) parent.template parent.member parsed atom occurs holeMember
  have outputCopiesSubbag := shapeCopies.calls_subbag_of_noHoles noTemplateHoles
    (by intro sourceHead replacement renameFound arity; simp [lookup] at renameFound)
    (2 * treeNodeCount parentOutput) (MacroTermination.callsFrontier rules parentOutput)
    (MacroTermination.callsFrontier_spec rules parentOutput)
  obtain ⟨sourceTargets, sourceAccepted, outputSubbag⟩ := outputCopiesSubbag
  have sourceFrontierEq := MacroTermination.callsFrontier_eq_of_success rules parent.template
    (2 * treeNodeCount parentOutput) sourceTargets sourceAccepted
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (parent.holes.map Prod.fst) parent.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] parent.template = some dependencies := by
    calc
      calls graph.graphFuel rules [] parent.template =
          calls graph.graphFuel rules (parent.holes.map Prod.fst) parent.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateDependenciesEq := MacroTermination.callsFrontier_eq_of_success rules
    parent.template graph.graphFuel dependencies templateAccepted
  have outputSubbagDependencies :
      ListSubbag (MacroTermination.callsFrontier rules parentOutput) dependencies := by
    have targetsEq : sourceTargets = dependencies := sourceFrontierEq.symm.trans
      templateDependenciesEq
    rw [targetsEq] at outputSubbag
    exact outputSubbag
  refine ⟨index, dependencies, rowPosition, ?_⟩
  rw [childrenEq]
  exact ListSubbag.append_suffix outputSubbagDependencies

/-- Matching a particular arity selects an ordered subbag of the candidates
    for the same name at every arity. This is the bridge for calls assembled
    by putting a copied root atom into a surrounding list head. -/
theorem targetsOfSignature_subbag_targetsOfName (name : String) (arity : Nat)
    (rules : List (Nat × Tree)) :
    ∀ start, ListSubbag (targetsOfSignature name arity start rules)
      (targetsOfName name start rules) := by
  induction rules with
  | nil => intro start; exact .nil []
  | cons entry tail ih =>
      rcases entry with ⟨owner, rule⟩
      intro start
      by_cases signatureMatch : signature rule = some (name, arity)
      · have nameMatch : (signature rule).map Prod.fst = some name := by
          rw [signatureMatch]
          rfl
        simpa [targetsOfSignature, targetsOfName, signatureMatch, nameMatch] using
          (ListSubbag.keep start _ _ (ih (start + 1)))
      · by_cases nameMatch : (signature rule).map Prod.fst = some name
        · simpa [targetsOfSignature, targetsOfName, signatureMatch, nameMatch] using
            (ListSubbag.skip start _ _ (ih (start + 1)))
        · simpa [targetsOfSignature, targetsOfName, signatureMatch, nameMatch] using
            (ih (start + 1))

/-- A copied literal atom can become a call head when inserted by an
    enclosing syntax context. Every such arity-specific candidate is already
    in the checked row's latent root-atom children. -/
theorem CheckedMacroGraph.literal_atom_context_candidates_subbag
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (owner : Nat) (rule : Tree) (holes : List String) (template : Tree)
    (member : (owner, rule) ∈ rules)
    (parsed : parameters rule = some (holes, template))
    (head : Atom) (headNotHole : head.name ∉ holes)
    (templateShape : template = .atom head) (arity : Nat) :
    ∃ index, (∃ beforeRows afterRows,
      rules = beforeRows ++ (owner, rule) :: afterRows ∧ index = beforeRows.length) ∧
      ListSubbag (targetsOfSignature head.name arity 0 rules)
        (staticChildren graph.edges index) := by
  obtain ⟨index, dependencies, rowPosition, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren owner rule holes template member parsed
  refine ⟨index, rowPosition, ?_⟩
  rw [childrenEq, templateShape]
  simpa [rootLiteralAtomTargets, headNotHole] using
    (targetsOfSignature_subbag_targetsOfName head.name arity rules 0).append_prefix
      dependencies

/-- If a checked graph row's template is a literal root call, every possible
    rule index for that call appears as a subbag of the parent's static
    children. The call extractor emits the full candidate block first, and
    `graphRows` preserves that order in the row's edge block. -/
theorem literal_root_call_candidates_subbag_staticChildren
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (head : Atom)
    (arguments : List Tree) (dependencies : List Nat) (edges : List Edge)
    (parsed : parameters rule = some (holes, template))
    (templateShape : template = .list (.atom head :: arguments))
    (headNotHole : head.name ∉ holes)
    (dependencyCheck : calls graphFuel rules holes template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((owner, rule) :: tail) = some edges) :
    ListSubbag (targetsOfSignature head.name arguments.length 0 rules)
      (staticChildren edges index) := by
  cases graphFuel with
  | zero => simp [calls, callOperations] at dependencyCheck
  | succ fuel =>
      have dependencyAtCall : calls (fuel + 1) rules holes
          (.list (.atom head :: arguments)) = some dependencies := by
        simpa [templateShape] using dependencyCheck
      obtain ⟨nested, _nestedAccepted, blockEq⟩ :=
        MacroTermination.calls_direct_macro_frontier_block fuel rules holes head arguments
          dependencies headNotHole dependencyAtCall
      have childrenEq := graphRows_children_eq_dependencies (fuel + 1) rules
        index owner rule tail edges dependencies holes template parsed dependencyCheck graphAccepted
      have fullEq : staticChildren edges index =
          targetsOfSignature head.name arguments.length 0 rules ++ nested ++
            rootLiteralAtomTargets rules holes template := by
        rw [childrenEq, blockEq, List.append_assoc]
      rw [fullEq]
      simpa [List.append_assoc] using ListSubbag.append_right
        (targetsOfSignature head.name arguments.length 0 rules)
        (nested ++ rootLiteralAtomTargets rules holes template)

theorem ListSubbag.segment {α : Type} (before middle after : List α) :
    ListSubbag middle (before ++ middle ++ after) := by
  induction before with
  | nil =>
      exact ListSubbag.append_right middle after
  | cons head tail ih =>
      simpa [List.append_assoc] using
        (ListSubbag.skip head middle (tail ++ middle ++ after) ih)

/-- For any statically recognized call at any depth in a checked template,
    its full candidate block is contained in that rule's checked graph row.
    The interval comes from the executable extractor, while graphRows records
    the same extractor output as static children. -/
theorem static_call_candidate_block_subbag_staticChildren
    (graphFuel : Nat) (rules : List (Nat × Tree))
    (index owner : Nat) (rule : Tree) (tail : List (Nat × Tree))
    (holes : List String) (template : Tree) (target : Nat)
    (dependencies : List Nat) (edges : List Edge)
    (parsed : parameters rule = some (holes, template))
    (dependencyCheck : calls graphFuel rules holes template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((owner, rule) :: tail) = some edges)
    (staticCall : MacroTermination.StaticCall rules holes template target) :
    ∃ block, ListSubbag block (staticChildren edges index) ∧ target ∈ block := by
  obtain ⟨actualBlock, before, after, occurrence, occurrenceEq⟩ :=
    staticCall.candidateBlock_occurs graphFuel dependencies dependencyCheck
  have segment : ListSubbag actualBlock dependencies := by
    rw [occurrenceEq]
    exact ListSubbag.segment before actualBlock after
  have childrenEq := graphRows_children_eq_dependencies graphFuel rules
    index owner rule tail edges dependencies holes template parsed dependencyCheck graphAccepted
  have inChildren : ListSubbag actualBlock
      (dependencies ++ rootLiteralAtomTargets rules holes template) :=
    ListSubbag.append_suffix segment
  rw [← childrenEq] at inChildren
  exact ⟨actualBlock, inChildren,
    MacroTermination.StaticCallCandidateBlock.target_mem occurrence⟩

/-- A call in a recursively copied neutral subexpression is a checked child
    of its enclosing rule even when that subexpression was copied beneath
    lexical binders. The rename-collision premise prevents a generated binder
    name from introducing a false macro head. -/
theorem CounterNeutralTreeCopies.staticCall_graphRows_rank_edge
    {graphFuel : Nat} {rules : List (Nat × Tree)} {macros : List String}
    {copyOrigin index : Nat}
    {holes : Holes} {renames : Renames} {source copied template rule : Tree}
    {tail : List (Nat × Tree)} {target : Nat} {dependencies : List Nat}
    {edges : List Edge} {ranks : List Nat}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes renames source copied)
    (noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [])
    (copiedCall : StaticCall rules [] copied target)
    (sourceTemplate : TreeSubtree source template)
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((copyOrigin, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  have sourceCall : StaticCall rules (holes.map Prod.fst) source target :=
    copies.staticCall_lifts_avoiding_renamed noRenamedCandidates target copiedCall
  have templateCall : StaticCall rules (holes.map Prod.fst) template target :=
    sourceTemplate.liftStaticCall sourceCall
  have graphEdge := staticCall_template_graphRows_edge graphFuel rules index copyOrigin
    rule tail (holes.map Prod.fst) template target edges templateCall parsed
    dependencyCheck graphAccepted
  exact ⟨graphEdge, checkRanks_decreases ranksAccepted graphEdge⟩

/-- Apply the neutral-copy graph bridge directly to a certified root
    expansion. This covers every static call in its output subtree, including
    calls inherited through any number of holes, without requiring a later
    successful `RootExpansionEvidence` for each call. -/
theorem RootExpansionEvidence.counterNeutral_output_static_call_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal target index : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    (templateSafe : CounterNeutralTree (macroNames rules) parent.template)
    (outputCall : StaticCall rules [] parentOutput target)
    (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  have copies := parent.counterNeutral_template_copies templateSafe
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name ([] : Renames) = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    simp [lookup] at found
  exact copies.staticCall_graphRows_rank_edge noRenamedCandidates outputCall
    (.refl parent.template) parsed dependencyCheck graphAccepted ranksAccepted

/-- A real lambda-template copy exposes its body copy under the freshened
    parameter names. Any selected child call in that body can therefore be
    recovered at the source body and connected to the lambda rule's checked
    graph edge. This is the first dedicated-dispatch case wired into the
    general rename-aware copy theorem. -/
theorem RootExpansionEvidence.lambda_body_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {lambdaHead : Atom} {lambdaParams : List Tree} {result body : Tree}
    (templateShape : parent.template =
      .list [.atom lambdaHead, .list lambdaParams, result, body])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames rules).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name parent.holes).isNone = true)
    (originalNames : List String)
    (parameterNamesMatch : parameterNames lambdaParams = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (noRenamedCandidates : ∀ (copiedParameters : List Tree) (localNames : Renames)
      (next : Nat),
      (operations (macroNames rules) copyFuel).copyParameters parent.holes []
        parentFresh lambdaParams = some (copiedParameters, localNames, next) →
      ∀ (sourceHead replacement : Atom),
        lookup sourceHead.name localNames = some replacement → ∀ arity,
          targetsOfSignature replacement.name arity 0 rules = [])
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput
      childFresh)
    {childPath : List Nat}
    (childInputSite : TreeAtPath parentOutput (3 :: childPath) childInput)
    (index : Nat) (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  obtain ⟨copiedParameters, localNames, afterParameters, copiedBody,
      parametersCopied, bodyCopied, copiedShape⟩ :=
    MacroTermination.copyWithMacros_lambda_parts (macroNames rules) copyFuel
      parent.origin parentFresh parentFinal parent.holes [] lambdaHead lambdaParams result body
      parentOutput originalNames lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
      parametersDistinct (by simpa [templateShape] using parent.copied)
  have bodyAccepted : copyWithMacros (macroNames rules) copyFuel parent.origin parent.holes
      localNames afterParameters body = some (copiedBody, parentFinal) := by
    simpa [copyWithMacros] using bodyCopied
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) body bodySafe copyFuel parent.origin afterParameters parent.holes
    localNames copiedBody parentFinal bodyAccepted
  have renameSafe := noRenamedCandidates copiedParameters localNames afterParameters
    parametersCopied
  have copiedBodySite : TreeAtPath copiedBody childPath childInput := by
    rw [copiedShape] at childInputSite
    obtain ⟨bodyAtIndex, foundBody, inner⟩ :=
      TreeAtPath.list_cons_inv childInputSite
    have bodyEq : bodyAtIndex = copiedBody := by
      have foundBody' :
          ([.atom lambdaHead, .list copiedParameters, result, copiedBody] : List Tree).get?
            3 = some bodyAtIndex := by simpa using foundBody
      simp at foundBody'
      exact foundBody'.symm
    cases bodyEq
    exact inner
  obtain ⟨ruleName, arity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member childSignature
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have copiedCall : StaticCall rules [] copiedBody candidate :=
    copiedBodySite.liftStaticCall childCall
  have bodySite : TreeSubtree body parent.template := by
    rw [templateShape]
    exact TreeSubtree.child (TreeSubtree.refl body)
      (.listMember body [.atom lambdaHead, .list lambdaParams, result, body] (by simp))
  obtain ⟨graphEdge, rankDecrease⟩ :=
    bodyCopies.staticCall_graphRows_rank_edge (graphFuel := graphFuel)
      (rules := rules) (macros := macroNames rules) (copyOrigin := parent.origin)
      (index := index) (holes := parent.holes) (renames := localNames)
      (source := body) (copied := copiedBody) (template := parent.template)
      (rule := parent.rule) (tail := tail) (target := candidate)
      (dependencies := dependencies) (edges := edges) (ranks := ranks)
      renameSafe copiedCall bodySite parsed dependencyCheck graphAccepted ranksAccepted
  exact ⟨candidate, graphEdge, rankDecrease⟩

/-- Static calls in a copied lambda body are graph children even when the
    candidate does not successfully match at runtime. This is the call-site
    form needed to bound the entire output frontier, rather than only calls
    that happen to take the next C step. -/
theorem RootExpansionEvidence.lambda_body_static_call_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal target index : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {lambdaHead : Atom} {lambdaParams : List Tree} {result body callTree : Tree}
    (templateShape : parent.template =
      .list [.atom lambdaHead, .list lambdaParams, result, body])
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : (macroNames rules).contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name parent.holes).isNone = true)
    (originalNames : List String)
    (parameterNamesMatch : parameterNames lambdaParams = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (noRenamedCandidates : ∀ (copiedParameters : List Tree) (localNames : Renames)
      (next : Nat),
      (operations (macroNames rules) copyFuel).copyParameters parent.holes []
        parentFresh lambdaParams = some (copiedParameters, localNames, next) →
      ∀ (sourceHead replacement : Atom),
        lookup sourceHead.name localNames = some replacement → ∀ arity,
          targetsOfSignature replacement.name arity 0 rules = [])
    {callPath : List Nat}
    (callSite : TreeAtPath parentOutput (3 :: callPath) callTree)
    (call : StaticCall rules [] callTree target)
    (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  obtain ⟨copiedParameters, localNames, afterParameters, copiedBody,
      parametersCopied, bodyCopied, copiedShape⟩ :=
    MacroTermination.copyWithMacros_lambda_parts (macroNames rules) copyFuel
      parent.origin parentFresh parentFinal parent.holes [] lambdaHead lambdaParams result body
      parentOutput originalNames lambdaForm lambdaNotMacro lambdaNotHole parameterNamesMatch
      parametersDistinct (by simpa [templateShape] using parent.copied)
  have bodyAccepted : copyWithMacros (macroNames rules) copyFuel parent.origin parent.holes
      localNames afterParameters body = some (copiedBody, parentFinal) := by
    simpa [copyWithMacros] using bodyCopied
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) body bodySafe copyFuel parent.origin afterParameters parent.holes
    localNames copiedBody parentFinal bodyAccepted
  have renameSafe := noRenamedCandidates copiedParameters localNames afterParameters
    parametersCopied
  have copiedBodySite : TreeAtPath copiedBody callPath callTree := by
    rw [copiedShape] at callSite
    obtain ⟨bodyAtIndex, foundBody, inner⟩ := TreeAtPath.list_cons_inv callSite
    have bodyEq : bodyAtIndex = copiedBody := by
      have foundBody' :
          ([.atom lambdaHead, .list copiedParameters, result, copiedBody] : List Tree).get?
            3 = some bodyAtIndex := by simpa using foundBody
      simp at foundBody'
      exact foundBody'.symm
    cases bodyEq
    exact inner
  have copiedCall : StaticCall rules [] copiedBody target :=
    copiedBodySite.liftStaticCall call
  have bodySite : TreeSubtree body parent.template := by
    rw [templateShape]
    exact TreeSubtree.child (TreeSubtree.refl body)
      (.listMember body [.atom lambdaHead, .list lambdaParams, result, body] (by simp))
  exact bodyCopies.staticCall_graphRows_rank_edge
    (graphFuel := graphFuel) (rules := rules) (macros := macroNames rules)
    (copyOrigin := parent.origin) (index := index) (holes := parent.holes)
    (renames := localNames) (source := body) (copied := copiedBody)
    (template := parent.template) (rule := parent.rule) (tail := tail)
    (target := target) (dependencies := dependencies) (edges := edges) (ranks := ranks)
    renameSafe copiedCall bodySite parsed dependencyCheck graphAccepted ranksAccepted

/-- The corresponding let-template result. The binding scan extends the
    rename environment before the body copy; its successful decomposition
    supplies the exact environment needed by the rename-aware call recovery. -/
theorem RootExpansionEvidence.let_body_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (copyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (copyFuel + 1) parentFresh parentInput
      parentOutput parentFinal)
    {letHead : Atom} {letBindings : List Tree} {body : Tree}
    (templateShape : parent.template =
      .list [.atom letHead, .list letBindings, body])
    (letForm : letHead.name = "let")
    (letNotMacro : (macroNames rules).contains letHead.name = false)
    (letNotHole : (lookup letHead.name parent.holes).isNone = true)
    (originalNames : List String)
    (bindingNamesMatch : bindingNames letBindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (noRenamedCandidates : ∀ (copiedBindings : List Tree) (localNames : Renames)
      (afterBindings : Nat),
      copyBindingsWithMacros (macroNames rules) copyFuel parent.origin parent.holes [] []
        parentFresh letBindings = some (copiedBindings, localNames, afterBindings) →
      ∀ (sourceHead replacement : Atom),
        lookup sourceHead.name localNames = some replacement → ∀ arity,
          targetsOfSignature replacement.name arity 0 rules = [])
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules copyFuel parentFinal childInput childOutput
      childFresh)
    {childPath : List Nat}
    (childInputSite : TreeAtPath parentOutput (2 :: childPath) childInput)
    (index : Nat) (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  have letNotHole' : lookup letHead.name parent.holes = none := by
    cases found : lookup letHead.name parent.holes with
    | none => rfl
    | some argument => simp [found] at letNotHole
  obtain ⟨copiedBindings, localNames, afterBindings, copiedBody,
      bindingsCopied, bodyCopied, copiedShape⟩ :=
    CMacroCopy.copyWithMacros_let_decomposition (macroNames rules) copyFuel parent.origin
      parent.holes [] parentFresh parentFinal letHead letBindings body parentOutput originalNames
      letForm letNotMacro letNotHole' bindingNamesMatch bindingsDistinct
      (by simpa [templateShape] using parent.copied)
  have bodyAccepted : copyWithMacros (macroNames rules) copyFuel parent.origin parent.holes
      localNames afterBindings body = some (copiedBody, parentFinal) := by
    simpa [copyWithMacros] using bodyCopied
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) body bodySafe copyFuel parent.origin afterBindings parent.holes
    localNames copiedBody parentFinal bodyAccepted
  have renameSafe := noRenamedCandidates copiedBindings localNames afterBindings bindingsCopied
  have copiedBodySite : TreeAtPath copiedBody childPath childInput := by
    rw [copiedShape] at childInputSite
    obtain ⟨bodyAtIndex, foundBody, inner⟩ :=
      TreeAtPath.list_cons_inv childInputSite
    have bodyEq : bodyAtIndex = copiedBody := by
      have foundBody' :
          ([.atom letHead, .list copiedBindings, copiedBody] : List Tree).get? 2 =
            some bodyAtIndex := by simpa using foundBody
      simp at foundBody'
      exact foundBody'.symm
    cases bodyEq
    exact inner
  obtain ⟨ruleName, arity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member childSignature
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have copiedCall : StaticCall rules [] copiedBody candidate :=
    copiedBodySite.liftStaticCall childCall
  have bodySite : TreeSubtree body parent.template := by
    rw [templateShape]
    exact TreeSubtree.child (TreeSubtree.refl body)
      (.listMember body [.atom letHead, .list letBindings, body] (by simp))
  obtain ⟨graphEdge, rankDecrease⟩ :=
    bodyCopies.staticCall_graphRows_rank_edge (graphFuel := graphFuel)
      (rules := rules) (macros := macroNames rules) (copyOrigin := parent.origin)
      (index := index) (holes := parent.holes) (renames := localNames)
      (source := body) (copied := copiedBody) (template := parent.template)
      (rule := parent.rule) (tail := tail) (target := candidate)
      (dependencies := dependencies) (edges := edges) (ranks := ranks)
      renameSafe copiedCall bodySite parsed dependencyCheck graphAccepted ranksAccepted
  exact ⟨candidate, graphEdge, rankDecrease⟩

/-- A default-case body in a successful match-template copy is tied to its
    source case body, then to the enclosing match template. This covers
    arbitrary nested neutral body syntax and preserves the exact copied case
    path when the selected child step occurs inside that case. -/
theorem RootExpansionEvidence.match_default_body_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (bodyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (bodyFuel + 2) parentFresh parentInput
      parentOutput parentFinal)
    {matchHead : Atom} {scrutineeItems : List Tree} {body : Tree}
    (templateShape : parent.template =
      .list [.atom matchHead, .list scrutineeItems, .list [.list [], body]])
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames rules).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name parent.holes).isNone = true)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules (bodyFuel + 1) parentFinal childInput childOutput
      childFresh)
    {childPath : List Nat}
    (childInputSite : TreeAtPath parentOutput (2 :: 1 :: childPath) childInput)
    (index : Nat) (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopied, casesCopied,
      copiedShape⟩ := MacroTermination.copyWithMacros_match_default_parts
    (macroNames rules) (bodyFuel + 1) parent.origin parentFresh parentFinal parent.holes []
    matchHead scrutineeItems (.list [.list [], body]) parentOutput matchForm matchNotMacro
    matchNotHole (by simpa [templateShape] using parent.copied)
  have casesAccepted : copyCasesWithMacros (macroNames rules) (bodyFuel + 1) parent.origin
      parent.holes [] afterScrutinee [.list [.list [], body]] = some (copiedCases, parentFinal) := by
    simpa [copyCasesWithMacros] using casesCopied
  obtain ⟨copiedBody, afterBody, copiedTail, bodyCopied, tailCopied, casesShape⟩ :=
    MacroTermination.copyCasesWithMacros_default_parts (macroNames rules) bodyFuel
      parent.origin afterScrutinee parentFinal parent.holes [] body [] copiedCases casesAccepted
  have bodyAccepted : copyWithMacros (macroNames rules) bodyFuel parent.origin parent.holes
      [] afterScrutinee body = some (copiedBody, afterBody) := by
    simpa [copyWithMacros] using bodyCopied
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) body bodySafe bodyFuel parent.origin afterScrutinee parent.holes []
    copiedBody afterBody bodyAccepted
  have copiedBodySite : TreeAtPath copiedBody childPath childInput := by
    rw [copiedShape] at childInputSite
    obtain ⟨caseRow, foundRow, rowSite⟩ :=
      TreeAtPath.list_cons_inv childInputSite
    have rowEq : caseRow = .list [.list [], copiedBody] := by
      have foundRow' : copiedCases.get? 0 = some caseRow := by simpa using foundRow
      rw [casesShape] at foundRow'
      simp at foundRow'
      exact foundRow'.symm
    subst caseRow
    obtain ⟨bodyTree, foundBody, inner⟩ := TreeAtPath.list_cons_inv rowSite
    have bodyEq : bodyTree = copiedBody := by
      have foundBody' : ([.list [], copiedBody] : List Tree).get? 1 = some bodyTree := by
        simpa using foundBody
      simp at foundBody'
      exact foundBody'.symm
    cases bodyEq
    exact inner
  obtain ⟨ruleName, arity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member childSignature
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have copiedCall : StaticCall rules [] copiedBody candidate :=
    copiedBodySite.liftStaticCall childCall
  have bodySite : TreeSubtree body parent.template := by
    rw [templateShape]
    have bodyInCase : TreeSubtree body (.list [.list [], body]) :=
      .child (TreeSubtree.refl body) (.listMember body [.list [], body] (by simp))
    have caseInTemplate :
        TreeSubtree (.list [.list [], body])
          (.list [.atom matchHead, .list scrutineeItems, .list [.list [], body]]) :=
      .child (TreeSubtree.refl (.list [.list [], body]))
        (.listMember (.list [.list [], body])
          [.atom matchHead, .list scrutineeItems, .list [.list [], body]] (by simp))
    exact bodyInCase.trans caseInTemplate
  obtain ⟨graphEdge, rankDecrease⟩ :=
    bodyCopies.staticCall_graphRows_rank_edge (graphFuel := graphFuel)
      (rules := rules) (macros := macroNames rules) (copyOrigin := parent.origin)
      (index := index) (holes := parent.holes) (renames := [])
      (source := body) (copied := copiedBody) (template := parent.template)
      (rule := parent.rule) (tail := tail) (target := candidate)
      (dependencies := dependencies) (edges := edges) (ranks := ranks)
      (by intro sourceHead replacement found arity; simp [lookup] at found)
      copiedCall bodySite parsed dependencyCheck graphAccepted ranksAccepted
  exact ⟨candidate, graphEdge, rankDecrease⟩

/-- The pattern-case match branch follows the same checked-edge route while
    carrying the freshly renamed pattern binders into the case body. The case
    row's exact copied position is used so equal or repeated case rows are
    kept distinct. -/
theorem RootExpansionEvidence.match_pattern_body_child_rank_edge
    (graphFuel : Nat) (rules : List (Nat × Tree)) (bodyFuel parentFresh : Nat)
    {parentInput parentOutput : Tree} {parentFinal : Nat}
    (parent : RootExpansionEvidence rules (bodyFuel + 2) parentFresh parentInput
      parentOutput parentFinal)
    {matchHead : Atom} {scrutinee : Tree} {constructor : Tree}
    {patternParameters : List Tree} {body : Tree}
    (templateShape : parent.template =
      .list [.atom matchHead, scrutinee,
        .list [.list (constructor :: patternParameters), body]])
    (matchForm : matchHead.name = "match")
    (matchNotMacro : (macroNames rules).contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name parent.holes).isNone = true)
    (originalNames : List String)
    (patternNamesMatch : patternNames patternParameters = some originalNames)
    (patternNamesDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (noRenamedCandidates : ∀ (copiedParameters : List Tree) (localNames : Renames)
      (afterPattern patternFresh : Nat),
      (operations (macroNames rules) bodyFuel).copyPattern parent.holes []
        patternFresh patternParameters = some (copiedParameters, localNames, afterPattern) →
      ∀ (sourceHead replacement : Atom),
        lookup sourceHead.name localNames = some replacement → ∀ arity,
          targetsOfSignature replacement.name arity 0 rules = [])
    {childInput childOutput : Tree} {childFresh : Nat}
    (child : RootExpansionEvidence rules (bodyFuel + 1) parentFinal childInput childOutput
      childFresh)
    {childPath : List Nat}
    (childInputSite : TreeAtPath parentOutput (2 :: 1 :: childPath) childInput)
    (index : Nat) (tail : List (Nat × Tree)) (dependencies : List Nat)
    (edges : List Edge) (ranks : List Nat)
    (parsed : parameters parent.rule =
      some (parent.holes.map Prod.fst, parent.template))
    (dependencyCheck : calls graphFuel rules (parent.holes.map Prod.fst)
      parent.template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((parent.origin, parent.rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate, (candidate, index) ∈ edges ∧
      rank ranks candidate < rank ranks index := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeCopied, casesCopied,
      copiedShape⟩ := MacroTermination.copyWithMacros_match_tree_default_parts
    (macroNames rules) (bodyFuel + 1) parent.origin parentFresh parentFinal parent.holes []
    matchHead scrutinee (.list [.list (constructor :: patternParameters), body]) parentOutput
    matchForm matchNotMacro matchNotHole (by simpa [templateShape] using parent.copied)
  have casesAccepted : copyCasesWithMacros (macroNames rules) (bodyFuel + 1) parent.origin
      parent.holes [] afterScrutinee
      [.list [.list (constructor :: patternParameters), body]] = some (copiedCases, parentFinal) := by
    simpa [copyCasesWithMacros] using casesCopied
  obtain ⟨copiedParameters, localNames, afterPattern, copiedBody, afterBody,
      copiedTail, patternCopied, bodyCopied, tailCopied, casesShape⟩ :=
    MacroTermination.copyCasesWithMacros_pattern_parts (macroNames rules) bodyFuel
      parent.origin afterScrutinee parentFinal parent.holes [] constructor patternParameters
      body [] copiedCases originalNames patternNamesMatch patternNamesDistinct casesAccepted
  have bodyAccepted : copyWithMacros (macroNames rules) bodyFuel parent.origin parent.holes
      localNames afterPattern body = some (copiedBody, afterBody) := by
    simpa [copyWithMacros] using bodyCopied
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) body bodySafe bodyFuel parent.origin afterPattern parent.holes
    localNames copiedBody afterBody bodyAccepted
  have renameSafe := noRenamedCandidates copiedParameters localNames afterPattern
    afterScrutinee patternCopied
  have copiedBodySite : TreeAtPath copiedBody childPath childInput := by
    rw [copiedShape] at childInputSite
    obtain ⟨caseRow, foundRow, rowSite⟩ := TreeAtPath.list_cons_inv childInputSite
    have rowEq : caseRow = .list [.list (constructor :: copiedParameters), copiedBody] := by
      have foundRow' : copiedCases.get? 0 = some caseRow := by simpa using foundRow
      rw [casesShape] at foundRow'
      simp at foundRow'
      exact foundRow'.symm
    subst caseRow
    obtain ⟨bodyTree, foundBody, inner⟩ := TreeAtPath.list_cons_inv rowSite
    have bodyEq : bodyTree = copiedBody := by
      have foundBody' :
          ([.list (constructor :: copiedParameters), copiedBody] : List Tree).get? 1 =
            some bodyTree := by simpa using foundBody
      simp at foundBody'
      exact foundBody'.symm
    cases bodyEq
    exact inner
  obtain ⟨ruleName, arity, childHead, childArguments, childSignature,
      childInputShape, childNameMatch, childArityMatch⟩ :=
    successful_match_has_signature child.rule childInput child.holes child.template child.matched
  obtain ⟨candidate, candidateFound⟩ := findRule_of_member_signature ruleName arity 0 rules
    child.origin child.rule child.member childSignature
  have candidateSignature := findRule_mem_targetsOfSignature ruleName arity 0 rules
    candidate candidateFound
  have childCall : StaticCall rules [] childInput candidate := by
    rw [childInputShape]
    apply StaticCall.direct
    · simp
    · simpa [childNameMatch, childArityMatch] using candidateSignature
  have copiedCall : StaticCall rules [] copiedBody candidate :=
    copiedBodySite.liftStaticCall childCall
  have bodySite : TreeSubtree body parent.template := by
    rw [templateShape]
    have bodyInCase :
        TreeSubtree body (.list [.list (constructor :: patternParameters), body]) :=
      .child (TreeSubtree.refl body)
        (.listMember body [.list (constructor :: patternParameters), body] (by simp))
    have caseInTemplate :
        TreeSubtree (.list [.list (constructor :: patternParameters), body])
          (.list [.atom matchHead, scrutinee,
            .list [.list (constructor :: patternParameters), body]]) :=
      .child (TreeSubtree.refl (.list [.list (constructor :: patternParameters), body]))
        (.listMember (.list [.list (constructor :: patternParameters), body])
          [.atom matchHead, scrutinee,
            .list [.list (constructor :: patternParameters), body]] (by simp))
    exact bodyInCase.trans caseInTemplate
  obtain ⟨graphEdge, rankDecrease⟩ :=
    bodyCopies.staticCall_graphRows_rank_edge (graphFuel := graphFuel)
      (rules := rules) (macros := macroNames rules) (copyOrigin := parent.origin)
      (index := index) (holes := parent.holes) (renames := localNames)
      (source := body) (copied := copiedBody) (template := parent.template)
      (rule := parent.rule) (tail := tail) (target := candidate)
      (dependencies := dependencies) (edges := edges) (ranks := ranks)
      renameSafe copiedCall bodySite parsed dependencyCheck graphAccepted ranksAccepted
  exact ⟨candidate, graphEdge, rankDecrease⟩

theorem natSum_append (left right : List Nat) :
    natSum (left ++ right) = natSum left + natSum right := by
  induction left with
  | nil => simp [natSum]
  | cons head tail ih => simp [natSum, ih, Nat.add_assoc]

def frontierWeight (edges : List Edge) (ranks : List Nat)
    (frontier : List Nat) : Nat :=
  natSum (frontier.map (rankWeight edges ranks))

theorem frontierWeight_append (edges : List Edge) (ranks : List Nat)
    (left right : List Nat) :
    frontierWeight edges ranks (left ++ right) =
      frontierWeight edges ranks left + frontierWeight edges ranks right := by
  simp [frontierWeight, List.map_append, natSum_append]

theorem natSum_map_le_of_subbag {α : Type} (small large : List α)
    (weight : α → Nat) (contained : ListSubbag small large) :
    natSum (small.map weight) ≤ natSum (large.map weight) := by
  induction contained with
  | nil large => simp [natSum]
  | skip head small large contained ih =>
      simp [natSum] at ih ⊢
      omega
  | keep head small large contained ih =>
      simp [natSum] at ih ⊢
      omega

inductive FrontierExpansion (edges : List Edge) : List Nat → List Nat → Prop where
  | replace (pre suffix : List Nat) (parent : Nat) (children : List Nat)
      (covered : ListSubbag children (staticChildren edges parent)) :
      FrontierExpansion edges (pre ++ parent :: suffix)
        (pre ++ children ++ suffix)

/-- Lexicographic order on finite rank histograms. Profiles always have a
    fixed length, so this order is well founded even when one call is replaced
    by an arbitrarily large finite set of lower-ranked calls. -/
inductive RankLex : List Nat → List Nat → Prop where
  | head {lower upper lowerTail upperTail} :
      lower < upper → lowerTail.length = upperTail.length →
      RankLex (lower :: lowerTail) (upper :: upperTail)
  | tail {head left right} :
      RankLex left right → RankLex (head :: left) (head :: right)

theorem RankLex.length_eq {left right : List Nat}
    (relation : RankLex left right) : left.length = right.length := by
  induction relation with
  | head _ tailLengths => simp [tailLengths]
  | tail _ ih => simp [ih]

theorem RankLex.acc_of_length (length : Nat) :
    ∀ profile, profile.length = length → Acc RankLex profile := by
  induction length with
  | zero =>
      intro profile profileLength
      cases profile with
      | nil =>
          apply Acc.intro
          intro smaller relation
          cases smaller with
          | nil => cases relation
          | cons head tail => cases relation
      | cons head tail => simp at profileLength
  | succ length ih =>
      intro profile profileLength
      cases profile with
      | nil => simp at profileLength
      | cons head tail =>
          have tailLength : tail.length = length := by simpa using profileLength
          let P : Nat → Prop := fun first =>
            ∀ rest, rest.length = length → Acc RankLex (first :: rest)
          have allHeads : ∀ first, P first := by
            intro first
            refine Nat.lt_wfRel.wf.induction (C := P) first ?_
            intro first smallerHeads rest restLength
            have prependAcc : ∀ {tail : List Nat}, tail.length = length →
                Acc RankLex tail → Acc RankLex (first :: tail) := by
              intro tail tailLength' tailAcc
              exact Acc.rec
                (motive := fun tail _ => tail.length = length →
                  Acc RankLex (first :: tail))
                (fun tail _ smallerAcc tailLength' => by
                  apply Acc.intro
                  intro smaller relation
                  cases smaller with
                  | nil => cases relation
                  | cons smallerHead smallerTail =>
                      cases relation with
                      | head headDecreases tailLengths =>
                          exact smallerHeads smallerHead headDecreases smallerTail
                            (by simpa [tailLength'] using tailLengths)
                      | tail tailDecreases =>
                          exact smallerAcc smallerTail tailDecreases (by
                            calc
                              smallerTail.length = tail.length :=
                                RankLex.length_eq tailDecreases
                              _ = length := tailLength')
                ) tailAcc tailLength'
            apply Acc.intro
            intro smaller relation
            cases smaller with
            | nil => cases relation
            | cons smallerHead smallerTail =>
                cases relation with
                | head headDecreases tailLengths =>
                    exact smallerHeads smallerHead headDecreases smallerTail
                      (by simpa [restLength] using tailLengths)
                | tail tailDecreases =>
                    have smallerLength : smallerTail.length = length := by
                      calc
                        smallerTail.length = rest.length := RankLex.length_eq tailDecreases
                        _ = length := restLength
                    exact prependAcc smallerLength (ih smallerTail smallerLength)
          exact allHeads head tail tailLength

def rankCount (ranks frontier : List Nat) (value : Nat) : Nat :=
  (frontier.filter fun node => decide (rank ranks node = value)).length

def rankProfileFrom (ranks frontier : List Nat) : Nat → List Nat
  | 0 => [rankCount ranks frontier 0]
  | bound + 1 => rankCount ranks frontier (bound + 1) ::
      rankProfileFrom ranks frontier bound

def rankProfile (bound : Nat) (ranks frontier : List Nat) : List Nat :=
  rankProfileFrom ranks frontier bound

theorem rankProfile_length (bound : Nat) (ranks frontier : List Nat) :
    (rankProfile bound ranks frontier).length = bound + 1 := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
      change (rankProfileFrom ranks frontier (bound + 1)).length = bound + 1 + 1
      simp only [rankProfileFrom, List.length_cons]
      simpa [rankProfile] using ih

theorem rankCount_append (ranks left right : List Nat) (value : Nat) :
    rankCount ranks (left ++ right) value =
      rankCount ranks left value + rankCount ranks right value := by
  simp [rankCount, filter_append_local, List.length_append]

theorem rankCount_cons (ranks : List Nat) (head : Nat) (tail : List Nat)
    (value : Nat) :
    rankCount ranks (head :: tail) value =
      (if rank ranks head = value then 1 else 0) + rankCount ranks tail value := by
  by_cases same : rank ranks head = value <;> simp [rankCount, same]
  <;> omega

theorem rankCount_children_eq_zero_of_lower
    (ranks : List Nat) (parent value : Nat) (children : List Nat)
    (childrenLower : ∀ child, child ∈ children → rank ranks child < rank ranks parent)
    (valueGeParent : rank ranks parent ≤ value) :
    rankCount ranks children value = 0 := by
  unfold rankCount
  have noneKept : children.filter (fun child => decide (rank ranks child = value)) = [] := by
    apply filter_nil_of_false
    intro child member
    have childLower := childrenLower child member
    have unequal : rank ranks child ≠ value := by omega
    simp [unequal]
  rw [noneKept]
  rfl

theorem rankProfile_replace_lower_lex
    (bound parent : Nat) (ranks pre suffix children : List Nat)
    (parentBound : rank ranks parent ≤ bound)
    (childrenLower : ∀ child, child ∈ children → rank ranks child < rank ranks parent) :
    RankLex
      (rankProfile bound ranks (pre ++ children ++ suffix))
      (rankProfile bound ranks (pre ++ parent :: suffix)) := by
  induction bound generalizing parent with
  | zero =>
      have parentRankZero : rank ranks parent = 0 := by omega
      have childCounts : rankCount ranks children 0 = 0 :=
        rankCount_children_eq_zero_of_lower ranks parent 0 children childrenLower (by omega)
      have beforeCount : rankCount ranks (pre ++ parent :: suffix) 0 =
          rankCount ranks pre 0 + 1 + rankCount ranks suffix 0 := by
        rw [rankCount_append, rankCount_cons]
        simp [parentRankZero]
        omega
      have afterCount : rankCount ranks (pre ++ children ++ suffix) 0 =
          rankCount ranks pre 0 + rankCount ranks suffix 0 := by
        rw [rankCount_append, rankCount_append, childCounts]
        omega
      change RankLex [rankCount ranks (pre ++ children ++ suffix) 0]
        [rankCount ranks (pre ++ parent :: suffix) 0]
      rw [beforeCount, afterCount]
      exact RankLex.head (by omega) (by rfl)
  | succ bound ih =>
      by_cases atTop : rank ranks parent = bound + 1
      · have childrenTop : rankCount ranks children (bound + 1) = 0 :=
          rankCount_children_eq_zero_of_lower ranks parent (bound + 1) children childrenLower
            (by omega)
        have beforeTop : rankCount ranks (pre ++ parent :: suffix) (bound + 1) =
            rankCount ranks pre (bound + 1) + 1 + rankCount ranks suffix (bound + 1) := by
          rw [rankCount_append, rankCount_cons]
          simp [atTop]
          omega
        have afterTop : rankCount ranks (pre ++ children ++ suffix) (bound + 1) =
            rankCount ranks pre (bound + 1) + rankCount ranks suffix (bound + 1) := by
          rw [rankCount_append, rankCount_append, childrenTop]
          omega
        change RankLex
          (rankCount ranks (pre ++ children ++ suffix) (bound + 1) ::
            rankProfileFrom ranks (pre ++ children ++ suffix) bound)
          (rankCount ranks (pre ++ parent :: suffix) (bound + 1) ::
            rankProfileFrom ranks (pre ++ parent :: suffix) bound)
        rw [beforeTop, afterTop]
        apply RankLex.head (by omega)
        have afterLength := rankProfile_length bound ranks (pre ++ children ++ suffix)
        have beforeLength := rankProfile_length bound ranks (pre ++ parent :: suffix)
        simpa [rankProfile] using afterLength.trans beforeLength.symm
      · have parentBelow : rank ranks parent ≤ bound := by omega
        have topNotParent : rank ranks parent ≠ bound + 1 := atTop
        have childrenTop : rankCount ranks children (bound + 1) = 0 :=
          rankCount_children_eq_zero_of_lower ranks parent (bound + 1) children childrenLower
            (by omega)
        have beforeTop : rankCount ranks (pre ++ parent :: suffix) (bound + 1) =
            rankCount ranks pre (bound + 1) + rankCount ranks suffix (bound + 1) := by
          rw [rankCount_append, rankCount_cons]
          simp [topNotParent]
        have afterTop : rankCount ranks (pre ++ children ++ suffix) (bound + 1) =
            rankCount ranks pre (bound + 1) + rankCount ranks suffix (bound + 1) := by
          rw [rankCount_append, rankCount_append, childrenTop]
          omega
        change RankLex
          (rankCount ranks (pre ++ children ++ suffix) (bound + 1) ::
            rankProfileFrom ranks (pre ++ children ++ suffix) bound)
          (rankCount ranks (pre ++ parent :: suffix) (bound + 1) ::
            rankProfileFrom ranks (pre ++ parent :: suffix) bound)
        rw [beforeTop, afterTop]
        apply RankLex.tail
        exact ih parent parentBelow childrenLower

/-- Replacing a whole candidate block by any finite number of lower-ranked
    calls decreases the rank profile. The block may contain alternative rule
    indices with ranks above the rule actually selected; those alternatives
    disappear with the same syntax occurrence. No multiplicity bound on the
    copied children is needed. -/
theorem rankProfile_replace_block_lower_lex
    (bound parent : Nat) (ranks pre block suffix children : List Nat)
    (parentBound : rank ranks parent ≤ bound)
    (parentMember : parent ∈ block)
    (childrenLower : ∀ child, child ∈ children → rank ranks child < rank ranks parent) :
    RankLex
      (rankProfile bound ranks (pre ++ children ++ suffix))
      (rankProfile bound ranks (pre ++ block ++ suffix)) := by
  induction bound generalizing parent with
  | zero =>
      have parentRankZero : rank ranks parent = 0 := by omega
      have childCounts : rankCount ranks children 0 = 0 :=
        rankCount_children_eq_zero_of_lower ranks parent 0 children childrenLower (by omega)
      have blockPositive : 0 < rankCount ranks block 0 := by
        unfold rankCount
        have selected : parent ∈ block.filter (fun node => decide (rank ranks node = 0)) :=
          List.mem_filter.mpr ⟨parentMember, by simp [parentRankZero]⟩
        cases filtered : block.filter (fun node => decide (rank ranks node = 0)) with
        | nil => simp [filtered] at selected
        | cons head tail => simp [filtered]
      have beforeCount : rankCount ranks (pre ++ block ++ suffix) 0 =
          rankCount ranks pre 0 + rankCount ranks block 0 + rankCount ranks suffix 0 := by
        rw [rankCount_append, rankCount_append]
      have afterCount : rankCount ranks (pre ++ children ++ suffix) 0 =
          rankCount ranks pre 0 + rankCount ranks children 0 + rankCount ranks suffix 0 := by
        rw [rankCount_append, rankCount_append]
      change RankLex [rankCount ranks (pre ++ children ++ suffix) 0]
        [rankCount ranks (pre ++ block ++ suffix) 0]
      rw [beforeCount, afterCount, childCounts]
      exact RankLex.head (by omega) (by rfl)
  | succ bound ih =>
      have childrenTop : rankCount ranks children (bound + 1) = 0 :=
        rankCount_children_eq_zero_of_lower ranks parent (bound + 1) children childrenLower
          (by omega)
      have blockTop := Nat.eq_zero_or_pos (rankCount ranks block (bound + 1))
      have beforeTop : rankCount ranks (pre ++ block ++ suffix) (bound + 1) =
          rankCount ranks pre (bound + 1) + rankCount ranks block (bound + 1) +
            rankCount ranks suffix (bound + 1) := by
        rw [rankCount_append, rankCount_append]
      have afterTop : rankCount ranks (pre ++ children ++ suffix) (bound + 1) =
          rankCount ranks pre (bound + 1) + rankCount ranks children (bound + 1) +
            rankCount ranks suffix (bound + 1) := by
        rw [rankCount_append, rankCount_append]
      change RankLex
        (rankCount ranks (pre ++ children ++ suffix) (bound + 1) ::
          rankProfileFrom ranks (pre ++ children ++ suffix) bound)
        (rankCount ranks (pre ++ block ++ suffix) (bound + 1) ::
          rankProfileFrom ranks (pre ++ block ++ suffix) bound)
      rw [beforeTop, afterTop, childrenTop]
      rcases blockTop with noTop | positiveTop
      · have topEq : rankCount ranks pre (bound + 1) + 0 +
            rankCount ranks suffix (bound + 1) =
          rankCount ranks pre (bound + 1) + rankCount ranks block (bound + 1) +
            rankCount ranks suffix (bound + 1) := by omega
        have parentNotTop : rank ranks parent ≠ bound + 1 := by
          intro parentAtTop
          have parentFiltered : parent ∈
              block.filter (fun node => decide (rank ranks node = bound + 1)) :=
            List.mem_filter.mpr ⟨parentMember, by simp [parentAtTop]⟩
          have filterEmpty : block.filter
              (fun node => decide (rank ranks node = bound + 1)) = [] := by
            unfold rankCount at noTop
            have lengthZero :
                (block.filter (fun node => decide (rank ranks node = bound + 1))).length = 0 :=
              noTop
            cases filtered : block.filter
                (fun node => decide (rank ranks node = bound + 1)) with
            | nil => rfl
            | cons head tail => simp [filtered] at lengthZero
          rw [filterEmpty] at parentFiltered
          simp at parentFiltered
        have parentBelow : rank ranks parent ≤ bound := by omega
        rw [topEq]
        apply RankLex.tail
        exact ih parent parentBelow parentMember childrenLower
      · apply RankLex.head
        · omega
        · have afterLength := rankProfile_length bound ranks (pre ++ children ++ suffix)
          have beforeLength := rankProfile_length bound ranks (pre ++ block ++ suffix)
          simpa [rankProfile] using afterLength.trans beforeLength.symm

inductive RankFrontierBlockStep (bound : Nat) (ranks : List Nat) :
    List Nat → List Nat → Prop where
  | replace (pre suffix : List Nat) (parent : Nat) (alternatives children : List Nat)
      (parentBound : rank ranks parent ≤ bound)
      (parentMember : parent ∈ alternatives)
      (childrenLower : ∀ child, child ∈ children → rank ranks child < rank ranks parent) :
      RankFrontierBlockStep bound ranks (pre ++ alternatives ++ suffix)
        (pre ++ children ++ suffix)

theorem RankFrontierBlockStep.profile_decreases {bound : Nat} {ranks : List Nat}
    {before after : List Nat} (step : RankFrontierBlockStep bound ranks before after) :
    RankLex (rankProfile bound ranks after) (rankProfile bound ranks before) := by
  cases step with
  | replace pre suffix parent alternatives children parentBound parentMember childrenLower =>
      exact rankProfile_replace_block_lower_lex bound parent ranks pre alternatives suffix
        children parentBound parentMember childrenLower

inductive RankFrontierStep (bound : Nat) (ranks : List Nat) :
    List Nat → List Nat → Prop where
  | replace (pre suffix : List Nat) (parent : Nat) (children : List Nat)
      (parentBound : rank ranks parent ≤ bound)
      (childrenLower : ∀ child, child ∈ children →
        rank ranks child < rank ranks parent) :
      RankFrontierStep bound ranks (pre ++ parent :: suffix)
        (pre ++ children ++ suffix)

def rankListBound (ranks : List Nat) : Nat := ranks.foldr Nat.max 0

theorem rank_mem_or_zero (ranks : List Nat) (node : Nat) :
    rank ranks node = 0 ∨ rank ranks node ∈ ranks := by
  unfold rank
  cases found : ranks[node]? with
  | none => exact Or.inl (by simp [found])
  | some value =>
      right
      by_cases nodeBound : node < ranks.length
      · have getMem : ranks[node] ∈ ranks := by
          simpa using List.get_mem ranks node nodeBound
        have valueEq : ranks[node] = value := by
          have pairEq : some ranks[node] = some value :=
            (getElem?_pos ranks node nodeBound).symm.trans found
          exact Option.some.inj pairEq
        change value ∈ ranks
        rw [← valueEq]
        exact getMem
      · have none := getElem?_neg ranks node nodeBound
        rw [none] at found
        cases found

theorem rank_mem_le_rankListBound {ranks : List Nat} {value : Nat}
    (member : value ∈ ranks) : value ≤ rankListBound ranks := by
  induction ranks with
  | nil => simp at member
  | cons head tail ih =>
      simp only [List.mem_cons] at member
      unfold rankListBound
      simp only [List.foldr_cons]
      rcases member with same | inTail
      · subst value
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih inTail) (Nat.le_max_right _ _)

theorem rank_le_rankListBound (ranks : List Nat) (node : Nat) :
    rank ranks node ≤ rankListBound ranks := by
  rcases rank_mem_or_zero ranks node with zero | member
  · rw [zero]
    exact Nat.zero_le _
  · exact rank_mem_le_rankListBound member

theorem RankFrontierStep.profile_decreases {bound : Nat} {ranks : List Nat}
    {before after : List Nat} (step : RankFrontierStep bound ranks before after) :
    RankLex (rankProfile bound ranks after) (rankProfile bound ranks before) := by
  cases step with
  | replace pre suffix parent children parentBound childrenLower =>
      exact rankProfile_replace_lower_lex bound parent ranks pre suffix children
        parentBound childrenLower

theorem FrontierExpansion.toRankFrontier {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {before after : List Nat} (step : FrontierExpansion edges before after) :
    RankFrontierStep (rankListBound ranks) ranks before after := by
  cases step with
  | replace pre suffix parent children covered =>
      apply RankFrontierStep.replace
      · exact rank_le_rankListBound ranks parent
      · intro child childMember
        have childInStatic := covered.member childMember
        obtain ⟨edge, edgeMember, childEq, parentEq⟩ :=
          staticChildren_member edges childInStatic
        subst child
        subst parent
        exact checkRanks_decreases ranksAccepted
          (show Calls edges edge.1 edge.2 from edgeMember)

theorem no_infinite_RankLex_chain {length : Nat} (chain : Nat → List Nat)
    (lengthInvariant : ∀ index, (chain index).length = length)
    (decreases : ∀ index, RankLex (chain (index + 1)) (chain index)) : False := by
  have startAccessible := RankLex.acc_of_length length (chain 0) (lengthInvariant 0)
  have noChain : ∀ {profile : List Nat}, Acc RankLex profile →
      ∀ candidate : Nat → List Nat, candidate 0 = profile →
        (∀ index, RankLex (candidate (index + 1)) (candidate index)) → False := by
    intro profile accessible
    induction accessible with
    | intro profile smaller ih =>
        intro candidate starts decreases
        exact ih (candidate 1) (by simpa [starts] using decreases 0)
          (fun index => candidate (index + 1)) rfl
          (by
            intro index
            simpa [Nat.add_assoc] using decreases (index + 1))
  exact noChain startAccessible chain rfl decreases

theorem no_infinite_rankFrontier_chain {bound : Nat} {ranks : List Nat}
    (frontier : Nat → List Nat)
    (steps : ∀ index, RankFrontierStep bound ranks
      (frontier index) (frontier (index + 1))) : False := by
  apply no_infinite_RankLex_chain (length := bound + 1)
    (fun index => rankProfile bound ranks (frontier index))
  · intro index
    exact rankProfile_length bound ranks (frontier index)
  · intro index
    exact (steps index).profile_decreases

theorem no_infinite_rankFrontierBlock_chain {bound : Nat} {ranks : List Nat}
    (frontier : Nat → List Nat)
    (steps : ∀ index, RankFrontierBlockStep bound ranks
      (frontier index) (frontier (index + 1))) : False := by
  apply no_infinite_RankLex_chain (length := bound + 1)
    (fun index => rankProfile bound ranks (frontier index))
  · intro index
    exact rankProfile_length bound ranks (frontier index)
  · intro index
    exact (steps index).profile_decreases

theorem frontierWeight_cons (edges : List Edge) (ranks : List Nat)
    (head : Nat) (tail : List Nat) :
    frontierWeight edges ranks (head :: tail) =
      rankWeight edges ranks head + frontierWeight edges ranks tail := rfl

theorem frontierExpansion_weight_decreases (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) {before after : List Nat}
    (step : FrontierExpansion edges before after) :
    frontierWeight edges ranks after < frontierWeight edges ranks before := by
  cases step with
  | replace pre suffix parent children covered =>
      have childBound := natSum_map_le_of_subbag children
        (staticChildren edges parent) (rankWeight edges ranks) covered
      have parentWeight := rankWeight_eq_one_add_staticChildren edges ranks accepted parent
      have childrenSmaller :
          frontierWeight edges ranks children < rankWeight edges ranks parent := by
        rw [frontierWeight, parentWeight]
        omega
      simp only [frontierWeight_append, frontierWeight_cons]
      omega

/-- A static call can have several candidate rule indices even though the
    runtime selects only one of them. The remaining indices describe the same
    call occurrence and disappear when that call is expanded. `replaceBlock`
    models that behavior while retaining duplicate child occurrences. -/
inductive FrontierExpansionBlock (edges : List Edge) : List Nat → List Nat → Prop where
  | replaceBlock (pre alternatives suffix : List Nat) (parent : Nat)
      (children : List Nat)
      (covered : ListSubbag children (staticChildren edges parent)) :
      FrontierExpansionBlock edges (pre ++ parent :: alternatives ++ suffix)
        (pre ++ children ++ suffix)

/-- Preserve an unchanged candidate prefix and suffix around an already
    established block transition. This is the compositional step used when
    lifting a focused expansion through nested list contexts. -/
theorem FrontierExpansionBlock.with_context {edges : List Edge}
    {before after : List Nat}
    (step : FrontierExpansionBlock edges before after)
    (preContext postContext : List Nat) :
    FrontierExpansionBlock edges (preContext ++ before ++ postContext)
      (preContext ++ after ++ postContext) := by
  cases step with
  | replaceBlock pre alternatives oldSuffix parent children covered =>
      simpa [List.append_assoc] using
        (FrontierExpansionBlock.replaceBlock (preContext ++ pre) alternatives
          (oldSuffix ++ postContext) parent children covered)

/-- Turn a checked candidate-block replacement directly into the lexicographic
    rank-profile step used by the termination argument. Every copied child is
    retained with its multiplicity, and its checked graph edge gives the
    strict decrease from the selected parent row. -/
theorem FrontierExpansionBlock.toRankFrontierBlock
    {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {before after : List Nat} (step : FrontierExpansionBlock edges before after) :
    RankFrontierBlockStep (rankListBound ranks) ranks before after := by
  cases step with
  | replaceBlock pre alternatives suffix parent children covered =>
      refine RankFrontierBlockStep.replace pre suffix parent
        (parent :: alternatives) children (rank_le_rankListBound ranks parent) ?_ ?_
      · simp
      · intro child childMember
        have childInStatic := covered.member childMember
        obtain ⟨edge, edgeMember, childEq, parentEq⟩ :=
          staticChildren_member edges childInStatic
        subst child
        subst parent
        exact checkRanks_decreases ranksAccepted
          (show Calls edges edge.1 edge.2 from edgeMember)

/-- Assemble the selected root call block once a copier-specific proof has
    shown that the complete output frontier fits in the selected row's checked
    children. The prefix certificate ensures no matching candidate precedes
    the selected graph row. -/
theorem RootExpansionEvidence.root_frontier_block_of_children_subbag
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (children : List Nat)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 input).isNone = true)
    (outputCovered : ListSubbag children
      (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (MacroTermination.callsFrontier rules input)
      children := by
  obtain ⟨ruleName, arity, head, arguments, selectedSignature, inputShape,
      nameMatch, arityMatch⟩ := MacroTermination.successful_match_has_signature
    evidence.rule input evidence.holes evidence.template evidence.matched
  have signatureAtInput : signature evidence.rule =
      some (head.name, arguments.length) := by
    simpa [nameMatch, arityMatch] using selectedSignature
  have graphAccepted : graphRows graph.graphFuel rules 0
      (beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) =
        some graph.edges := by
    simpa [split] using graph.rowsAccepted
  obtain ⟨beforeEdges, _suffixEdges, beforeAccepted, _suffixAccepted, _edgesSplit⟩ :=
    graphRows_append_parts graph.graphFuel rules 0 beforeRows
      ((evidence.origin, evidence.rule) :: afterRows) graph.edges graphAccepted
  have beforeMiss : ∀ row, row ∈ beforeRows →
      signature row.2 ≠ some (head.name, arguments.length) := by
    intro row member
    obtain ⟨formalNames, rowTemplate, rowParsed⟩ :=
      graphRows_rows_parameters graph.graphFuel rules 0 beforeRows beforeEdges
        beforeAccepted row.1 row.2 member
    intro sameSignature
    have priorMatch : (matchRule row.2 input).isSome = true := by
      simpa [inputShape] using
        matchRule_isSome_of_parsed_signature row.2 formalNames rowTemplate head arguments
          rowParsed sameSignature
    have priorMiss := firstMatch row member
    cases matchedResult : matchRule row.2 input with
    | none => simp [matchedResult] at priorMatch
    | some pair => simp [matchedResult] at priorMiss
  have candidatesShape := targetsOfSignature_first_of_misses head.name arguments.length 0
    beforeRows evidence.origin evidence.rule afterRows beforeMiss signatureAtInput
  let scanFuel := 2 * treeNodeCount input
  obtain ⟨allTargets, allAccepted⟩ :=
    (calls_sufficient_fuel (scanFuel + 1)).1 rules [] input (by omega)
  have canonicalEq := MacroTermination.callsFrontier_eq_of_success rules input
    (scanFuel + 1) allTargets allAccepted
  have inputAccepted : calls (scanFuel + 1) rules [] input =
      some (MacroTermination.callsFrontier rules input) := by
    simpa [canonicalEq] using allAccepted
  obtain ⟨nested, _nestedAccepted, inputBlockEq⟩ :=
    MacroTermination.calls_direct_macro_frontier_block scanFuel rules [] head arguments
      (MacroTermination.callsFrontier rules input) (by simp)
      (by simpa [inputShape] using inputAccepted)
  have rootFrontierShape : MacroTermination.callsFrontier rules input =
      beforeRows.length ::
        (targetsOfSignature head.name arguments.length (beforeRows.length + 1)
          afterRows ++ nested) := by
    calc
      MacroTermination.callsFrontier rules input =
          targetsOfSignature head.name arguments.length 0 rules ++ nested := inputBlockEq
      _ = (beforeRows.length ::
          targetsOfSignature head.name arguments.length (beforeRows.length + 1)
            afterRows) ++ nested := by
        have candidatesShape' :
            targetsOfSignature head.name arguments.length 0 rules =
              beforeRows.length ::
                targetsOfSignature head.name arguments.length
                  (beforeRows.length + 1) afterRows := by
          rw [split]
          simpa using candidatesShape
        simpa using congrArg
          (fun candidates : List Nat => candidates ++ nested) candidatesShape'
      _ = beforeRows.length ::
          (targetsOfSignature head.name arguments.length (beforeRows.length + 1)
            afterRows ++ nested) := by simp [List.append_assoc]
  rw [rootFrontierShape]
  simpa using (FrontierExpansionBlock.replaceBlock []
    (targetsOfSignature head.name arguments.length (beforeRows.length + 1) afterRows ++ nested)
    [] beforeRows.length children outputCovered)

theorem RootExpansionEvidence.root_frontier_block_of_output_subbag
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 input).isNone = true)
    (outputCovered : ListSubbag (MacroTermination.callsFrontier rules output)
      (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (MacroTermination.callsFrontier rules input)
      (MacroTermination.callsFrontier rules output) := by
  exact evidence.root_frontier_block_of_children_subbag graph
    (MacroTermination.callsFrontier rules output) beforeRows afterRows
    split firstMatch outputCovered

/-- A counter-neutral root expansion supplies the output-subbag premise for
    the generic root block assembly. -/
theorem RootExpansionEvidence.counterNeutral_root_frontier_block
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 input).isNone = true)
    (templateSafe : CounterNeutralTree (macroNames rules) evidence.template)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    FrontierExpansionBlock graph.edges
      (MacroTermination.callsFrontier rules input)
      (MacroTermination.callsFrontier rules output) := by
  obtain ⟨dependencies, dependencyAccepted, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template split parsed
  have outputEq := evidence.checked_counterNeutral_output_frontier_eq_dependencies
    graph templateSafe parsed dependencyAccepted
  have outputCovered : ListSubbag
      (MacroTermination.callsFrontier rules output)
      (staticChildren graph.edges beforeRows.length) := by
    rw [outputEq, childrenEq]
    exact ListSubbag.append_right dependencies
      (rootLiteralAtomTargets rules (evidence.holes.map Prod.fst) evidence.template)
  exact evidence.root_frontier_block_of_output_subbag graph beforeRows afterRows
    split firstMatch outputCovered

/-- Replacing the selected candidate by its checked child calls decreases
    frontier potential even when other candidate indices for that same syntax
    occurrence must be discarded. The decrease for the selected candidate is
    strict; discarded alternatives only add nonnegative weight. -/
theorem frontierExpansionBlock_weight_decreases (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) {before after : List Nat}
    (step : FrontierExpansionBlock edges before after) :
    frontierWeight edges ranks after < frontierWeight edges ranks before := by
  cases step with
  | replaceBlock pre alternatives suffix parent children covered =>
      change frontierWeight edges ranks (pre ++ children ++ suffix) <
        frontierWeight edges ranks (pre ++ parent :: alternatives ++ suffix)
      let intermediate := pre ++ children ++ (alternatives ++ suffix)
      have selectedDecrease : frontierWeight edges ranks intermediate <
          frontierWeight edges ranks (pre ++ parent :: (alternatives ++ suffix)) :=
        by
          simpa [intermediate, List.append_assoc] using
            frontierExpansion_weight_decreases edges ranks accepted
              (.replace pre (alternatives ++ suffix) parent children covered)
      have alternativesNonnegative : 0 ≤ frontierWeight edges ranks alternatives := Nat.zero_le _
      have afterLe : frontierWeight edges ranks (pre ++ children ++ suffix) ≤
          frontierWeight edges ranks intermediate := by
        change frontierWeight edges ranks (pre ++ children ++ suffix) ≤
          frontierWeight edges ranks (pre ++ children ++ (alternatives ++ suffix))
        simp only [frontierWeight_append, Nat.add_assoc]
        omega
      exact Nat.lt_of_le_of_lt afterLe (by
        simpa [List.append_assoc] using selectedDecrease)

/-- Every finite sequence of block frontier replacements is bounded by the
    initial pending-call potential. This accounts for sibling calls, copied
    duplicates, and alternative rule indices for one call occurrence. -/
theorem frontierExpansionBlock_length_bound (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) :
    ∀ (steps : Nat) (chain : Nat → List Nat),
      (∀ index, index < steps →
        FrontierExpansionBlock edges (chain index) (chain (index + 1))) →
      steps + frontierWeight edges ranks (chain steps) ≤
        frontierWeight edges ranks (chain 0) := by
  intro steps
  induction steps with
  | zero => intro chain _; simp
  | succ steps ih =>
      intro chain transitions
      have first := frontierExpansionBlock_weight_decreases edges ranks accepted
        (transitions 0 (by omega))
      let shifted : Nat → List Nat := fun index => chain (index + 1)
      have restBound := ih shifted (by
        intro index below
        exact transitions (index + 1) (by omega))
      have shiftedZero : shifted 0 = chain 1 := rfl
      have shiftedEnd : shifted steps = chain (steps + 1) := rfl
      rw [shiftedZero, shiftedEnd] at restBound
      calc
        steps + 1 + frontierWeight edges ranks (chain (steps + 1)) =
            (steps + frontierWeight edges ranks (chain (steps + 1))) + 1 := by omega
        _ ≤ frontierWeight edges ranks (chain 1) + 1 := Nat.succ_le_succ restBound
        _ ≤ frontierWeight edges ranks (chain 0) := Nat.succ_le_of_lt first

/- A reusable finite-branching potential. A node's weight is one plus the
sum of the weights of its finite successor occurrences; `ListSubbag` keeps
duplicate children, which matters when a template copies a hole more than
once. -/
def branchingFrontierPotential {α : Type} (weight : α → Nat) (frontier : List α) : Nat :=
  natSum (frontier.map weight)

theorem branchingFrontierPotential_append {α : Type} (weight : α → Nat)
    (left right : List α) :
    branchingFrontierPotential weight (left ++ right) =
      branchingFrontierPotential weight left + branchingFrontierPotential weight right := by
  simp [branchingFrontierPotential, List.map_append, natSum_append]

theorem branchingFrontierPotential_cons {α : Type} (weight : α → Nat)
    (head : α) (tail : List α) :
    branchingFrontierPotential weight (head :: tail) =
      weight head + branchingFrontierPotential weight tail := rfl

inductive BranchingFrontierExpansion {α : Type} (children : α → List α) :
    List α → List α → Prop where
  | replace (pre suffix : List α) (parent : α) (outputs : List α)
      (covered : ListSubbag outputs (children parent)) :
      BranchingFrontierExpansion children (pre ++ parent :: suffix)
        (pre ++ outputs ++ suffix)

theorem FrontierExpansion.toBranching {edges : List Edge} {before after : List Nat}
    (step : FrontierExpansion edges before after) :
    BranchingFrontierExpansion (staticChildren edges) before after := by
  cases step with
  | replace pre suffix parent children covered => exact .replace pre suffix parent children covered

theorem branchingFrontierExpansion_potential_decreases {α : Type}
    (children : α → List α) (weight : α → Nat)
    (recurrence : ∀ parent, weight parent =
      1 + natSum ((children parent).map weight))
    {before after : List α}
    (step : BranchingFrontierExpansion children before after) :
    branchingFrontierPotential weight after < branchingFrontierPotential weight before := by
  cases step with
  | replace pre suffix parent outputs covered =>
      have outputWeightBound := natSum_map_le_of_subbag outputs (children parent) weight covered
      have outputsSmaller : branchingFrontierPotential weight outputs < weight parent := by
        rw [branchingFrontierPotential, recurrence parent]
        omega
      simp only [branchingFrontierPotential_append, branchingFrontierPotential_cons]
      omega

theorem no_infinite_branching_frontier_expansion {α : Type}
    (children : α → List α) (weight : α → Nat)
    (recurrence : ∀ parent, weight parent =
      1 + natSum ((children parent).map weight))
    (frontier : Nat → List α)
    (step : ∀ index, BranchingFrontierExpansion children
      (frontier index) (frontier (index + 1))) : False := by
  have bounded : ∀ index,
      index + branchingFrontierPotential weight (frontier index) ≤
        branchingFrontierPotential weight (frontier 0) := by
    intro index
    induction index with
    | zero => simp
    | succ index ih =>
        have decreases := branchingFrontierExpansion_potential_decreases children weight
          recurrence (step index)
        omega
  have impossible := bounded (branchingFrontierPotential weight (frontier 0) + 1)
  omega

theorem no_infinite_ranked_frontier_expansions (edges : List Edge) (ranks : List Nat)
    (ranksAccepted : checkRanks edges ranks = true) (frontier : Nat → List Nat)
    (step : ∀ index, FrontierExpansion edges (frontier index) (frontier (index + 1))) :
    False := by
  have recurrence : ∀ parent, rankWeight edges ranks parent =
      1 + natSum ((staticChildren edges parent).map (rankWeight edges ranks)) :=
    rankWeight_eq_one_add_staticChildren edges ranks ranksAccepted
  have branchingStep : ∀ index, BranchingFrontierExpansion (staticChildren edges)
      (frontier index) (frontier (index + 1)) := by
    intro index
    exact (step index).toBranching
  exact no_infinite_branching_frontier_expansion (staticChildren edges)
    (rankWeight edges ranks) recurrence frontier branchingStep

/- The C export contains an ordered macro trace.  For the fixed experiment,
   the caller/callee rule indices supplied by the trace are checked against
   the accepted static graph in order.  A missing edge is reported as
   `unproved`; it is never interpreted as divergence. -/
def rankTraceStatus (edges : List Edge) (ranks : List Nat) : List Nat → RankStatus
  | [] | [_] => .proven
  | parent :: child :: tail =>
      if decide ((child, parent) ∈ edges) &&
          decide (rank ranks child < rank ranks parent) then
        rankTraceStatus edges ranks (child :: tail)
      else .unproved

/- C reports completed calls as events in completion order, so adjacent events
   need not be parent/child calls. Check the actual call-tree edges instead. -/
def rankEventEdgesStatus (edges : List Edge) (ranks : List Nat)
    (eventEdges : List Edge) : RankStatus :=
  if eventEdges.all (fun edge => decide (edge ∈ edges)) &&
      checkRanks eventEdges ranks then .proven else .unproved

theorem checkRanks_subset (edges eventEdges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true)
    (subset : ∀ edge, edge ∈ eventEdges → edge ∈ edges) :
    checkRanks eventEdges ranks = true := by
  unfold checkRanks at accepted ⊢
  apply List.all_eq_true.mpr
  intro edge member
  have allEdges := List.all_eq_true.mp accepted
  have ranked := allEdges edge (subset edge member)
  simpa using ranked

theorem rankEventEdgesStatus_proven (edges eventEdges : List Edge)
    (ranks : List Nat) (included : eventEdges.all
      (fun edge => decide (edge ∈ edges)) = true)
    (ranked : checkRanks eventEdges ranks = true) :
    rankEventEdgesStatus edges ranks eventEdges = .proven := by
  simp [rankEventEdgesStatus, included, ranked]

def GoodRankTrace (edges : List Edge) (ranks : List Nat) : List Nat → Prop
  | [] | [_] => True
  | parent :: child :: tail =>
      Calls edges child parent ∧ rank ranks child < rank ranks parent ∧
        GoodRankTrace edges ranks (child :: tail)

theorem rankTraceStatus_proven
    (edges : List Edge) (ranks : List Nat) (trace : List Nat)
    (good : GoodRankTrace edges ranks trace) :
    rankTraceStatus edges ranks trace = .proven := by
  induction trace with
  | nil => rfl
  | cons parent tail ih =>
      cases tail with
      | nil => rfl
      | cons child rest =>
          have edge := good.1
          have smaller := good.2.2
          have edgeBool : decide ((child, parent) ∈ edges) = true :=
            decide_eq_true_eq.mpr edge
          simp [rankTraceStatus, edgeBool, good.2.1, ih smaller]

theorem goodRankTrace_noInfiniteChain (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) (chain : Nat → Nat)
    (step : ∀ index, Calls edges (chain (index + 1)) (chain index)) : False :=
  no_infinite_call_chain accepted chain step

/-! A rank need not be attached to a rule index.  This generic form is the
    interface for later C/Lean step simulations: the state may contain the
    current tree, environment, fresh counter, and selected rule. -/
theorem no_infinite_strict_rank_chain {α : Type} (rank : α → Nat)
    (chain : Nat → α)
    (decrease : ∀ index, rank (chain (index + 1)) < rank (chain index)) : False := by
  have bounded : ∀ count, count + rank (chain count) ≤ rank (chain 0) := by
    intro count
    induction count with
    | zero => simp
    | succ count ih =>
        have smaller := decrease count
        omega
  have contradiction := bounded (rank (chain 0) + 1)
  omega

/-- The block frontier relation cannot continue forever under an accepted
    rank graph, even when one expanded call had several possible rule
    indices and copied children occur more than once. -/
theorem no_infinite_frontierExpansionBlock (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) (chain : Nat → List Nat)
    (step : ∀ index,
      FrontierExpansionBlock edges (chain index) (chain (index + 1))) : False := by
  apply no_infinite_strict_rank_chain (frontierWeight edges ranks) chain
  intro index
  exact frontierExpansionBlock_weight_decreases edges ranks accepted (step index)

/-- Once the local provenance proof annotates each real C step with its
    candidate-block replacement, the checked graph rank rules out an infinite
    machine execution. -/
theorem CStep.no_infinite_chain_of_frontierExpansionBlock
    (rules : List (Nat × Tree)) (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (frontier : ExpansionState → List Nat)
    (frontierStep : ∀ {source target}, CStep rules source target →
      FrontierExpansionBlock edges (frontier source) (frontier target)) : False := by
  apply no_infinite_rankFrontierBlock_chain (frontier :=
    fun index => frontier (chain index))
  intro index
  exact (frontierStep (steps index)).toRankFrontierBlock accepted

/-- A rank-profile annotation suffices for any infinite CStep chain even when
    one source occurrence expands to arbitrarily many copied children. The
    annotation removes the complete alternative-candidate block and requires
    only that every resulting call has lower rank than the selected rule. -/
theorem CStep.no_infinite_chain_of_rankFrontierBlockStep
    (rules : List (Nat × Tree)) (bound : Nat) (ranks : List Nat)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (frontier : ExpansionState → List Nat)
    (frontierStep : ∀ index, RankFrontierBlockStep bound ranks
      (frontier (chain index)) (frontier (chain (index + 1)))) : False := by
  exact no_infinite_rankFrontierBlock_chain
    (fun index => frontier (chain index)) frontierStep

theorem no_infinite_frontier_expansion (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) (chain : Nat → List Nat)
    (step : ∀ index, FrontierExpansion edges (chain index) (chain (index + 1))) : False := by
  apply no_infinite_strict_rank_chain (frontierWeight edges ranks) chain
  intro index
  exact frontierExpansion_weight_decreases edges ranks accepted (step index)

theorem frontier_expansion_length_bound (edges : List Edge) (ranks : List Nat)
    (accepted : checkRanks edges ranks = true) :
    ∀ (steps : Nat) (chain : Nat → List Nat),
      (∀ index, index < steps →
        FrontierExpansion edges (chain index) (chain (index + 1))) →
      steps + frontierWeight edges ranks (chain steps) ≤
        frontierWeight edges ranks (chain 0) := by
  intro steps
  induction steps with
  | zero =>
      intro chain _
      simp
  | succ steps ih =>
      intro chain transitions
      have first := frontierExpansion_weight_decreases edges ranks accepted
        (transitions 0 (by omega))
      have first' : frontierWeight edges ranks (chain 1) <
          frontierWeight edges ranks (chain 0) := by simpa using first
      have restBound := ih (fun index => chain (index + 1)) (by
        intro index below
        exact transitions (index + 1) (by omega))
      have restBound' :
          steps + frontierWeight edges ranks (chain (steps + 1)) ≤
            frontierWeight edges ranks (chain 1) := by
        simpa using restBound
      omega

/- The same termination argument does not require a numeric rank.  This is
   the form used when the order is a lexicographic state measure, a graph
   ordering, or another well-founded relation extracted from the C trace. -/
theorem no_infinite_wellFounded_chain {α : Type} (relation : α → α → Prop)
    (wellFounded : WellFounded relation) (chain : Nat → α)
    (decrease : ∀ index, relation (chain (index + 1)) (chain index)) : False := by
  let property : α → Prop := fun value =>
    ∀ (path : Nat → α), path 0 = value →
      (∀ index, relation (path (index + 1)) (path index)) → False
  have noAt : property (chain 0) := by
    exact WellFounded.induction wellFounded (chain 0) (fun value ih => by
      intro path pathStart pathStep
      have nextRelation : relation (path 1) value := by
        rw [← pathStart]
        simpa using pathStep 0
      let shifted : Nat → α := fun index => path (index + 1)
      exact ih (path 1) nextRelation shifted rfl (by
        intro index
        simpa [shifted, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using pathStep (index + 1)))
  exact noAt chain rfl decrease

theorem rank_path_is_finite {α : Type} (rank : α → Nat)
    (chain : Nat → α) (decrease : ∀ index,
      rank (chain (index + 1)) < rank (chain index)) :
    ∃ bound : Nat, ∀ count : Nat, bound ≤ count → False := by
  exact False.elim (no_infinite_strict_rank_chain rank chain decrease)

theorem cStep_no_infinite_chain (rules : List (Nat × Tree))
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1))) : False := by
  let rank : ExpansionState → Nat := fun state => state.fuel
  apply no_infinite_strict_rank_chain rank chain
  intro index
  exact cStep_fuel_decreases rules (steps index)

inductive CTrace (rules : List (Nat × Tree)) :
    ExpansionState → ExpansionState → Nat → Prop where
  | done (state : ExpansionState) : CTrace rules state state 0
  | more {first middle last : ExpansionState} {count : Nat} :
      CStep rules first middle → CTrace rules middle last count →
      CTrace rules first last (count + 1)

/-- The same trace indexed by lineage-carrying states. Every transition uses
    the canonical `CStep.withLineage` update, so the intermediate state keeps
    exact-path call ancestry and atom-origin agreement. -/
inductive CTraceWithLineage (rules : List (Nat × Tree)) :
    ExpansionStateWithLineage → ExpansionStateWithLineage → Nat → Prop where
  | done (state : ExpansionStateWithLineage) :
      CTraceWithLineage rules state state 0
  | more {source middleState : ExpansionStateWithLineage}
      {middle : ExpansionState} {finish : ExpansionStateWithLineage} {count : Nat}
      (step : CStep rules source.execution middle)
      (middleStateEq : middleState = step.withLineage rules source)
      (tail : CTraceWithLineage rules middleState finish count) :
      CTraceWithLineage rules source finish (count + 1)

/-- Every ordinary C trace can be lifted from any valid initial lineage state.
    This proves the lineage invariant is maintained over the whole trace,
    including arbitrary list/lambda/let/match contexts and calls copied from
    holes; the transition's copy/context decomposition is chosen from the
    actual `CStep` certificate. -/
theorem CTrace.lift_withLineage
    {rules : List (Nat × Tree)} {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count) :
    ∀ (initial : ExpansionStateWithLineage), initial.execution = start →
      ∃ finalState : ExpansionStateWithLineage,
        finalState.execution = finish ∧
        CTraceWithLineage rules initial finalState count := by
  induction trace with
  | done state =>
      intro initial initialExec
      exact ⟨initial, initialExec, .done initial⟩
  | @more first middle finish count step tail ih =>
      intro initial initialExec
      have step' : CStep rules initial.execution middle := by
        simpa [initialExec] using step
      let middleState := step'.withLineage rules initial
      have middleExec : middleState.execution = middle := by
        exact CStep.withLineage_execution rules initial step'
      obtain ⟨finalState, finalExec, tailTrace⟩ := ih middleState middleExec
      exact ⟨finalState, finalExec,
        .more step' rfl tailTrace⟩

theorem CTrace.lift_withLineage_from_initial
    {rules : List (Nat × Tree)} {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count) :
    ∃ finalState : ExpansionStateWithLineage,
      finalState.execution = finish ∧
      CTraceWithLineage rules (ExpansionStateWithLineage.initial start)
        finalState count :=
  trace.lift_withLineage (ExpansionStateWithLineage.initial start) rfl

/- A C trace annotated with the pending macro-call frontier. Each constructor
   ties one real machine step to replacing its selected parent by a subbag of
   the parent's static children. The missing provenance theorem must construct
   this annotation for every accepted CStep. -/
inductive CTraceWithRankedFrontier (rules : List (Nat × Tree)) (edges : List Edge) :
    ExpansionState → ExpansionState → List Nat → List Nat → Nat → Prop where
  | done (state : ExpansionState) (frontier : List Nat) :
      CTraceWithRankedFrontier rules edges state state frontier frontier 0
  | more {first middle last : ExpansionState} {before middleFrontier after : List Nat}
      {count : Nat} :
      CStep rules first middle →
      FrontierExpansion edges before middleFrontier →
      CTraceWithRankedFrontier rules edges middle last middleFrontier after count →
      CTraceWithRankedFrontier rules edges first last before after (count + 1)

theorem CTraceWithRankedFrontier.toCTrace
    {rules : List (Nat × Tree)} {edges : List Edge}
    {start finish : ExpansionState} {before after : List Nat} {count : Nat}
    (trace : CTraceWithRankedFrontier rules edges start finish before after count) :
    CTrace rules start finish count := by
  induction trace with
  | done state frontier => exact .done state
  | more step _ tail ih => exact .more step ih

theorem CTraceWithRankedFrontier.measure_bound
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {before after : List Nat} {count : Nat}
    (trace : CTraceWithRankedFrontier rules edges start finish before after count) :
    count + frontierWeight edges ranks after ≤ frontierWeight edges ranks before := by
  induction trace with
  | done state frontier => simp
  | @more first middle last before middleFrontier after count step frontierStep tail ih =>
      have oneStep := frontierExpansion_weight_decreases edges ranks ranksAccepted frontierStep
      omega

theorem CTraceWithRankedFrontier.step_count_le_initial_measure
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {before after : List Nat} {count : Nat}
    (trace : CTraceWithRankedFrontier rules edges start finish before after count) :
    count ≤ frontierWeight edges ranks before := by
  have bound := trace.measure_bound ranksAccepted
  omega

/-- Lift a real `CTrace` into the ranked-frontier trace whenever each actual
    CStep is annotated with the corresponding pending-call replacement. This
    isolates the remaining semantic obligation to the local provenance to
    frontier theorem, while making the whole-trace rank bound automatic. -/
theorem CTrace.toRankedFrontier
    {rules : List (Nat × Tree)} {edges : List Edge}
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count)
    (frontier : ExpansionState → List Nat)
    (stepFrontier : ∀ {source target}, CStep rules source target →
      FrontierExpansion edges (frontier source) (frontier target)) :
    CTraceWithRankedFrontier rules edges start finish
      (frontier start) (frontier finish) count := by
  induction trace with
  | done state => exact .done state (frontier state)
  | @more first middle last count step tail ih =>
      exact .more step (stepFrontier step) ih

/-- A finite bound on the length of every C trace follows from a state-indexed
    pending-call frontier, once the per-step provenance theorem supplies its
    checked graph replacement. -/
theorem CTrace.step_count_le_frontier_measure
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count)
    (frontier : ExpansionState → List Nat)
    (stepFrontier : ∀ {source target}, CStep rules source target →
      FrontierExpansion edges (frontier source) (frontier target)) :
    count ≤ frontierWeight edges ranks (frontier start) := by
  exact (trace.toRankedFrontier frontier stepFrontier).step_count_le_initial_measure
    ranksAccepted

/-- Specialize the trace bound to the canonical static-call list extracted
    from each machine state's tree. The remaining local obligation is now
    explicit: each real step must replace its selected candidate block by a
    subbag of that rule's checked static children. -/
theorem CTrace.step_count_le_callsFrontier
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count)
    (stepFrontier : ∀ {source target}, CStep rules source target →
      FrontierExpansion edges
        (MacroTermination.callsFrontier rules source.tree)
        (MacroTermination.callsFrontier rules target.tree)) :
    count ≤ frontierWeight edges ranks (MacroTermination.callsFrontier rules start.tree) := by
  exact trace.step_count_le_frontier_measure ranksAccepted
    (fun state => MacroTermination.callsFrontier rules state.tree)
    (by
      intro source target step
      exact stepFrontier step)

/-! The runtime selects one rule but removes the entire same-syntax candidate
   block.  Trace annotations therefore use `FrontierExpansionBlock`, whose
   decrease theorem already accounts for discarded alternatives. -/
inductive CTraceWithRankedFrontierBlock (rules : List (Nat × Tree))
    (edges : List Edge) : ExpansionState → ExpansionState →
      List Nat → List Nat → Nat → Prop where
  | done (state : ExpansionState) (frontier : List Nat) :
      CTraceWithRankedFrontierBlock rules edges state state frontier frontier 0
  | more {first middle last : ExpansionState} {before middleFrontier after : List Nat}
      {count : Nat} :
      CStep rules first middle →
      FrontierExpansionBlock edges before middleFrontier →
      CTraceWithRankedFrontierBlock rules edges middle last middleFrontier after count →
      CTraceWithRankedFrontierBlock rules edges first last before after (count + 1)

theorem CTraceWithRankedFrontierBlock.measure_bound
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {before after : List Nat} {count : Nat}
    (trace : CTraceWithRankedFrontierBlock rules edges start finish before after count) :
    count + frontierWeight edges ranks after ≤ frontierWeight edges ranks before := by
  induction trace with
  | done state frontier => simp
  | @more first middle last before middleFrontier after count step frontierStep tail ih =>
      have oneStep := frontierExpansionBlock_weight_decreases edges ranks ranksAccepted
        frontierStep
      omega

theorem CTraceWithRankedFrontierBlock.step_count_le_initial_measure
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {before after : List Nat} {count : Nat}
    (trace : CTraceWithRankedFrontierBlock rules edges start finish before after count) :
    count ≤ frontierWeight edges ranks before := by
  have bound := trace.measure_bound ranksAccepted
  omega

theorem CTrace.toRankedFrontierBlock
    {rules : List (Nat × Tree)} {edges : List Edge}
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count)
    (frontier : ExpansionState → List Nat)
    (stepFrontier : ∀ {source target}, CStep rules source target →
      FrontierExpansionBlock edges (frontier source) (frontier target)) :
    CTraceWithRankedFrontierBlock rules edges start finish
      (frontier start) (frontier finish) count := by
  induction trace with
  | done state => exact .done state (frontier state)
  | @more first middle last count step tail ih =>
      exact .more step (stepFrontier step) ih

theorem CTrace.step_count_le_callsFrontierBlock
    {rules : List (Nat × Tree)} {edges : List Edge} {ranks : List Nat}
    (ranksAccepted : checkRanks edges ranks = true)
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count)
    (stepFrontier : ∀ {source target}, CStep rules source target →
      FrontierExpansionBlock edges
        (MacroTermination.callsFrontier rules source.tree)
        (MacroTermination.callsFrontier rules target.tree)) :
    count ≤ frontierWeight edges ranks
      (MacroTermination.callsFrontier rules start.tree) := by
  exact (trace.toRankedFrontierBlock
    (fun state => MacroTermination.callsFrontier rules state.tree)
    (by
      intro source target step
      exact stepFrontier step)).step_count_le_initial_measure ranksAccepted

theorem CTrace.toExpands
    {rules : List (Nat × Tree)} {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count) :
    Expands rules start.tree finish.tree := by
  induction trace with
  | done state => exact .refl state.tree
  | more head tail ih => exact .trans (cStep_expands rules head) ih

theorem run_completed_cTrace
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      run rules fuel fresh input = .completed output finalFresh →
      ∃ finish count,
        finish.tree = output ∧ finish.fresh = finalFresh ∧
        CTrace rules ⟨fuel, fresh, input⟩ finish count := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨0, fresh, input⟩, 0, rfl, rfl, .done _⟩
      | true => simp [run, redex] at accepted
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .completed output finalFresh := by
            simpa [run, step] using accepted
          obtain ⟨finish, count, treeEq, freshEq, tail⟩ :=
            ih next middle output finalFresh rest
          have edge := cStep_of_stepAt_progressed rules fuel fresh input middle next step
          exact ⟨finish, count + 1, treeEq, freshEq, .more edge tail⟩
      | failed => simp [run, step] at accepted
      | noRedex =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨fuel + 1, fresh, input⟩, 0, rfl, rfl, .done _⟩

theorem run_fuelExhausted_cTrace
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      run rules fuel fresh input = .fuelExhausted output finalFresh →
      ∃ finish count,
        CTrace rules ⟨fuel, fresh, input⟩ finish count ∧
        finish.tree = output ∧ finish.fresh = finalFresh ∧ finish.fuel = 0 ∧
        hasRedex rules output = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false => simp [run, redex] at accepted
      | true =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, redex] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨0, fresh, input⟩, 0, .done _, rfl, rfl, rfl, redex⟩
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .fuelExhausted output finalFresh := by
            simpa [run, step] using accepted
          obtain ⟨finish, count, tail, treeEq, freshEq, fuelEq, redex⟩ :=
            ih next middle output finalFresh rest
          have edge := cStep_of_stepAt_progressed rules fuel fresh input middle next step
          exact ⟨finish, count + 1, .more edge tail, treeEq, freshEq, fuelEq, redex⟩
      | failed => simp [run, step] at accepted
      | noRedex => simp [run, step] at accepted

theorem run_failed_cTrace
    (rules : List (Nat × Tree)) :
    ∀ (fuel fresh : Nat) (input output : Tree) (finalFresh : Nat),
      run rules fuel fresh input = .failed output finalFresh →
      ∃ stop count,
        CTrace rules ⟨fuel, fresh, input⟩ stop count ∧
        stop.tree = output ∧ stop.fresh = finalFresh ∧
        stepAtStructural rules stop.fuel stop.fresh stop.tree = .failed := by
  intro fuel
  induction fuel with
  | zero =>
      intro fresh input output finalFresh accepted
      cases redex : hasRedex rules input with
      | false => simp [run, redex] at accepted
      | true => simp [run, redex] at accepted
  | succ fuel ih =>
      intro fresh input output finalFresh accepted
      cases step : stepAtStructural rules (fuel + 1) fresh input with
      | progressed middle next =>
          have rest : run rules fuel next middle = .failed output finalFresh := by
            simpa [run, step] using accepted
          obtain ⟨stop, count, tail, treeEq, freshEq, failure⟩ := ih next middle output finalFresh rest
          have edge := cStep_of_stepAt_progressed rules fuel fresh input middle next step
          exact ⟨stop, count + 1, .more edge tail, treeEq, freshEq, failure⟩
      | failed =>
          have resultEq : (input, fresh) = (output, finalFresh) := by
            simpa [run, step] using accepted
          rcases resultEq with ⟨rfl, rfl⟩
          exact ⟨⟨fuel + 1, fresh, input⟩, 0, .done _, rfl, rfl, step⟩
      | noRedex => simp [run, step] at accepted

inductive RunOutcomeEvidence (rules : List (Nat × Tree))
    (start : ExpansionState) : RunResult → Prop where
  | completed (output : Tree) (finalFresh : Nat)
      (finish : ExpansionState) (count : Nat)
      (trace : CTrace rules start finish count)
      (treeEq : finish.tree = output) (freshEq : finish.fresh = finalFresh)
      (expands : Expands rules start.tree output) :
      RunOutcomeEvidence rules start (.completed output finalFresh)
  | fuelExhausted (output : Tree) (finalFresh : Nat)
      (finish : ExpansionState) (count : Nat)
      (trace : CTrace rules start finish count)
      (treeEq : finish.tree = output) (freshEq : finish.fresh = finalFresh)
      (fuelZero : finish.fuel = 0) (redexRemains : hasRedex rules output = true) :
      RunOutcomeEvidence rules start (.fuelExhausted output finalFresh)
  | failed (output : Tree) (finalFresh : Nat)
      (stop : ExpansionState) (count : Nat)
      (trace : CTrace rules start stop count)
      (treeEq : stop.tree = output) (freshEq : stop.fresh = finalFresh)
      (failure : stepAtStructural rules stop.fuel stop.fresh stop.tree = .failed) :
      RunOutcomeEvidence rules start (.failed output finalFresh)

theorem run_hasOutcomeEvidence
    (rules : List (Nat × Tree)) (fuel fresh : Nat) (input : Tree) :
    RunOutcomeEvidence rules ⟨fuel, fresh, input⟩ (run rules fuel fresh input) := by
  cases outcome : run rules fuel fresh input with
  | completed output finalFresh =>
      obtain ⟨finish, count, treeEq, freshEq, trace⟩ :=
        run_completed_cTrace rules fuel fresh input output finalFresh outcome
      exact .completed output finalFresh finish count trace treeEq freshEq
        (run_completed_expands rules fuel fresh input output finalFresh outcome)
  | fuelExhausted output finalFresh =>
      obtain ⟨finish, count, trace, treeEq, freshEq, fuelZero, redexRemains⟩ :=
        run_fuelExhausted_cTrace rules fuel fresh input output finalFresh outcome
      exact .fuelExhausted output finalFresh finish count trace treeEq freshEq
        fuelZero redexRemains
  | failed output finalFresh =>
      obtain ⟨stop, count, trace, treeEq, freshEq, failure⟩ :=
        run_failed_cTrace rules fuel fresh input output finalFresh outcome
      exact .failed output finalFresh stop count trace treeEq freshEq failure

theorem cStep_trace_length_bounded
    (rules : List (Nat × Tree))
    {start finish : ExpansionState} {count : Nat}
    (trace : CTrace rules start finish count) :
    count ≤ start.fuel := by
  induction trace with
  | done state => simp
  | more head tail ih =>
      have decrease := cStep_fuel_decreases rules head
      omega

structure Comparison where
  cResult : RunResult
  leanResult : RunResult
  normalizedC : Option Tree
  normalizedLean : Option Tree
  equal : Bool
  deriving Repr

noncomputable def compare (cResult leanResult : RunResult) : Comparison :=
  let c := completedTree cResult
  let l := completedTree leanResult
  { cResult := cResult
    leanResult := leanResult
    normalizedC := c
    normalizedLean := l
    equal := match c, l with
      | some cTree, some leanTree => decide (cTree = leanTree)
      | _, _ => false }

/-- Comparison outcomes keep operational failures separate from a syntax
    disagreement.  A mismatch is meaningful only when both evaluators
    completed and produced a normalized tree. -/
inductive ComparisonClass where
  | equal
  | different
  | cFuelExhausted
  | leanFuelExhausted
  | bothFuelExhausted
  | cFailed
  | leanFailed
  | bothFailed
  | cFuelLeanFailed
  | cFailedLeanFuel
  | cFuelLeanCompleted
  | cCompletedLeanFuel
  | cFailedLeanCompleted
  | cCompletedLeanFailed
  deriving DecidableEq, Repr

noncomputable def classifyComparison (cResult leanResult : RunResult) : ComparisonClass :=
  match cResult, leanResult with
  | .completed c _, .completed lean _ =>
      if normalize c = normalize lean then .equal else .different
  | .fuelExhausted _ _, .fuelExhausted _ _ => .bothFuelExhausted
  | .fuelExhausted _ _, .failed _ _ => .cFuelLeanFailed
  | .fuelExhausted _ _, .completed _ _ => .cFuelLeanCompleted
  | .failed _ _, .fuelExhausted _ _ => .cFailedLeanFuel
  | .failed _ _, .failed _ _ => .bothFailed
  | .failed _ _, .completed _ _ => .cFailedLeanCompleted
  | .completed _ _, .fuelExhausted _ _ => .cCompletedLeanFuel
  | .completed _ _, .failed _ _ => .cCompletedLeanFailed

theorem classifyComparison_equal_iff (cResult leanResult : RunResult)
    (cTree leanTree : Tree) (cFresh leanFresh : Nat)
    (cCompleted : cResult = .completed cTree cFresh)
    (leanCompleted : leanResult = .completed leanTree leanFresh) :
    classifyComparison cResult leanResult = .equal ↔
      normalize cTree = normalize leanTree := by
  subst cResult
  subst leanResult
  simp [classifyComparison, beq_iff_eq]

theorem rankStatus_proven_iff (edges : List Edge) (ranks : List Nat) :
    rankStatus edges ranks = .proven ↔ checkRanks edges ranks = true := by
  simp [rankStatus]

end NLisp.MacroReferenceModel
