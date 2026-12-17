import NLisp.MacroReferenceModel

namespace NLisp.MacroReferenceModel
open CExpansion MacroTermination CMacroCopy

def CopyShapeAtAllFuels (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (tree : Tree) : Prop :=
  ∀ fuel renames fresh copied final,
    copyWithMacros macros fuel copyOrigin holes renames fresh tree =
      some (copied, final) →
    ShapePreservingTreeCopy copyOrigin holes renames tree copied

/-- Neutral subtrees satisfy the recursive shape premise used by the
    binder, let, lambda, and match frontiers at every local fuel. -/
theorem copyShapeAtAllFuels_of_counterNeutral
    (macros : List String) (copyOrigin : Nat) (holes : Holes) (tree : Tree)
    (neutral : CounterNeutralTree macros tree) :
    CopyShapeAtAllFuels macros copyOrigin holes tree := by
  intro fuel renames fresh copied final accepted
  exact (copyWithMacros_counterNeutralTree_copies_any_fuel macros tree neutral
    fuel copyOrigin fresh holes renames copied final accepted).toShapePreserving

/-- Atomic inputs always have a positional copy witness, including the case
    where a formal atom is replaced by an arbitrary argument tree. -/
theorem copyShapeAtAllFuels_atom (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (source : Atom) :
    CopyShapeAtAllFuels macros copyOrigin holes (.atom source) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      have accepted' : copyWithMacros macros (fuel + 1) copyOrigin holes
          renames fresh (.atom source) = some (copied, final) := by
        simpa using accepted
      exact .atom (copyWithMacros_atom_has_provenance macros fuel copyOrigin fresh
        holes renames source copied final accepted')

/-- The single-candidate `FrontierExpansion` relation requires at most one
    graph row for each literal macro signature. Without this condition a
    runtime call removes every candidate for its occurrence, while a
    single-candidate replacement can remove only one of them. -/
def SignatureTargetsAtMostOne (rules : List (Nat × Tree)) : Prop :=
  ∀ name arity, (targetsOfSignature name arity 0 rules).length ≤ 1

theorem signature_targets_eq_singleton_of_mem
    (rules : List (Nat × Tree)) (unique : SignatureTargetsAtMostOne rules)
    (name : String) (arity start target : Nat)
    (member : target ∈ targetsOfSignature name arity start rules)
    (atZero : start = 0) :
    targetsOfSignature name arity start rules = [target] := by
  subst start
  have lengthBound := unique name arity
  have targetAtZero : target ∈ targetsOfSignature name arity 0 rules := member
  cases candidates : targetsOfSignature name arity 0 rules with
  | nil => simp [candidates] at targetAtZero
  | cons head tail =>
      have tailEmpty : tail = [] := by
            have tailBound : tail.length + 1 ≤ 1 := by
              simpa [candidates] using lengthBound
            have tailLength : tail.length = 0 := by omega
            exact List.length_eq_zero.mp tailLength
      subst tail
      rw [candidates] at targetAtZero
      simp at targetAtZero
      subst head
      rfl

/-- A successfully decoded macro signature exposes its macro-head atom in
    the rule syntax. -/
theorem signature_head_atom_occurs (rule : Tree) (name : String) (arity : Nat)
    (matched : signature rule = some (name, arity)) :
    ∃ head, head.name = name ∧ AtomOccurs head rule := by
  cases rule with
  | atom atom => simp [signature] at matched
  | list items =>
      cases items with
      | nil => simp [signature] at matched
      | cons first rest =>
          cases first with
          | atom atom => simp [signature] at matched
          | list signatureItems =>
              cases signatureItems with
              | nil => simp [signature] at matched
              | cons signatureHead parameters =>
                  cases signatureHead with
                  | list nested => simp [signature] at matched
                  | atom head =>
                      cases rest with
                      | nil => simp [signature] at matched
                      | cons macroName rest1 =>
                          cases rest1 with
                          | nil => simp [signature] at matched
                          | cons replacement rest2 =>
                              cases rest2 with
                              | nil => simp [signature] at matched
                              | cons extra rest3 =>
                                  cases rest3 with
                                  | cons more rest4 => simp [signature] at matched
                                  | nil =>
                                      have pairEq : (head.name, parameters.length) =
                                          (name, arity) := by
                                        injection (show some (head.name, parameters.length) =
                                          some (name, arity) by simpa [signature] using matched)
                                      refine ⟨head, congrArg Prod.fst pairEq, ?_⟩
                                      have inner : AtomOccurs head (.list (.atom head :: parameters)) :=
                                        .inList (items := .atom head :: parameters)
                                          (child := .atom head) (by simp) (.here head)
                                      exact .inList
                                        (items := [.list (.atom head :: parameters), macroName,
                                          replacement, extra])
                                        (child := .list (.atom head :: parameters)) (by simp) inner

/-- Validated source rules reserve generated binder names, so the macro
    signature table has no candidate at any arity for such a name. -/
theorem generated_prefix_targetsOfSignature_empty (rules : List (Nat × Tree))
    (valid : ∀ owner rule, (owner, rule) ∈ rules → sourceAtomsValid rule = true)
    (name : String) (arity start : Nat)
    (isGenerated : hasGeneratedBinderNamePrefix name = true) :
    targetsOfSignature name arity start rules = [] := by
  induction rules generalizing start with
  | nil => simp [targetsOfSignature]
  | cons entry tail ih =>
      rcases entry with ⟨owner, rule⟩
      have headValid : sourceAtomsValid rule = true := valid owner rule (by simp)
      have noHeadMatch : signature rule ≠ some (name, arity) := by
        intro signatureMatch
        obtain ⟨head, headName, headOccurs⟩ :=
          signature_head_atom_occurs rule name arity signatureMatch
        have sourceNameAllowed := sourceAtomsValid_no_generated_name rule headValid head headOccurs
        have generatedHead : hasGeneratedBinderNamePrefix head.name = true := by
          simpa [headName] using isGenerated
        have impossible : false = true := sourceNameAllowed.symm.trans generatedHead
        exact Bool.noConfusion impossible
      have tailValid : ∀ owner rule, (owner, rule) ∈ tail →
          sourceAtomsValid rule = true := by
        intro tailOwner tailRule member
        exact valid tailOwner tailRule (List.mem_cons_of_mem _ member)
      simp [targetsOfSignature, noHeadMatch, ih tailValid (start + 1)]

/-- Binder renaming tables produced by the copier use only the reserved
    generated-name namespace. -/
def RenameValuesGenerated (renames : Renames) : Prop :=
  ∀ key replacement, lookup key renames = some replacement →
    hasGeneratedBinderNamePrefix replacement.name = true


/-- Expose the exact generated atom and updated environment returned by one
    successful binder copy. -/
theorem binder_success_generated_name
    (holes : Holes) (renames : Renames) (fresh : Nat) (source : Atom)
    (copied : Tree) (finalRenames : Renames) (final : Nat)
    (accepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ generated, copied = .atom generated ∧
      generated.name = "#%nlisp" ++ toString (fresh + 1) ∧
      finalRenames = (source.name, generated) :: renames ∧ final = fresh + 1 := by
  unfold binder at accepted
  by_cases invalid : (!Lexical.identifier source.name ||
      (lookup source.name holes).isSome)
  · simp [invalid] at accepted
  · simp only [invalid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at accepted
    rcases accepted with ⟨copyEq, namesEq, finalEq⟩
    subst copied
    subst finalRenames
    subst final
    exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Exact invariant for values emitted by lexical binders, retaining both the
    generated spelling and its reserved token formula. -/
def RenameValuesHaveBinderForm (renames : Renames) : Prop :=
  ∀ key replacement, lookup key renames = some replacement →
    ∃ counter, replacement.name = "#%nlisp" ++ toString counter ∧
      replacement.token = 3 * counter + 2

/-- Explicit graph-side safety condition for generated binder names. Keeping
    this separate from source validation lets copy proofs reason only about
    rename tables actually produced by binders, rather than arbitrary maps. -/
def GeneratedBinderNamesAvoidRules (rules : List (Nat × Tree)) : Prop :=
  ∀ (counter arity : Nat),
    targetsOfSignature ("#%nlisp" ++ toString counter) arity 0 rules = []

theorem generatedBinderName_hasPrefix (counter : Nat) :
    hasGeneratedBinderNamePrefix ("#%nlisp" ++ toString counter) = true := by
  simp [hasGeneratedBinderNamePrefix, generatedBinderNamePrefix,
    String.toList, List.isPrefixOf]

/-- Source validation already excludes every atom in the generated-binder
    namespace, so no validated macro head can have one of those names. -/
theorem generatedBinderNamesAvoidRules_of_sourceRulesValid
    (rules : List (Nat × Tree)) (valid : SourceRulesValid rules) :
    GeneratedBinderNamesAvoidRules rules := by
  intro counter arity
  exact generated_prefix_targetsOfSignature_empty rules valid
    ("#%nlisp" ++ toString counter) arity 0 (generatedBinderName_hasPrefix counter)

/-- A checked program carries source validation, so every binder-renaming
    branch can obtain the generated-name exclusion directly from the program
    certificate instead of asking each caller to repeat it. -/
theorem CheckedMacroProgram.generatedBinderNamesAvoidRules
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules) :
    GeneratedBinderNamesAvoidRules rules :=
  generatedBinderNamesAvoidRules_of_sourceRulesValid rules program.sourceRulesValid

theorem RenameValuesHaveBinderForm.noMacroCandidates
    {rules : List (Nat × Tree)} {renames : Renames}
    (avoid : GeneratedBinderNamesAvoidRules rules)
    (binderForm : RenameValuesHaveBinderForm renames)
    (sourceHead replacement : Atom)
    (found : lookup sourceHead.name renames = some replacement) (arity : Nat) :
    targetsOfSignature replacement.name arity 0 rules = [] := by
  change ∀ (counter arity : Nat),
    targetsOfSignature ("#%nlisp" ++ toString counter) arity 0 rules = [] at avoid
  obtain ⟨counter, nameShape, _tokenShape⟩ := binderForm sourceHead.name replacement found
  rw [nameShape]
  exact avoid counter arity

/-- The two copy consequences consumed by the rank-block proof, stated
    directly so binder-aware recursive proofs need not force their results
    through `ShapePreservingTreeCopy`. -/
def CopyRankRelevantAtAllFuels (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (tree : Tree) : Prop :=
  ∀ {rules : List (Nat × Tree)}, GeneratedBinderNamesAvoidRules rules →
    ∀ fuel (renames : Renames) (fresh : Nat) (copied : Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst) tree →
      copyWithMacros macros fuel copyOrigin holes renames fresh tree =
        some (copied, final) →
      (∀ outputHead, copied = .atom outputHead →
        ∃ sourceHead, tree = .atom sourceHead) ∧
      ListSubbag (callsFrontier rules copied) (callsFrontier rules tree)

/-- The same invariant specialized to one checked rule table. This form is
    compositional for syntax-directed recursive proofs whose dispatch facts
    depend on the actual macro names and signatures. -/
def CopyRankRelevantForRules (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (rules : List (Nat × Tree)) (tree : Tree) : Prop :=
  ∀ (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    fuel (renames : Renames) (fresh : Nat) (copied : Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst) tree →
      copyWithMacros macros fuel copyOrigin holes renames fresh tree =
        some (copied, final) →
      (∀ outputHead, copied = .atom outputHead →
        ∃ sourceHead, tree = .atom sourceHead) ∧
      ListSubbag (callsFrontier rules copied) (callsFrontier rules tree)

theorem copyRankRelevantForRules_of_atAllFuels
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {rules : List (Nat × Tree)} {tree : Tree}
    (safe : CopyRankRelevantAtAllFuels macros copyOrigin holes tree) :
    CopyRankRelevantForRules macros copyOrigin holes rules tree := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  exact safe generatedAvoid fuel renames fresh copied final binderForm noHoles accepted

theorem binder_success_preserves_binderForm
    (holes : Holes) (renames : Renames) (fresh : Nat) (source : Atom)
    (copied : Tree) (finalRenames : Renames) (final : Nat)
    (previous : RenameValuesHaveBinderForm renames)
    (accepted : binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    RenameValuesHaveBinderForm finalRenames := by
  obtain ⟨generated, copiedShape, nameShape, namesShape, _finalShape⟩ :=
    binder_success_generated_name holes renames fresh source copied finalRenames final accepted
  have counterFacts := binder_success_counter holes renames fresh (.atom source)
    copied finalRenames final accepted
  obtain ⟨counterAtom, counterCopied, counterFinal, counterToken⟩ := counterFacts
  have generatedEq : generated = counterAtom :=
    Tree.atom.inj (copiedShape.symm.trans counterCopied)
  have tokenShape : generated.token = 3 * (fresh + 1) + 2 := by
    rw [generatedEq, counterToken, counterFinal]
  rw [namesShape]
  intro key replacement found
  by_cases same : key = source.name
  · subst key
    have replacementEq : generated = replacement :=
      (Option.some.inj (by simpa [lookup] using found.symm)).symm
    subst replacement
    exact ⟨fresh + 1, nameShape, tokenShape⟩
  · simp only [lookup, if_neg same] at found
    exact previous key replacement found

/-- Parameter-list copying preserves the exact generated-name and token
    invariant, including when several binders extend one rename environment. -/
theorem copyParameters_success_preserves_binderForm (fuel : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (parameters copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (previous : RenameValuesHaveBinderForm renames)
    (accepted : copyParameters fuel holes renames fresh parameters =
      some (copied, finalRenames, final)) :
    RenameValuesHaveBinderForm finalRenames := by
  induction fuel generalizing holes renames fresh parameters copied finalRenames final with
  | zero => simp [copyParameters, operations] at accepted
  | succ fuel ih =>
      cases parameters with
      | nil =>
          simp only [copyParameters, operations] at accepted
          have pairEq := Option.some.inj accepted
          have namesEq : renames = finalRenames :=
            congrArg (fun result : List Tree × Renames × Nat => result.2.1) pairEq
          subst finalRenames
          exact previous
      | cons parameter tail =>
          cases parameter with
          | atom atom => simp [copyParameters, operations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [copyParameters, operations] at accepted
              | cons name rest =>
                  cases rest with
                  | nil => simp [copyParameters, operations] at accepted
                  | cons typ rest =>
                      cases rest with
                      | cons extra _ => simp [copyParameters, operations] at accepted
                      | nil =>
                          simp only [copyParameters, operations] at accepted
                          generalize binderResult : binder holes renames fresh name = binderOption at accepted
                          cases binderOption with
                          | none => simp [binderResult] at accepted
                          | some result =>
                              rcases result with ⟨nameCopy, names, next⟩
                              generalize tailResult : (operations [] fuel).copyParameters
                                  holes names next tail = tailOption at accepted
                              cases tailOption with
                              | none => simp [binderResult, tailResult] at accepted
                              | some tailCopy =>
                                  rcases tailCopy with ⟨outputs, endNames, endCounter⟩
                                  have outputNamesEq : endNames = finalRenames := by
                                    have tupleEq : (.list [nameCopy, typ] :: outputs,
                                        endNames, endCounter) =
                                        (copied, finalRenames, final) := by
                                      simpa [binderResult, tailResult] using accepted
                                    exact congrArg
                                      (fun result : List Tree × Renames × Nat => result.2.1)
                                      tupleEq
                                  simp [binderResult, tailResult] at accepted
                                  subst finalRenames
                                  have tailAccepted : copyParameters fuel holes names next tail =
                                      some (outputs, endNames, endCounter) := by
                                    change (operations [] fuel).copyParameters holes names next tail = _
                                    exact tailResult
                                  cases name with
                                  | atom source =>
                                      have binderAccepted : binder holes renames fresh (.atom source) =
                                          some (nameCopy, names, next) := by
                                        simpa [binderResult]
                                      have binderInvariant := binder_success_preserves_binderForm
                                        holes renames fresh source nameCopy names next previous
                                        binderAccepted
                                      exact ih holes names next tail outputs endNames endCounter
                                        binderInvariant tailAccepted
                                  | list items => simp [binder] at binderResult

/-- Pattern-copy binder sequences preserve the same exact invariant. This
    covers constructor-pattern binders in match cases. -/
theorem copyPatternWithMacros_success_preserves_binderForm
    (macros : List String) (fuel : Nat) (holes : Holes)
    (renames : Renames) (fresh : Nat) (pattern copied : List Tree)
    (finalRenames : Renames) (final : Nat)
    (previous : RenameValuesHaveBinderForm renames)
    (accepted : copyPatternWithMacros macros fuel holes renames fresh pattern =
      some (copied, finalRenames, final)) :
    RenameValuesHaveBinderForm finalRenames := by
  induction fuel generalizing holes renames fresh pattern copied finalRenames final with
  | zero => simp [copyPatternWithMacros, operations] at accepted
  | succ fuel ih =>
      cases pattern with
      | nil =>
          simp only [copyPatternWithMacros, operations] at accepted
          have pairEq := Option.some.inj accepted
          have namesEq : renames = finalRenames :=
            congrArg (fun result : List Tree × Renames × Nat => result.2.1) pairEq
          subst finalRenames
          exact previous
      | cons head tail =>
          simp only [copyPatternWithMacros, operations] at accepted
          generalize binderResult : binder holes renames fresh head = binderOption at accepted
          cases binderOption with
          | none => simp [binderResult] at accepted
          | some result =>
              rcases result with ⟨headCopy, names, next⟩
              generalize tailResult : (operations macros fuel).copyPattern
                  holes names next tail = tailOption at accepted
              cases tailOption with
              | none => simp [binderResult, tailResult] at accepted
              | some tailCopy =>
                  rcases tailCopy with ⟨outputs, endNames, endCounter⟩
                  have outputNamesEq : endNames = finalRenames := by
                    have tupleEq : (headCopy :: outputs, endNames, endCounter) =
                        (copied, finalRenames, final) := by
                      simpa [binderResult, tailResult] using accepted
                    exact congrArg
                      (fun result : List Tree × Renames × Nat => result.2.1) tupleEq
                  simp [binderResult, tailResult] at accepted
                  subst finalRenames
                  have tailAccepted : copyPatternWithMacros macros fuel holes names next tail =
                      some (outputs, endNames, endCounter) := by
                    change (operations macros fuel).copyPattern holes names next tail = _
                    exact tailResult
                  cases head with
                  | atom source =>
                      have binderAccepted : binder holes renames fresh (.atom source) =
                          some (headCopy, names, next) := by
                        simpa [binderResult]
                      have binderInvariant := binder_success_preserves_binderForm
                        holes renames fresh source headCopy names next previous binderAccepted
                      exact ih holes names next tail outputs endNames endCounter
                        binderInvariant tailAccepted
                  | list items => simp [binder] at binderResult

/-- Let-binding copies preserve the binder invariant across initializer copies
    and subsequent binding rows. -/
theorem copyBindings_success_preserves_binderForm (macros : List String) (fuel origin : Nat)
    (holes : Holes) (outside names : Renames) (fresh : Nat)
    (bindings copied : List Tree) (finalNames : Renames) (final : Nat)
    (previous : RenameValuesHaveBinderForm names)
    (accepted : copyBindingsWithMacros macros fuel origin holes outside names fresh bindings =
      some (copied, finalNames, final)) :
    RenameValuesHaveBinderForm finalNames := by
  induction fuel generalizing origin holes outside names fresh bindings copied finalNames final with
  | zero => simp [copyBindingsWithMacros, operations] at accepted
  | succ fuel ih =>
      cases bindings with
      | nil =>
          simp only [copyBindingsWithMacros, operations] at accepted
          have pairEq := Option.some.inj accepted
          have namesEq : names = finalNames :=
            congrArg (fun result : List Tree × Renames × Nat => result.2.1) pairEq
          subst finalNames
          exact previous
      | cons binding tail =>
          cases binding with
          | atom atom => simp [copyBindingsWithMacros, operations] at accepted
          | list fields =>
              cases fields with
              | nil => simp [copyBindingsWithMacros, operations] at accepted
              | cons first rest =>
                  cases first with
                  | atom atom => simp [copyBindingsWithMacros, operations] at accepted
                  | list binderFields =>
                      cases binderFields with
                      | nil => simp [copyBindingsWithMacros, operations] at accepted
                      | cons name binderRest =>
                          cases binderRest with
                          | nil => simp [copyBindingsWithMacros, operations] at accepted
                          | cons typ binderExtra =>
                              cases binderExtra with
                              | cons extra _ => simp [copyBindingsWithMacros, operations] at accepted
                              | nil =>
                                  cases rest with
                                  | nil => simp [copyBindingsWithMacros, operations] at accepted
                                  | cons value restExtra =>
                                      cases restExtra with
                                      | cons extra _ => simp [copyBindingsWithMacros, operations] at accepted
                                      | nil =>
                                          simp only [copyBindingsWithMacros, operations] at accepted
                                          generalize binderResult : binder holes names fresh name =
                                            binderOption at accepted
                                          cases binderOption with
                                          | none => simp [binderResult] at accepted
                                          | some result =>
                                              rcases result with ⟨nameCopy, names', next⟩
                                              generalize valueResult : (operations macros fuel).copy
                                                origin holes outside next value = valueOption at accepted
                                              cases valueOption with
                                              | none => simp [binderResult, valueResult] at accepted
                                              | some valuePair =>
                                                  rcases valuePair with ⟨valueCopy, afterValue⟩
                                                  generalize tailResult : (operations macros fuel).copyBindings
                                                    origin holes outside names' afterValue tail = tailOption at accepted
                                                  cases tailOption with
                                                  | none => simp [binderResult, valueResult,
                                                      tailResult] at accepted
                                                  | some tailCopy =>
                                                      rcases tailCopy with ⟨outputs, endNames,
                                                        endCounter⟩
                                                      have outputNamesEq : endNames = finalNames := by
                                                        have tupleEq :
                                                            (.list [.list [nameCopy, typ], valueCopy] :: outputs,
                                                              endNames, endCounter) =
                                                              (copied, finalNames, final) := by
                                                          simpa [binderResult, valueResult,
                                                            tailResult] using accepted
                                                        exact congrArg
                                                          (fun result : List Tree × Renames × Nat =>
                                                            result.2.1) tupleEq
                                                      simp [binderResult, valueResult, tailResult] at accepted
                                                      subst finalNames
                                                      have tailAccepted : copyBindingsWithMacros macros fuel origin holes
                                                          outside names' afterValue tail =
                                                            some (outputs, endNames, endCounter) := by
                                                        change (operations macros fuel).copyBindings
                                                          origin holes outside names' afterValue tail = _
                                                        exact tailResult
                                                      cases name with
                                                      | atom source =>
                                                          have binderAccepted : binder holes names fresh
                                                              (.atom source) = some (nameCopy, names', next) := by
                                                            simpa [binderResult]
                                                          have binderInvariant := binder_success_preserves_binderForm
                                                            holes names fresh source nameCopy names' next
                                                            previous binderAccepted
                                                          exact ih origin holes outside names' afterValue tail
                                                            outputs endNames endCounter binderInvariant
                                                            tailAccepted
                                                      | list items => simp [binder] at binderResult

/-- A generated lexical name cannot introduce a spurious macro call in a
    copied neutral subtree when every rule passed source validation. -/
theorem generated_renames_no_macro_candidates (rules : List (Nat × Tree))
    (valid : ∀ owner rule, (owner, rule) ∈ rules → sourceAtomsValid rule = true)
    (renames : Renames) (generated : RenameValuesGenerated renames)
    (sourceHead replacement : Atom)
    (found : lookup sourceHead.name renames = some replacement) (arity : Nat) :
    targetsOfSignature replacement.name arity 0 rules = [] := by
  exact generated_prefix_targetsOfSignature_empty rules valid replacement.name arity 0
    (generated sourceHead.name replacement found)

/-- The rename-collision premise in the neutral-copy graph theorem follows
    from source validation and the copier's reserved-name invariant. -/
theorem CounterNeutralTreeCopies.staticCall_graphRows_rank_edge_of_generated_renames
    {graphFuel : Nat} {rules : List (Nat × Tree)} {macros : List String}
    {copyOrigin index : Nat} {holes : Holes} {renames : Renames}
    {source copied template rule : Tree} {tail : List (Nat × Tree)}
    {target : Nat} {dependencies : List Nat} {edges : List Edge} {ranks : List Nat}
    (copies : CounterNeutralTreeCopies macros copyOrigin holes renames source copied)
    (validRules : ∀ owner rule, (owner, rule) ∈ rules → sourceAtomsValid rule = true)
    (renameValuesGenerated : RenameValuesGenerated renames)
    (copiedCall : StaticCall rules [] copied target)
    (sourceTemplate : TreeSubtree source template)
    (parsed : parameters rule = some (holes.map Prod.fst, template))
    (dependencyCheck : calls graphFuel rules (holes.map Prod.fst) template =
      some dependencies)
    (graphAccepted : graphRows graphFuel rules index
      ((copyOrigin, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  apply copies.staticCall_graphRows_rank_edge
  · intro sourceHead replacement found arity
    exact generated_renames_no_macro_candidates rules validRules renames
      renameValuesGenerated sourceHead replacement found arity
  · exact copiedCall
  · exact sourceTemplate
  · exact parsed
  · exact dependencyCheck
  · exact graphAccepted
  · exact ranksAccepted

/-- A successful lambda copy exposes a single recursively copied body, and
    every static call in that copied neutral body lifts back to the source
    body under the lambda's hole set. This packages the ordinary-tree copy
    theorem with the lambda dispatch decomposition; callers still provide
    the no-generated-name-collision fact for the returned binder renames. -/
theorem copyWithMacros_lambda_body_staticCall_lifts
    (rules : List (Nat × Tree)) (macros : List String)
    (fuel origin fresh final : Nat) (holes : Holes) (renames : Renames)
    (lambdaHead : Atom) (parameters : List Tree) (result body copied : Tree)
    (originalNames : List String)
    (lambdaForm : lambdaHead.name = "lambda")
    (lambdaNotMacro : macros.contains lambdaHead.name = false)
    (lambdaNotHole : (lookup lambdaHead.name holes).isNone = true)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree macros body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom lambdaHead, .list parameters, result, body]) = some (copied, final)) :
    ∃ copiedParameters nextRenames next copiedBody,
      (operations macros fuel).copyParameters holes renames fresh parameters =
        some (copiedParameters, nextRenames, next) ∧
      (operations macros fuel).copy origin holes nextRenames next body =
        some (copiedBody, final) ∧
      copied = .list [.atom lambdaHead, .list copiedParameters, result, copiedBody] ∧
      ∀ target, StaticCall rules [] copiedBody target →
        StaticCall rules (holes.map Prod.fst) body target := by
  obtain ⟨copiedParameters, nextRenames, next, copiedBody,
      parametersAccepted, bodyAccepted, copiedShape⟩ :=
    copyWithMacros_lambda_parts macros fuel origin fresh final holes renames lambdaHead
      parameters result body copied originalNames lambdaForm lambdaNotMacro lambdaNotHole
      parameterNamesMatch parametersDistinct accepted
  have nextRenamesBinderForm := copyParametersWithMacros_success_preserves_binderForm
    macros fuel holes renames fresh parameters copiedParameters nextRenames next
    renamesBinderForm parametersAccepted
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
    fuel origin next holes nextRenames copiedBody final bodyAccepted
  refine ⟨copiedParameters, nextRenames, next, copiedBody, parametersAccepted,
    bodyAccepted, copiedShape, ?_⟩
  intro target copiedCall
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name nextRenames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
      nextRenamesBinderForm sourceHead replacement found arity
  exact bodyCopies.staticCall_lifts_avoiding_renamed
    noRenamedCandidates target copiedCall

/-- The let dispatcher has the same static-call lifting property after its
    binding phase has extended the rename environment. Initializer copies are
    reflected in the returned environment/counter by `copyWithMacros_let_parts`;
    the body proof then uses the same recursive neutral-copy relation. -/
theorem copyWithMacros_let_body_staticCall_lifts
    (rules : List (Nat × Tree)) (macros : List String)
    (fuel origin fresh final : Nat) (holes : Holes) (renames : Renames)
    (letHead : Atom) (bindings : List Tree) (body copied : Tree)
    (originalNames : List String)
    (letForm : letHead.name = "let")
    (letNotMacro : macros.contains letHead.name = false)
    (letNotHole : (lookup letHead.name holes).isNone = true)
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree macros body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom letHead, .list bindings, body]) = some (copied, final)) :
    ∃ copiedBindings nextRenames next copiedBody,
      (operations macros fuel).copyBindings origin holes renames renames fresh bindings =
        some (copiedBindings, nextRenames, next) ∧
      (operations macros fuel).copy origin holes nextRenames next body =
        some (copiedBody, final) ∧
      copied = .list [.atom letHead, .list copiedBindings, copiedBody] ∧
      ∀ target, StaticCall rules [] copiedBody target →
        StaticCall rules (holes.map Prod.fst) body target := by
  obtain ⟨copiedBindings, nextRenames, next, copiedBody,
      bindingsAccepted, bodyAccepted, copiedShape⟩ :=
    copyWithMacros_let_parts macros fuel origin fresh final holes renames letHead bindings
      body copied originalNames letForm letNotMacro letNotHole bindingNamesMatch
      bindingsDistinct accepted
  have nextRenamesBinderForm := copyBindings_success_preserves_binderForm
    macros fuel origin holes renames renames fresh bindings copiedBindings nextRenames next
    renamesBinderForm bindingsAccepted
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
    fuel origin next holes nextRenames copiedBody final bodyAccepted
  refine ⟨copiedBindings, nextRenames, next, copiedBody, bindingsAccepted,
    bodyAccepted, copiedShape, ?_⟩
  intro target copiedCall
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name nextRenames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
      nextRenamesBinderForm sourceHead replacement found arity
  exact bodyCopies.staticCall_lifts_avoiding_renamed
    noRenamedCandidates target copiedCall

/-- A match scrutinee is copied before case patterns introduce local
    renamings. Its copied calls therefore lift to the source scrutinee under
    the original rename environment, while the successful dispatcher result
    still exposes the subsequent case-copy phase. -/
theorem copyWithMacros_match_scrutinee_staticCall_lifts
    (rules : List (Nat × Tree)) (macros : List String)
    (fuel origin fresh final : Nat) (holes : Holes) (renames : Renames)
    (matchHead : Atom) (scrutineeItems : List Tree) (caseBody copied : Tree)
    (matchForm : matchHead.name = "match")
    (matchNotMacro : macros.contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name holes).isNone = true)
    (scrutineeSafe : CounterNeutralTree macros (.list scrutineeItems))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom matchHead, .list scrutineeItems, caseBody]) = some (copied, final)) :
    ∃ copiedScrutinee afterScrutinee copiedCases,
      (operations macros fuel).copy origin holes renames fresh (.list scrutineeItems) =
        some (copiedScrutinee, afterScrutinee) ∧
      (operations macros fuel).copyCases origin holes renames afterScrutinee [caseBody] =
        some (copiedCases, final) ∧
      copied = .list (.atom matchHead :: copiedScrutinee :: copiedCases) ∧
      ∀ target, StaticCall rules [] copiedScrutinee target →
        StaticCall rules (holes.map Prod.fst) (.list scrutineeItems) target := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, copiedShape⟩ :=
    copyWithMacros_match_default_parts macros fuel origin fresh final holes renames matchHead
      scrutineeItems caseBody copied matchForm matchNotMacro matchNotHole accepted
  have scrutineeCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros
    (.list scrutineeItems) scrutineeSafe fuel origin fresh holes renames copiedScrutinee
    afterScrutinee scrutineeAccepted
  refine ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeAccepted,
    casesAccepted, copiedShape, ?_⟩
  intro target copiedCall
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
      renamesBinderForm sourceHead replacement found arity
  exact scrutineeCopies.staticCall_lifts_avoiding_renamed
    noRenamedCandidates target copiedCall

/-- At any validated default-case position, a successful case scan exposes
    the body copy performed in the current rename environment. Calls in a
    neutral default body therefore recover to that exact source body, even
    when earlier sibling cases have already advanced the fresh counter. -/
theorem copyCasesWithMacros_default_body_staticCall_lifts
    (rules : List (Nat × Tree)) (macros : List String)
    (fuel origin fresh final : Nat) (holes : Holes) (renames : Renames)
    (before : List Tree) (body : Tree) (suffix copiedCases : List Tree)
    (beforeValid : CaseRows before)
    (bodySafe : CounterNeutralTree macros body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyCasesWithMacros macros (fuel + before.length + 1) origin holes renames
      fresh (before ++ .list [.list [], body] :: suffix) = some (copiedCases, final)) :
    ∃ bodyFresh copiedBody afterBody,
      (operations macros fuel).copy origin holes renames bodyFresh body =
        some (copiedBody, afterBody) ∧
      ∀ target, StaticCall rules [] copiedBody target →
        StaticCall rules (holes.map Prod.fst) body target := by
  obtain ⟨bodyFresh, copiedBody, afterBody, bodyAccepted⟩ :=
    copyCasesWithMacros_extract_default macros fuel origin fresh final holes renames before
      body suffix copiedCases beforeValid accepted
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
    fuel origin bodyFresh holes renames copiedBody afterBody bodyAccepted
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
      renamesBinderForm sourceHead replacement found arity
  exact ⟨bodyFresh, copiedBody, afterBody, bodyAccepted,
    fun target copiedCall => bodyCopies.staticCall_lifts_avoiding_renamed
      noRenamedCandidates target copiedCall⟩

/-- The corresponding recovery theorem for a nonempty match pattern. The
    body is copied under the environment returned by `copyPattern`, so the
    collision premise is stated for that resulting local rename map. -/
theorem copyCasesWithMacros_pattern_body_staticCall_lifts
    (rules : List (Nat × Tree)) (macros : List String)
    (fuel origin fresh final : Nat) (holes : Holes) (renames : Renames)
    (before : List Tree) (constructor : Tree) (parameters : List Tree)
    (body : Tree) (suffix copiedCases : List Tree)
    (beforeValid : CaseRows before) (originalNames : List String)
    (namesMatch : patternNames parameters = some originalNames)
    (namesDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree macros body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyCasesWithMacros macros (fuel + before.length + 1) origin holes renames
      fresh (before ++ .list [.list (constructor :: parameters), body] :: suffix) =
        some (copiedCases, final)) :
    ∃ freshAt copiedParameters localNames afterPattern copiedBody afterBody,
      (operations macros fuel).copyPattern holes renames freshAt parameters =
        some (copiedParameters, localNames, afterPattern) ∧
      (operations macros fuel).copy origin holes localNames afterPattern body =
        some (copiedBody, afterBody) ∧
      ∀ target, StaticCall rules [] copiedBody target →
        StaticCall rules (holes.map Prod.fst) body target := by
  obtain ⟨freshAt, copiedParameters, localNames, afterPattern, copiedBody, afterBody,
      patternAccepted, bodyAccepted⟩ :=
    copyCasesWithMacros_extract_pattern macros fuel origin fresh final holes renames before
      constructor parameters body suffix copiedCases beforeValid originalNames namesMatch
      namesDistinct accepted
  have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
    fuel origin afterPattern holes localNames copiedBody afterBody bodyAccepted
  have localNamesBinderForm := copyPatternWithMacros_success_preserves_binderForm
    macros fuel holes renames freshAt parameters copiedParameters localNames afterPattern
    renamesBinderForm patternAccepted
  have noRenamedCandidates : ∀ (sourceHead replacement : Atom),
      lookup sourceHead.name localNames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
    intro sourceHead replacement found arity
    exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
      localNamesBinderForm sourceHead replacement found arity
  exact ⟨freshAt, copiedParameters, localNames, afterPattern, copiedBody, afterBody,
    patternAccepted, bodyAccepted, fun target copiedCall =>
      bodyCopies.staticCall_lifts_avoiding_renamed noRenamedCandidates target copiedCall⟩

/-- With fuel above the syntax-size bound, `callsMany` decomposes over a
    concatenation into the same ordered candidate lists as separate scans.
    Fuel is intentionally constrained: the recursive scanner consumes fuel
    while walking list siblings, but successful outputs are stable across
    sufficient fuel by `calls_targets_unique`. -/
theorem callsMany_append_sufficient (fuel : Nat) (rules : List (Nat × Tree))
    (holes : List String) (left right : List Tree)
    (enough : 2 * treeListNodeCount (left ++ right) < fuel) :
    ∃ leftTargets rightTargets,
      callsMany fuel rules holes left = some leftTargets ∧
      callsMany fuel rules holes right = some rightTargets ∧
      callsMany fuel rules holes (left ++ right) = some (leftTargets ++ rightTargets) := by
  induction fuel generalizing left right with
  | zero => omega
  | succ fuel ih =>
      cases left with
      | nil =>
          obtain ⟨rightTargets, rightAccepted⟩ :=
            (calls_sufficient_fuel (fuel + 1)).2 rules holes right (by simpa using enough)
          refine ⟨[], rightTargets, ?_, rightAccepted, ?_⟩
          · simp [callsMany, callOperations]
          · simpa [callsMany, callOperations]
      | cons head tail =>
          have enough' : 2 * (treeNodeCount head + treeListNodeCount (tail ++ right)) < fuel + 1 := by
            change 2 * (treeNodeCount head + treeListNodeCount (tail ++ right)) < fuel + 1
            exact enough
          have enoughTail : 2 * treeListNodeCount (tail ++ right) < fuel := by
            have headPositive : 0 < treeNodeCount head := by
              cases head <;> simp [treeNodeCount]
            omega
          have headEnough : 2 * treeNodeCount head ≤ fuel := by
            have tailNonnegative := Nat.zero_le (treeListNodeCount (tail ++ right))
            omega
          obtain ⟨headTargets, headAccepted⟩ :=
            (calls_sufficient_fuel fuel).1 rules holes head headEnough
          obtain ⟨tailTargets, rightTargets, tailAccepted, rightAccepted,
              tailRightAccepted⟩ := ih tail right enoughTail
          have leftAccepted : callsMany (fuel + 1) rules holes (head :: tail) =
              some (headTargets ++ tailTargets) := by
            have headAccepted' : (callOperations fuel).calls rules holes head =
                some headTargets := by simpa [calls] using headAccepted
            have tailAccepted' : (callOperations fuel).callsMany rules holes tail =
                some tailTargets := by simpa [callsMany] using tailAccepted
            simp only [callsMany, callOperations]
            rw [headAccepted', tailAccepted']
          have headPositive : 0 < treeNodeCount head := by
            cases head <;> simp [treeNodeCount]
          obtain ⟨rightFullTargets, rightFullAccepted⟩ :=
            (calls_sufficient_fuel (fuel + 1)).2 rules holes right (by
              rw [treeListNodeCount_append] at enough'
              have tailNonnegative := Nat.zero_le (treeListNodeCount tail)
              omega)
          have rightSame : rightFullTargets = rightTargets :=
            (calls_targets_unique (fuel + 1)).2 fuel rules holes right
              rightFullTargets rightTargets rightFullAccepted rightAccepted
          have fullAccepted : callsMany (fuel + 1) rules holes (head :: (tail ++ right)) =
              some (headTargets ++ (tailTargets ++ rightTargets)) := by
            have headAccepted' : (callOperations fuel).calls rules holes head =
                some headTargets := by simpa [calls] using headAccepted
            have tailRightAccepted' : (callOperations fuel).callsMany rules holes
                (tail ++ right) = some (tailTargets ++ rightTargets) := by
              simpa [callsMany] using tailRightAccepted
            simp only [callsMany, callOperations]
            rw [headAccepted', tailRightAccepted']
          have rightAtFullFuel : callsMany (fuel + 1) rules holes right = some rightTargets := by
            rw [← rightSame]
            exact rightFullAccepted
          have leftAtFullFuel : callsMany (fuel + 1) rules holes (head :: tail) =
              some (headTargets ++ tailTargets) := leftAccepted
          have fullAtFullFuel : callsMany (fuel + 1) rules holes (head :: (tail ++ right)) =
              some ((headTargets ++ tailTargets) ++ rightTargets) := by
            simpa [List.append_assoc] using fullAccepted
          exact ⟨headTargets ++ tailTargets, rightTargets, leftAtFullFuel,
            rightAtFullFuel, by simpa [List.cons_append] using fullAtFullFuel⟩

/-- Split a sufficiently fueled call scan around one selected list element.
    The returned prefix and suffix retain all sibling candidate occurrences. -/
theorem callsMany_three_segment (fuel : Nat) (rules : List (Nat × Tree))
    (holes : List String) (before : List Tree) (item : Tree) (after : List Tree)
    (enough : 2 * treeListNodeCount (before ++ item :: after) < fuel) :
    ∃ preTargets focus suffix,
      callsMany fuel rules holes before = some preTargets ∧
      callsMany fuel rules holes [item] = some focus ∧
      callsMany fuel rules holes after = some suffix ∧
      callsMany fuel rules holes (before ++ item :: after) =
        some (preTargets ++ focus ++ suffix) := by
  have enoughRest : 2 * treeListNodeCount (item :: after) < fuel := by
    rw [treeListNodeCount_append] at enough
    have beforeNonnegative := Nat.zero_le (treeListNodeCount before)
    omega
  obtain ⟨preTargets, rest, preAccepted, restAccepted, wholeAccepted⟩ :=
    callsMany_append_sufficient fuel rules holes before (item :: after) enough
  obtain ⟨focus, suffix, focusAccepted, suffixAccepted, restEq⟩ :=
    callsMany_append_sufficient fuel rules holes [item] after enoughRest
  have focusAtSingleton : callsMany fuel rules holes [item] = some focus := focusAccepted
  have restEq' : rest = focus ++ suffix := by
    have restAccepted' : callsMany fuel rules holes (item :: after) = some rest := restAccepted
    have selectedAccepted' : callsMany fuel rules holes (item :: after) =
        some (focus ++ suffix) := by simpa using restEq
    exact Option.some.inj (restAccepted'.symm.trans selectedAccepted')
  have wholeEq : callsMany fuel rules holes (before ++ item :: after) =
      some (preTargets ++ focus ++ suffix) := by
    rw [restEq'] at wholeAccepted
    simpa [List.append_assoc] using wholeAccepted
  exact ⟨preTargets, focus, suffix, preAccepted, focusAtSingleton, suffixAccepted, wholeEq⟩

theorem callsMany_singleton_succ (fuel : Nat) (rules : List (Nat × Tree))
    (holes : List String) (tree : Tree) :
    callsMany (fuel + 1) rules holes [tree] = calls fuel rules holes tree := by
  cases fuel with
  | zero => simp [callsMany, calls, callOperations]
  | succ fuel =>
      change (match (callOperations (fuel + 1)).calls rules holes tree with
        | none => none
        | some headCalls =>
            match (callOperations (fuel + 1)).callsMany rules holes [] with
            | none => none
            | some tailCalls => some (headCalls ++ tailCalls)) =
        (callOperations (fuel + 1)).calls rules holes tree
      have emptyAccepted : (callOperations (fuel + 1)).callsMany rules holes [] =
          some [] := rfl
      rw [emptyAccepted]
      cases result : (callOperations (fuel + 1)).calls rules holes tree <;> simp [result]

theorem callsMany_singleton_eq_callsFrontier (fuel : Nat)
    (rules : List (Nat × Tree)) (tree : Tree)
    (enough : 2 * treeNodeCount tree < fuel) :
    callsMany fuel rules [] [tree] = some (callsFrontier rules tree) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      obtain ⟨targets, accepted⟩ :=
        (calls_sufficient_fuel fuel).1 rules [] tree (by omega)
      have canonical := callsFrontier_eq_of_success rules tree fuel targets accepted
      rw [callsMany_singleton_succ, canonical]
      exact accepted

/-- A list node scan consists of its own possible call candidates followed by
    the calls found in its children. Keeping the root block explicit is
    necessary when transporting a frontier replacement through list context. -/
theorem calls_list_node_succ (fuel : Nat) (rules : List (Nat × Tree))
    (holes : List String) (items : List Tree) :
    calls (fuel + 1) rules holes (.list items) =
      (callsMany fuel rules holes items).map
        (fun nested => callsRootCandidates rules holes items ++ nested) := by
  cases items with
  | nil =>
      cases nested : (callOperations fuel).callsMany rules holes [] <;>
        simp [calls, callsMany, callOperations, callsRootCandidates, nested]
  | cons first rest =>
      cases first with
      | atom head =>
          cases nested : (callOperations fuel).callsMany rules holes
              (.atom head :: rest) with
          | none => simp [calls, callsMany, callOperations, callsRootCandidates, nested]
          | some values =>
              by_cases isHole : head.name ∈ holes
              · simp [calls, callsMany, callOperations, callsRootCandidates,
                  nested, isHole]
              · simp [calls, callsMany, callOperations, callsRootCandidates,
                  nested, isHole]
      | list children =>
          cases nested : (callOperations fuel).callsMany rules holes
              (.list children :: rest) <;>
            simp [calls, callsMany, callOperations, callsRootCandidates, nested]

noncomputable def callsFrontierMany (rules : List (Nat × Tree)) : List Tree → List Nat
  | [] => []
  | head :: tail => callsFrontier rules head ++ callsFrontierMany rules tail

theorem callsFrontierMany_append (rules : List (Nat × Tree))
    (left right : List Tree) :
    callsFrontierMany rules (left ++ right) =
      callsFrontierMany rules left ++ callsFrontierMany rules right := by
  induction left with
  | nil => simp [callsFrontierMany]
  | cons head tail ih => simp [callsFrontierMany, List.append_assoc, ih]

/-- Pointwise rank relevant certificates lift through the recursive
    copyMany operation. The copy counter may change between elements, while
    the rename environment stays fixed. -/
def CopyRankRelevantManyAtAllFuels (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (trees : List Tree) : Prop :=
  ∀ {rules : List (Nat × Tree)}, GeneratedBinderNamesAvoidRules rules →
    ∀ fuel (renames : Renames) (fresh : Nat) (copied : List Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst) (.list trees) →
      copyManyWithMacros macros fuel copyOrigin holes renames fresh trees =
        some (copied, final) →
      ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules trees)

theorem copyManyWithMacros_rankRelevant_of_pointwise
    (macros : List String) (copyOrigin : Nat) (holes : Holes) (trees : List Tree)
    (each : ∀ tree, tree ∈ trees →
      CopyRankRelevantAtAllFuels macros copyOrigin holes tree) :
    CopyRankRelevantManyAtAllFuels macros copyOrigin holes trees := by
  intro rules generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  induction fuel generalizing trees renames fresh copied final with
  | zero => simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          have pairEq : ([], fresh) = (copied, final) := by
            apply Option.some.inj
            simpa [copyManyWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst pairEq).symm
          subst copied
          simpa [callsFrontierMany] using
            (ListSubbag.nil (callsFrontierMany rules []))
      | cons head tail =>
          obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted,
              copiedEq⟩ := copyManyWithMacros_cons_parts_succ macros fuel copyOrigin
                holes renames fresh head tail copied final accepted
          have headNoHoles : NoHoleOccurrence (holes.map Prod.fst) head := by
            intro atom occurs holeMember
            exact noHoles atom
              (.inList (by simp) occurs) holeMember
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
                  holeMember
          have headFacts := each head (by simp) (rules := rules) generatedAvoid fuel renames fresh
            copiedHead middle binderForm headNoHoles headAccepted
          have tailFacts := ih (each := fun tree member => each tree
                (List.mem_cons_of_mem head member))
            renames middle copiedTail final binderForm tailNoHoles tailAccepted
          rw [copiedEq]
          simpa [callsFrontierMany] using ListSubbag.append headFacts.2 tailFacts

/-- Rank-relevant child copies lift through `copyMany` for one checked rule
    table. Unlike the generic variant above, this keeps lambda certificates
    specialized to the actual signatures that govern dispatch. -/
def CopyRankRelevantManyForRules (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (rules : List (Nat × Tree)) (trees : List Tree) : Prop :=
  ∀ (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    fuel (renames : Renames) (fresh : Nat) (copied : List Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst) (.list trees) →
      copyManyWithMacros macros fuel copyOrigin holes renames fresh trees =
        some (copied, final) →
      ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules trees)

theorem copyManyWithMacros_rankRelevantForRules_of_pointwise
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (rules : List (Nat × Tree)) (trees : List Tree)
    (each : ∀ tree, tree ∈ trees →
      CopyRankRelevantForRules macros copyOrigin holes rules tree) :
    CopyRankRelevantManyForRules macros copyOrigin holes rules trees := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  induction fuel generalizing trees renames fresh copied final with
  | zero => simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      cases trees with
      | nil =>
          have pairEq : ([], fresh) = (copied, final) := by
            apply Option.some.inj
            simpa [copyManyWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst pairEq).symm
          subst copied
          exact .nil _
      | cons head tail =>
          obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted,
              copiedEq⟩ := copyManyWithMacros_cons_parts_succ macros fuel copyOrigin
                holes renames fresh head tail copied final accepted
          have headNoHoles : NoHoleOccurrence (holes.map Prod.fst) head := by
            intro atom occurs holeMember
            exact noHoles atom (.inList (by simp) occurs) holeMember
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
                  holeMember
          have headFacts := each head (by simp) generatedAvoid fuel renames fresh
            copiedHead middle binderForm headNoHoles headAccepted
          have tailFacts := ih (each := fun tree member =>
              each tree (List.mem_cons_of_mem head member))
            renames middle copiedTail final binderForm tailNoHoles tailAccepted
          rw [copiedEq]
          simpa [callsFrontierMany] using ListSubbag.append headFacts.2 tailFacts

theorem name_mem_macroNames_of_signature
    (owner : Nat) (rule : Tree) (name : String) (arity : Nat)
    (sigEq : signature rule = some (name, arity)) :
    name ∈ macroNames [(owner, rule)] := by
  unfold signature at sigEq
  split at sigEq
  · rcases sigEq with ⟨nameEq, arityEq⟩
    simp [macroNames, List.filterMap]
  · simp at sigEq

theorem macroNames_cons_eq_append (owner : Nat) (rule : Tree)
    (tail : List (Nat × Tree)) :
    macroNames ((owner, rule) :: tail) =
      macroNames [(owner, rule)] ++ macroNames tail := by
  unfold macroNames
  simp only [List.filterMap]
  split <;> rfl

theorem targetsOfSignature_eq_nil_of_not_mem_macroNames
    (rules : List (Nat × Tree)) (name : String) (arity start : Nat)
    (notMacro : name ∉ macroNames rules) :
    targetsOfSignature name arity start rules = [] := by
  induction rules generalizing start with
  | nil => simp [targetsOfSignature]
  | cons entry tail ih =>
      rcases entry with ⟨owner, rule⟩
      by_cases sigEq : signature rule = some (name, arity)
      · have headMember := name_mem_macroNames_of_signature owner rule name arity sigEq
        have member : name ∈ macroNames ((owner, rule) :: tail) := by
          rw [macroNames_cons_eq_append]
          exact List.mem_append_of_mem_left _ headMember
        exact False.elim (notMacro member)
      · have tailNotMacro : name ∉ macroNames tail := by
          intro member
          apply notMacro
          rw [macroNames_cons_eq_append]
          exact List.mem_append_of_mem_right _ member
        simp [targetsOfSignature, sigEq, ih (start := start + 1) tailNotMacro]

private theorem contains_eq_false_iff_not_mem (name : String) (names : List String) :
    names.contains name = false ↔ name ∉ names := by
  induction names with
  | nil => simp
  | cons head tail ih =>
      by_cases equal : name == head
      · have same : name = head := (beq_iff_eq name head).mp (by simpa using equal)
        subst head
        simp [List.contains, List.elem, equal]
      · have different : name ≠ head := by
          intro same
          subst head
          simp at equal
        simp [List.contains, List.elem, equal, different, ih]

/-- The root-call part of a recursively copied list can be stated separately
    from the calls in its children. This is the explicit operator-position
    safety premise needed when rank-relevant children may change shape. -/
def CopyRootCandidatesSubbagForRules (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (rules : List (Nat × Tree)) (items : List Tree) : Prop :=
  ∀ (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    fuel (renames : Renames) (fresh : Nat) (copied : List Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst) (.list items) →
      copyWithMacros macros fuel copyOrigin holes renames fresh (.list items) =
        some (.list copied, final) →
      ListSubbag (callsRootCandidates rules [] copied)
        (callsRootCandidates rules [] items)

/-- Explicit dispatch evidence for a list shape that falls through the
    copier's special-form and literal-macro checks to `copyMany`. -/
def CopyListUsesCopyMany (macros : List String) (holes : Holes)
    (items : List Tree) : Prop :=
  ∀ (fuel origin fresh : Nat) (renames : Renames),
    (operations macros (fuel + 1)).copy origin holes renames fresh (.list items) = do
      let (copies, final) ←
        (operations macros fuel).copyMany origin holes renames fresh items
      pure (.list copies, final)

/-- The literal macro-call dispatch does not take priority for this list. -/
def CopyRootMacroDispatchFalse (macros : List String) (holes : Holes)
    (items : List Tree) : Prop :=
  match items with
  | .atom head :: _ =>
      (macros.contains head.name && (lookup head.name holes).isNone) = false
  | _ => True

/-- Boolean dispatch condition for any list shape that reaches `copyMany`.
    It follows the same outer macro precedence and list-shape cases as
    `operations`. -/
def CopyManyFallbackConditions (macros : List String) (holes : Holes)
    (items : List Tree) : Prop :=
  (match items with
   | .atom head :: _ =>
      (macros.contains head.name && (lookup head.name holes).isNone) = false
   | _ => True) ∧
  (match items with
   | [head, .list _, _, _] => named head "lambda" = false ∧ named head "match" = false
   | [head, .list _, _] => named head "let" = false ∧ named head "match" = false
   | head :: _ :: _ :: _ => named head "match" = false
   | _ => True)

theorem CopyManyFallbackConditions.match_false_of_three_or_more
    (macros : List String) (holes : Holes) (head second third : Tree)
    (tail : List Tree)
    (conditions : CopyManyFallbackConditions macros holes
      (head :: second :: third :: tail)) :
    named head "match" = false := by
  cases second <;> cases tail with
  | nil => simp_all [CopyManyFallbackConditions]
  | cons fourth rest =>
      cases rest <;> simp_all [CopyManyFallbackConditions]

/-- Exhaustive top-level classification of the list branches in `operations`.
    The proof includes the literal macro-call priority before the ordinary
    lambda, let, and match forms; every remaining shape is a `copyMany`
    fallback. -/
inductive CopyListDispatchCase (macros : List String) (holes : Holes) :
    List Tree → Prop where
  | macroCall (head : Atom) (arguments : List Tree)
      (macroGate :
        (macros.contains head.name && (lookup head.name holes).isNone) = true) :
      CopyListDispatchCase macros holes (.atom head :: arguments)
  | lambdaForm (head : Atom) (parameters : List Tree) (result body : Tree)
      (macroGateFalse :
        (macros.contains head.name && (lookup head.name holes).isNone) = false)
      (namedLambda : named (.atom head) "lambda" = true) :
      CopyListDispatchCase macros holes
        [.atom head, .list parameters, result, body]
  | letForm (head : Atom) (bindings : List Tree) (body : Tree)
      (macroGateFalse :
        (macros.contains head.name && (lookup head.name holes).isNone) = false)
      (namedLet : named (.atom head) "let" = true) :
      CopyListDispatchCase macros holes [.atom head, .list bindings, body]
  | matchRoot (head : Atom) (scrutinee firstCase : Tree) (tail : List Tree)
      (macroGateFalse :
        (macros.contains head.name && (lookup head.name holes).isNone) = false)
      (namedMatch : named (.atom head) "match" = true) :
      CopyListDispatchCase macros holes
        (.atom head :: scrutinee :: firstCase :: tail)
  | fallback (items : List Tree)
      (conditions : CopyManyFallbackConditions macros holes items) :
      CopyListDispatchCase macros holes items

private theorem bool_eq_false_of_ne_true {value : Bool}
    (notTrue : value ≠ true) : value = false := by
  cases value <;> simp_all

/-- Every list has a classification that respects the dispatch priority. -/
theorem copyListDispatchCase_total (macros : List String) (holes : Holes)
    (items : List Tree) : CopyListDispatchCase macros holes items := by
  cases items with
  | nil => exact .fallback [] (by simp [CopyManyFallbackConditions])
  | cons first rest =>
      cases first with
      | list nested =>
          cases rest with
          | nil => exact .fallback _ (by simp [CopyManyFallbackConditions])
          | cons second rest' =>
              cases rest' with
              | nil => exact .fallback _ (by
                  cases second <;> simp [CopyManyFallbackConditions, named])
              | cons third rest'' =>
                  cases rest'' with
                  | nil => exact .fallback _ (by
                      cases second <;> simp [CopyManyFallbackConditions, named])
                  | cons fourth rest''' =>
                      cases rest''' with
                      | nil => exact .fallback _ (by
                          cases second <;> simp [CopyManyFallbackConditions, named])
                      | cons fifth tail =>
                          exact .fallback _ (by
                            simp [CopyManyFallbackConditions, named])
      | atom head =>
          let gate := (macros.contains head.name && (lookup head.name holes).isNone)
          by_cases macroGate : gate = true
          · exact .macroCall head rest (by simpa [gate] using macroGate)
          · have macroGateFalse : gate = false := bool_eq_false_of_ne_true macroGate
            have macroGateFalse' :
                (macros.contains head.name && (lookup head.name holes).isNone) = false := by
              simpa [gate] using macroGateFalse
            cases rest with
            | nil => exact .fallback _ (by
                simp [CopyManyFallbackConditions, macroGateFalse'])
            | cons second rest' =>
                cases rest' with
                | nil => exact .fallback _ (by
                    simp [CopyManyFallbackConditions, macroGateFalse'])
                | cons third rest'' =>
                    cases rest'' with
                    | nil =>
                        cases second with
                        | atom secondAtom =>
                            by_cases matchBranch : named (.atom head) "match" = true
                            · exact .matchRoot head (.atom secondAtom) third []
                                macroGateFalse' matchBranch
                            · exact .fallback _ (by
                                simp [CopyManyFallbackConditions, macroGateFalse',
                                  matchBranch])
                        | list bindings =>
                            by_cases letBranch : named (.atom head) "let" = true
                            · exact .letForm head bindings third macroGateFalse' letBranch
                            · by_cases matchBranch : named (.atom head) "match" = true
                              · exact .matchRoot head (.list bindings) third []
                                  macroGateFalse' matchBranch
                              · have letFalse : named (.atom head) "let" = false :=
                                  bool_eq_false_of_ne_true letBranch
                                have matchFalse : named (.atom head) "match" = false :=
                                  bool_eq_false_of_ne_true matchBranch
                                exact .fallback _ (by
                                  simp [CopyManyFallbackConditions, macroGateFalse',
                                    letFalse, matchFalse])
                    | cons fourth rest''' =>
                        cases rest''' with
                        | nil =>
                            cases second with
                            | atom secondAtom =>
                                by_cases matchBranch :
                                    named (.atom head) "match" = true
                                · exact .matchRoot head (.atom secondAtom) third
                                    [fourth] macroGateFalse' matchBranch
                                · have matchFalse :
                                      named (.atom head) "match" = false :=
                                    bool_eq_false_of_ne_true matchBranch
                                  exact .fallback _ (by
                                    simp [CopyManyFallbackConditions, macroGateFalse',
                                      matchFalse])
                            | list parameters =>
                                by_cases lambdaBranch :
                                    named (.atom head) "lambda" = true
                                · exact .lambdaForm head parameters third fourth
                                    macroGateFalse' lambdaBranch
                                · have lambdaFalse :
                                      named (.atom head) "lambda" = false :=
                                    bool_eq_false_of_ne_true lambdaBranch
                                  by_cases matchBranch :
                                      named (.atom head) "match" = true
                                  · exact .matchRoot head (.list parameters) third
                                      [fourth] macroGateFalse' matchBranch
                                  · have matchFalse :
                                        named (.atom head) "match" = false :=
                                      bool_eq_false_of_ne_true matchBranch
                                    exact .fallback _ (by
                                      simp [CopyManyFallbackConditions, macroGateFalse',
                                        lambdaFalse, matchFalse])
                        | cons fifth tail =>
                            by_cases matchBranch :
                                named (.atom head) "match" = true
                            · exact .matchRoot head second third (fourth :: fifth :: tail)
                                macroGateFalse' matchBranch
                            · have matchFalse :
                                  named (.atom head) "match" = false :=
                                bool_eq_false_of_ne_true matchBranch
                              exact .fallback _ (by
                                simp [CopyManyFallbackConditions, macroGateFalse', matchFalse])

theorem copyListUsesCopyMany_of_dispatchSafe
    (macros : List String) (holes : Holes) (items : List Tree)
    (dispatchSafe : CopyManyFallbackConditions macros holes items) :
    CopyListUsesCopyMany macros holes items := by
  intro fuel origin fresh renames
  cases items with
  | nil => simp [CopyListUsesCopyMany, operations]
  | cons first tail =>
      cases first with
      | list nested =>
          cases tail with
          | nil => simp only [operations] at *
          | cons second tail =>
              cases tail with
              | nil => simp only [operations] at *
              | cons third tail =>
                  cases tail with
                  | nil =>
                      simp only [operations] at *
                      cases second <;> simp_all [CopyManyFallbackConditions, named]
                  | cons fourth tail =>
                      cases tail with
                      | nil =>
                          simp only [operations] at *
                          cases second <;> simp_all [CopyManyFallbackConditions, named]
                      | cons fifth tail => simp only [operations] at *; simp_all [CopyManyFallbackConditions, named]
      | atom head =>
          cases tail with
          | nil => simp only [operations] at *; simp_all [CopyManyFallbackConditions, named]
          | cons second tail =>
              cases tail with
              | nil => simp only [operations] at *; simp_all [CopyManyFallbackConditions, named]
              | cons third tail =>
                  cases tail with
                  | nil =>
                      simp only [operations] at *
                      cases second <;> simp_all [CopyManyFallbackConditions, named]
                  | cons fourth tail =>
                      cases tail with
                      | nil =>
                          simp only [operations] at *
                          cases second <;> simp_all [CopyManyFallbackConditions, named]
                      | cons fifth tail =>
                          simp only [operations] at *
                          simp_all [CopyManyFallbackConditions, named]

/-- Lists with fewer than three elements always use the ordinary recursive
    list copier, provided the outer literal-macro dispatch is inactive. -/
theorem copyListUsesCopyMany_of_shortList
    (macros : List String) (holes : Holes) (items : List Tree)
    (short : items.length ≤ 2)
    (macroDispatchFalse : CopyRootMacroDispatchFalse macros holes items) :
    CopyListUsesCopyMany macros holes items := by
  intro fuel origin fresh renames
  cases items with
  | nil => simp [CopyListUsesCopyMany, operations]
  | cons first rest =>
      cases rest with
      | nil =>
          cases first with
          | atom head =>
              have gateFalse := macroDispatchFalse
              simp [CopyRootMacroDispatchFalse] at gateFalse
              have gateFalseBool :
                  (macros.contains head.name && (lookup head.name holes).isNone) = false := by
                by_cases macroName : macros.contains head.name = true
                · have holeIsNoneFalse := gateFalse macroName
                  simp [macroName, holeIsNoneFalse]
                · simp [macroName]
              change (operations macros (fuel + 1)).copy origin holes renames fresh
                (.list [.atom head]) = _
              simp only [operations]
              rw [gateFalseBool]
              rfl
          | list nested =>
              change (operations macros (fuel + 1)).copy origin holes renames fresh
                (.list [.list nested]) = _
              simp only [operations]
      | cons second rest' =>
          have restNil : rest' = [] := by
            have restLength : rest'.length = 0 := by
              simp at short
              omega
            exact List.length_eq_zero.mp restLength
          subst rest'
          cases first with
          | atom head =>
              have gateFalse := macroDispatchFalse
              simp [CopyRootMacroDispatchFalse] at gateFalse
              have gateFalseBool :
                  (macros.contains head.name && (lookup head.name holes).isNone) = false := by
                by_cases macroName : macros.contains head.name = true
                · have holeIsNoneFalse := gateFalse macroName
                  simp [macroName, holeIsNoneFalse]
                · simp [macroName]
              change (operations macros (fuel + 1)).copy origin holes renames fresh
                (.list [.atom head, second]) = _
              simp only [operations]
              rw [gateFalseBool]
              rfl
          | list nested =>
              change (operations macros (fuel + 1)).copy origin holes renames fresh
                (.list [.list nested, second]) = _
              simp only [operations]

theorem copyListUsesCopyMany_of_counterNeutral
    (macros : List String) (holes : Holes) (items : List Tree)
    (headSafe : counterNeutralListHead macros items = true) :
    CopyListUsesCopyMany macros holes items := by
  intro fuel origin fresh renames
  exact copyNeutralList_uses_copyMany macros fuel origin holes renames fresh items headSafe

theorem contains_true_of_mem (values : List String) (name : String)
    (member : name ∈ values) : values.contains name = true := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
      rcases List.mem_cons.mp member with same | rest
      · subst head
        simp [List.contains, List.elem]
      · have tailContains := ih rest
        cases compare : name == head <;> simp [List.contains, List.elem, compare, tailContains]

/-- A checked macro name cannot appear as the root of an ordinary list after
    copying: list-valued heads stay lists by rank relevance, while atom-valued
    heads either keep their ordinary name or become generated binder names. -/
theorem rootCandidates_subbag_of_copyManyChildren
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (rules : List (Nat × Tree)) (items : List Tree)
    (usesCopyMany : CopyListUsesCopyMany macros holes items)
    (macroDispatchFalse : CopyRootMacroDispatchFalse macros holes items)
    (childrenRank : ∀ child, child ∈ items →
      CopyRankRelevantForRules macros copyOrigin holes rules child)
    (ordinaryNamesNoTargets : ∀ name, name ∉ macros → ∀ arity,
      targetsOfSignature name arity 0 rules = []) :
    CopyRootCandidatesSubbagForRules macros copyOrigin holes rules items := by
  intro generatedAvoid fuel renames fresh copiedItems final binderForm noHoles accepted
  cases items with
  | nil =>
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          have listAccepted : (operations macros (fuel + 1)).copy copyOrigin holes
              renames fresh (.list []) = some (.list copiedItems, final) := by
            simpa [copyWithMacros] using accepted
          rw [usesCopyMany fuel copyOrigin fresh renames]
            at listAccepted
          cases manyResult : (operations macros fuel).copyMany copyOrigin holes renames fresh [] with
          | none => simp [manyResult] at listAccepted
          | some result =>
              rcases result with ⟨copies, finalFresh⟩
              rcases (by simpa [manyResult] using listAccepted) with ⟨listEq, _finalEq⟩
              subst copiedItems
              have manyAccepted : copyManyWithMacros macros fuel copyOrigin holes renames
                  fresh [] = some (copies, finalFresh) := by
                simpa [copyManyWithMacros] using manyResult
              have copiedLength := copyManyWithMacros_preserves_length macros fuel copyOrigin
                holes renames fresh [] copies finalFresh manyAccepted
              have copiesEq : copies = [] := List.length_eq_zero.mp copiedLength
              subst copies
              exact .nil _
  | cons head tail =>
      cases fuel with
      | zero => simp [copyWithMacros, operations] at accepted
      | succ fuel =>
          have accepted' : (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
              (.list (head :: tail)) = some (.list copiedItems, final) := by
            simpa [copyWithMacros] using accepted
          rw [usesCopyMany fuel copyOrigin fresh renames] at accepted'
          cases manyResult : (operations macros fuel).copyMany copyOrigin holes
              renames fresh (head :: tail) with
          | none => simp [manyResult] at accepted'
          | some result =>
              rcases result with ⟨copies, finalFresh⟩
              rcases (by simpa [manyResult] using accepted') with ⟨listEq, finalEq⟩
              subst copiedItems
              subst finalFresh
              cases fuel with
              | zero => simp [copyManyWithMacros, operations] at manyResult
              | succ childFuel =>
                  have manyAccepted : copyManyWithMacros macros (childFuel + 1)
                      copyOrigin holes renames fresh (head :: tail) =
                        some (copies, final) := by
                    simpa [copyManyWithMacros] using manyResult
                  obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted,
                      listEq⟩ := copyManyWithMacros_cons_parts_succ macros childFuel
                    copyOrigin holes renames fresh head tail copies final manyAccepted
                  subst copies
                  have headNoHoles : NoHoleOccurrence (holes.map Prod.fst) head := by
                    intro atom occurs
                    exact noHoles atom (.inList (by simp) occurs)
                  have headFacts := childrenRank head (by simp) generatedAvoid childFuel
                    renames fresh copiedHead middle binderForm headNoHoles headAccepted
                  cases head with
                  | list nested =>
                      have copiedNotAtom : ∀ out, copiedHead ≠ .atom out := by
                        intro out equal
                        obtain ⟨source, sourceEq⟩ := headFacts.1 out equal
                        cases sourceEq
                      cases copiedHead with
                      | list copiedNested => exact .nil []
                      | atom out => exact False.elim (copiedNotAtom out rfl)
                  | atom source =>
                      have gateFalse := macroDispatchFalse
                      simp [CopyRootMacroDispatchFalse] at gateFalse
                      have sourceNoHole : lookup source.name holes = none := by
                        have sourceNotHole : source.name ∉ holes.map Prod.fst :=
                          headNoHoles source (AtomOccurs.here source)
                        cases lookupResult : lookup source.name holes with
                        | none => rfl
                        | some value =>
                            have member := lookup_some_implies_mem_keys source.name holes value
                              lookupResult
                            exact False.elim (sourceNotHole member)
                      have notMacroBool : macros.contains source.name = false := by
                        by_cases macroMember : macros.contains source.name = true
                        · rw [sourceNoHole] at gateFalse
                          simp [macroMember] at gateFalse
                        · cases macroValue : macros.contains source.name <;> simp_all [macroValue]
                      have notMacro : source.name ∉ macros := by
                        intro member
                        have containsTrue := contains_true_of_mem macros source.name member
                        rw [notMacroBool] at containsTrue
                        contradiction
                      cases childFuel with
                      | zero => simp [copyWithMacros, operations] at headAccepted
                      | succ atomFuel =>
                        have provenance := copyWithMacros_atom_has_provenance macros atomFuel
                          copyOrigin fresh holes renames source copiedHead middle
                          (by simpa [copyWithMacros] using headAccepted)
                        cases provenance with
                        | renamed replacement found =>
                            have noTargets := binderForm.noMacroCandidates generatedAvoid source
                              replacement found copiedTail.length
                            have sourceTargets := ordinaryNamesNoTargets source.name notMacro tail.length
                            have tailLength := copyManyWithMacros_preserves_length macros (atomFuel + 1)
                              copyOrigin holes renames middle tail copiedTail final tailAccepted
                            have noTargets' : targetsOfSignature replacement.name tail.length 0 rules = [] := by
                              rw [← tailLength]
                              exact noTargets
                            change ListSubbag (targetsOfSignature replacement.name copiedTail.length 0 rules)
                              (targetsOfSignature source.name tail.length 0 rules)
                            simp [tailLength, noTargets', sourceTargets]
                            exact .nil _
                        | inherited argument renameMiss holeHit =>
                            simp [sourceNoHole] at holeHit
                        | templateAtom renameMiss holeMiss =>
                            have noTargets := ordinaryNamesNoTargets source.name notMacro copiedTail.length
                            have sourceTargets := ordinaryNamesNoTargets source.name notMacro tail.length
                            have tailLength := copyManyWithMacros_preserves_length macros (atomFuel + 1)
                              copyOrigin holes renames middle tail copiedTail final tailAccepted
                            have noTargets' : targetsOfSignature source.name tail.length 0 rules = [] := by
                              rw [← tailLength]
                              exact noTargets
                            change ListSubbag (targetsOfSignature source.name copiedTail.length 0 rules)
                              (targetsOfSignature source.name tail.length 0 rules)
                            simp [tailLength, noTargets', sourceTargets]
                            exact .nil _

theorem rootCandidates_subbag_of_rankSafeChildren
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (rules : List (Nat × Tree)) (items : List Tree)
    (headSafe : counterNeutralListHead macros items = true)
    (childrenRank : ∀ child, child ∈ items →
      CopyRankRelevantForRules macros copyOrigin holes rules child)
    (ordinaryNamesNoTargets : ∀ name, name ∉ macros → ∀ arity,
      targetsOfSignature name arity 0 rules = []) :
    CopyRootCandidatesSubbagForRules macros copyOrigin holes rules items := by
  have usesCopyMany := copyListUsesCopyMany_of_counterNeutral macros holes items headSafe
  have macroDispatchFalse : CopyRootMacroDispatchFalse macros holes items := by
    cases items with
    | nil => trivial
    | cons first tail =>
        cases first with
        | list nested => trivial
        | atom head =>
            have headSafe' :
                (!(macros.contains head.name) && head.name != "match" &&
                  head.name != "let" && head.name != "lambda") = true := by
              simpa [counterNeutralListHead] using headSafe
            have macroFalse : macros.contains head.name = false := by
              cases macroValue : macros.contains head.name <;> simp_all [macroValue]
            simp [CopyRootMacroDispatchFalse, macroFalse]
  exact rootCandidates_subbag_of_copyManyChildren macros copyOrigin holes rules items
    usesCopyMany macroDispatchFalse childrenRank ordinaryNamesNoTargets

theorem callsMany_eq_callsFrontierMany (fuel : Nat) (rules : List (Nat × Tree))
    (items : List Tree) (enough : 2 * treeListNodeCount items < fuel) :
    callsMany fuel rules [] items = some (callsFrontierMany rules items) := by
  induction fuel generalizing items with
  | zero => omega
  | succ fuel ih =>
      cases items with
      | nil => simp [callsMany, callsFrontierMany, callOperations]
      | cons head tail =>
          have headMember : head ∈ head :: tail := by simp
          have headBound := treeNodeCount_le_treeListNodeCount_of_mem headMember
          have tailSmaller := treeListNodeCount_cons_tail_decreases head tail
          have headEnough : 2 * treeNodeCount head ≤ fuel := by
            change 2 * treeListNodeCount (head :: tail) < fuel + 1 at enough
            omega
          have tailEnough : 2 * treeListNodeCount tail < fuel := by
            change 2 * treeListNodeCount (head :: tail) < fuel + 1 at enough
            omega
          obtain ⟨targets, headAccepted⟩ :=
            (calls_sufficient_fuel fuel).1 rules [] head headEnough
          have headCanonical := callsFrontier_eq_of_success rules head fuel targets headAccepted
          rw [← headCanonical] at headAccepted
          have tailAccepted := ih tail tailEnough
          have headAccepted' :
              (callOperations fuel).calls rules [] head =
                some (callsFrontier rules head) := by
            simpa [calls] using headAccepted
          have tailAccepted' :
              (callOperations fuel).callsMany rules [] tail =
                some (callsFrontierMany rules tail) := by
            simpa [callsMany] using tailAccepted
          simp only [callsMany, callOperations]
          rw [headAccepted', tailAccepted']
          simp [callsFrontierMany, headCanonical]

theorem callsFrontier_list_of_callsMany (fuel : Nat) (rules : List (Nat × Tree))
    (items : List Tree) (nested : List Nat)
    (accepted : callsMany fuel rules [] items = some nested) :
    callsFrontier rules (.list items) = callsRootCandidates rules [] items ++ nested := by
  have rootAccepted : calls (fuel + 1) rules [] (.list items) =
      some (callsRootCandidates rules [] items ++ nested) := by
    rw [calls_list_node_succ]
    simp [accepted]
  exact callsFrontier_eq_of_success rules (.list items) (fuel + 1)
    (callsRootCandidates rules [] items ++ nested) rootAccepted

/-- Separate a list node's own candidate block from all child calls in its
    canonical frontier. -/
theorem callsFrontier_list_decomposition (rules : List (Nat × Tree))
    (items : List Tree) :
    ∃ nested,
      callsMany (2 * treeListNodeCount items + 1) rules [] items = some nested ∧
      callsFrontier rules (.list items) =
        callsRootCandidates rules [] items ++ nested := by
  let scanFuel := 2 * treeListNodeCount items + 1
  have enough : 2 * treeListNodeCount items < scanFuel := by
    dsimp [scanFuel]
    omega
  have appendedEnough : 2 * treeListNodeCount (items ++ []) < scanFuel := by
    simpa [scanFuel] using enough
  obtain ⟨nested, _emptyTargets, nestedAccepted, _emptyAccepted, _wholeAccepted⟩ :=
    callsMany_append_sufficient scanFuel rules [] items [] appendedEnough
  have rootAccepted : calls (scanFuel + 1) rules [] (.list items) =
      some (callsRootCandidates rules [] items ++ nested) := by
    rw [calls_list_node_succ]
    simp [nestedAccepted]
  have canonical := callsFrontier_eq_of_success rules (.list items) (scanFuel + 1)
    (callsRootCandidates rules [] items ++ nested) rootAccepted
  exact ⟨nested, nestedAccepted, canonical⟩

theorem callsFrontier_list_eq_rootCandidates_append_frontierMany
    (rules : List (Nat × Tree)) (items : List Tree) :
    callsFrontier rules (.list items) =
      callsRootCandidates rules [] items ++ callsFrontierMany rules items := by
  obtain ⟨nested, nestedAccepted, canonical⟩ :=
    callsFrontier_list_decomposition rules items
  have nestedCanonical := callsMany_eq_callsFrontierMany
    (2 * treeListNodeCount items + 1) rules items (by omega)
  have nestedEq : nested = callsFrontierMany rules items :=
    Option.some.inj (nestedAccepted.symm.trans nestedCanonical)
  simpa [nestedEq] using canonical

theorem copyWithMacros_ordinaryList_rankRelevant_of_components
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (rules : List (Nat × Tree)) (items : List Tree)
    (headSafe : counterNeutralListHead macros items = true)
    (rootCandidatesSubbag : CopyRootCandidatesSubbagForRules
      macros copyOrigin holes rules items)
    (childrenRank : ∀ child, child ∈ items →
      CopyRankRelevantForRules macros copyOrigin holes rules child) :
    CopyRankRelevantForRules macros copyOrigin holes rules (.list items) := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      have accepted' :
          (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
              (.list items) = some (copied, final) := by
        simpa [copyWithMacros] using accepted
      rw [copyNeutralList_uses_copyMany macros fuel copyOrigin holes renames fresh
        items headSafe] at accepted'
      cases manyResult : (operations macros fuel).copyMany
          copyOrigin holes renames fresh items with
      | none => simp [manyResult] at accepted'
      | some result =>
          rcases result with ⟨copiedItems, finalFresh⟩
          have outputEq : (.list copiedItems, finalFresh) = (copied, final) := by
            simpa [manyResult] using accepted'
          have copiedEq : copied = .list copiedItems :=
            (congrArg Prod.fst outputEq).symm
          have finalEq : finalFresh = final := congrArg Prod.snd outputEq
          subst copied
          subst finalFresh
          have manyAccepted : copyManyWithMacros macros fuel copyOrigin holes
              renames fresh items = some (copiedItems, final) := by
            change (operations macros fuel).copyMany copyOrigin holes renames fresh items = _
            exact manyResult
          have childrenSubbag :=
            copyManyWithMacros_rankRelevantForRules_of_pointwise macros copyOrigin holes
              rules items childrenRank generatedAvoid fuel renames fresh copiedItems final
              binderForm noHoles manyAccepted
          have rootSubbag := rootCandidatesSubbag generatedAvoid (fuel + 1) renames fresh
            copiedItems final binderForm noHoles accepted
          constructor
          · intro outputHead outputEq
            cases outputEq
          · rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
              callsFrontier_list_eq_rootCandidates_append_frontierMany]
            exact ListSubbag.append rootSubbag childrenSubbag

/-- Rank proof for fallback list shapes. The caller supplies explicit
    evidence that copier dispatch reaches `copyMany`, together with the
    root-candidate subbag condition and recursive child proofs. -/
theorem copyWithMacros_fallbackList_rankRelevant_of_components
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (rules : List (Nat × Tree)) (items : List Tree)
    (usesCopyMany : CopyListUsesCopyMany macros holes items)
    (rootCandidatesSubbag : CopyRootCandidatesSubbagForRules
      macros copyOrigin holes rules items)
    (childrenRank : ∀ child, child ∈ items →
      CopyRankRelevantForRules macros copyOrigin holes rules child) :
    CopyRankRelevantForRules macros copyOrigin holes rules (.list items) := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      have accepted' :
          (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
              (.list items) = some (copied, final) := by
        simpa [copyWithMacros] using accepted
      rw [usesCopyMany fuel copyOrigin fresh renames] at accepted'
      cases manyResult : (operations macros fuel).copyMany
          copyOrigin holes renames fresh items with
      | none => simp [manyResult] at accepted'
      | some result =>
          rcases result with ⟨copiedItems, finalFresh⟩
          have outputEq : (.list copiedItems, finalFresh) = (copied, final) := by
            simpa [manyResult] using accepted'
          have copiedEq : copied = .list copiedItems :=
            (congrArg Prod.fst outputEq).symm
          have finalEq : finalFresh = final := congrArg Prod.snd outputEq
          subst copied
          subst finalFresh
          have manyAccepted : copyManyWithMacros macros fuel copyOrigin holes
              renames fresh items = some (copiedItems, final) := by
            change (operations macros fuel).copyMany copyOrigin holes renames fresh items = _
            exact manyResult
          have childrenSubbag :=
            copyManyWithMacros_rankRelevantForRules_of_pointwise macros copyOrigin holes
              rules items childrenRank generatedAvoid fuel renames fresh copiedItems final
              binderForm noHoles manyAccepted
          have rootSubbag := rootCandidatesSubbag generatedAvoid (fuel + 1) renames fresh
            copiedItems final binderForm noHoles accepted
          constructor
          · intro outputHead outputEq
            cases outputEq
          · rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
              callsFrontier_list_eq_rootCandidates_append_frontierMany]
            exact ListSubbag.append rootSubbag childrenSubbag

theorem ExpansionContextFrontierStable.frontierExpansionBlock_lift
    {rules : List (Nat × Tree)}
    {rootInput rootOutput input output : Tree}
    {context : ExpansionContext rootInput rootOutput input output}
    (stable : ExpansionContextFrontierStable rules context)
    {edges : List Edge}
    (rootBlock : FrontierExpansionBlock edges
      (callsFrontier rules rootInput) (callsFrontier rules rootOutput)) :
    FrontierExpansionBlock edges (callsFrontier rules input)
      (callsFrontier rules output) := by
  exact ExpansionContextFrontierStable.rec
    (motive_1 := fun {rootInput rootOutput input output} _ _ =>
      ∀ edges, FrontierExpansionBlock edges
        (callsFrontier rules rootInput) (callsFrontier rules rootOutput) →
        FrontierExpansionBlock edges (callsFrontier rules input)
          (callsFrontier rules output))
    (motive_2 := fun {rootInput rootOutput inputs outputs} _ _ =>
      ∀ edges, FrontierExpansionBlock edges
        (callsFrontier rules rootInput) (callsFrontier rules rootOutput) →
        FrontierExpansionBlock edges (callsFrontierMany rules inputs)
          (callsFrontierMany rules outputs))
    (by
      intro tree edges rootBlock
      exact rootBlock)
    (by
      intro rootInput rootOutput inputs outputs contextProof contextStable
        rootCandidatesStable ih edges rootBlock
      have childrenBlock := ih edges rootBlock
      rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
        callsFrontier_list_eq_rootCandidates_append_frontierMany,
        rootCandidatesStable]
      simpa using childrenBlock.with_context (callsRootCandidates rules [] outputs) [])
    (by
      intro before after rootInput rootOutput childInput childOutput
        contextProof contextStable ih edges rootBlock
      have childBlock := ih edges rootBlock
      have inputShape :
          callsFrontierMany rules (before ++ childInput :: after) =
            callsFrontierMany rules before ++ callsFrontier rules childInput ++
              callsFrontierMany rules after := by
        rw [callsFrontierMany_append]
        simp [callsFrontierMany, List.append_assoc]
      have outputShape :
          callsFrontierMany rules (before ++ childOutput :: after) =
            callsFrontierMany rules before ++ callsFrontier rules childOutput ++
              callsFrontierMany rules after := by
        rw [callsFrontierMany_append]
        simp [callsFrontierMany, List.append_assoc]
      rw [inputShape, outputShape]
      exact childBlock.with_context (callsFrontierMany rules before)
        (callsFrontierMany rules after))
    (by
      intro head rootInput rootOutput inputs outputs contextProof contextStable ih
        edges rootBlock
      have tailBlock := ih edges rootBlock
      simpa [callsFrontierMany] using
        tailBlock.with_context (callsFrontier rules head) [])
    stable edges rootBlock

theorem ExpansionListContextFrontierStable.frontierExpansionBlock_lift
    {rules : List (Nat × Tree)}
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    {context : ExpansionListContext rootInput rootOutput inputs outputs}
    (stable : ExpansionListContextFrontierStable rules context)
    {edges : List Edge}
    (rootBlock : FrontierExpansionBlock edges
      (callsFrontier rules rootInput) (callsFrontier rules rootOutput)) :
    FrontierExpansionBlock edges (callsFrontierMany rules inputs)
      (callsFrontierMany rules outputs) := by
  exact ExpansionListContextFrontierStable.rec
    (motive_1 := fun {rootInput rootOutput input output} _ _ =>
      ∀ edges, FrontierExpansionBlock edges
        (callsFrontier rules rootInput) (callsFrontier rules rootOutput) →
        FrontierExpansionBlock edges (callsFrontier rules input)
          (callsFrontier rules output))
    (motive_2 := fun {rootInput rootOutput inputs outputs} _ _ =>
      ∀ edges, FrontierExpansionBlock edges
        (callsFrontier rules rootInput) (callsFrontier rules rootOutput) →
        FrontierExpansionBlock edges (callsFrontierMany rules inputs)
          (callsFrontierMany rules outputs))
    (by
      intro tree edges rootBlock
      exact rootBlock)
    (by
      intro rootInput rootOutput inputs outputs contextProof contextStable
        rootCandidatesStable ih edges rootBlock
      have childrenBlock := ih edges rootBlock
      rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
        callsFrontier_list_eq_rootCandidates_append_frontierMany,
        rootCandidatesStable]
      simpa using childrenBlock.with_context (callsRootCandidates rules [] outputs) [])
    (by
      intro before after rootInput rootOutput childInput childOutput
        contextProof contextStable ih edges rootBlock
      have childBlock := ih edges rootBlock
      have inputShape :
          callsFrontierMany rules (before ++ childInput :: after) =
            callsFrontierMany rules before ++ callsFrontier rules childInput ++
              callsFrontierMany rules after := by
        rw [callsFrontierMany_append]
        simp [callsFrontierMany, List.append_assoc]
      have outputShape :
          callsFrontierMany rules (before ++ childOutput :: after) =
            callsFrontierMany rules before ++ callsFrontier rules childOutput ++
              callsFrontierMany rules after := by
        rw [callsFrontierMany_append]
        simp [callsFrontierMany, List.append_assoc]
      rw [inputShape, outputShape]
      exact childBlock.with_context (callsFrontierMany rules before)
        (callsFrontierMany rules after))
    (by
      intro head rootInput rootOutput inputs outputs contextProof contextStable ih
        edges rootBlock
      have tailBlock := ih edges rootBlock
      simpa [callsFrontierMany] using
        tailBlock.with_context (callsFrontier rules head) [])
    stable edges rootBlock

theorem RootExpansionEvidence.context_frontier_block_of_output_subbag
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh
      rootInput rootOutput final)
    {sourceTree targetTree : Tree}
    (context : ExpansionContext rootInput rootOutput sourceTree targetTree)
    (stable : ExpansionContextFrontierStable rules context)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 rootInput).isNone = true)
    (outputCovered : ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules sourceTree) (callsFrontier rules targetTree) := by
  have rootBlock := evidence.root_frontier_block_of_output_subbag graph beforeRows
    afterRows split firstMatch outputCovered
  exact stable.frontierExpansionBlock_lift rootBlock

theorem CStep.frontier_block_of_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (conditions : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierStable rules context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
          (∀ prior, prior ∈ beforeRows →
            (matchRule prior.2 rootInput).isNone = true)) →
        ListSubbag (callsFrontier rules rootOutput)
          (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  obtain ⟨rootInput, rootOutput, evidenceNonempty, context⟩ :=
    CStep.expansionContext rules step
  have sourceFuelEq : source.fuel = target.fuel + 1 := by
    rcases step with ⟨expanded, finalFresh, fuelEq, _progressed, _targetEq⟩
    exact fuelEq
  have evidenceNonemptySucc :
      Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh) := by
    rcases evidenceNonempty with ⟨sourceEvidence⟩
    exact ⟨sourceFuelEq ▸ sourceEvidence⟩
  let evidenceNonempty := evidenceNonemptySucc
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨stable, outputCoveredForPrefix⟩ :=
    conditions evidenceNonempty context
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    evidence.first_match_prefix
  have outputCovered := outputCoveredForPrefix selected beforeRows afterRows
    ⟨split, firstMatch⟩
  exact selected.context_frontier_block_of_output_subbag graph context stable
    beforeRows afterRows split firstMatch outputCovered

theorem CStep.counterNeutral_frontier_block
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (conditions : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierStable rules context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows →
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true) →
        CounterNeutralTree (macroNames rules) selected.template ∧
        parameters selected.rule =
          some (selected.holes.map Prod.fst, selected.template)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  have sourceFuelEq : source.fuel = target.fuel + 1 := by
    rcases step with ⟨expanded, finalFresh, fuelEq, _progressed, _targetEq⟩
    exact fuelEq
  obtain ⟨rootInput, rootOutput, evidenceNonemptyAtSource, context⟩ :=
    CStep.expansionContext rules step
  have evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
      source.fresh rootInput rootOutput target.fresh) := by
    rcases evidenceNonemptyAtSource with ⟨sourceEvidence⟩
    exact ⟨sourceFuelEq ▸ sourceEvidence⟩
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨stable, safetyForPrefix⟩ := conditions evidenceNonempty context
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    evidence.first_match_prefix
  obtain ⟨templateSafe, parsed⟩ :=
    safetyForPrefix selected beforeRows afterRows split firstMatch
  obtain ⟨dependencies, dependencyAccepted, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows selected.origin
      selected.rule (selected.holes.map Prod.fst) selected.template
      split parsed
  have outputEq := selected.checked_counterNeutral_output_frontier_eq_dependencies
    graph templateSafe parsed dependencyAccepted
  have outputCovered : ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
    rw [outputEq, childrenEq]
    exact ListSubbag.append_right dependencies
      (rootLiteralAtomTargets rules (selected.holes.map Prod.fst)
        selected.template)
  exact selected.context_frontier_block_of_output_subbag graph context stable
    beforeRows afterRows split firstMatch outputCovered

/-- An atom produced by a root expansion may become the operator of its
    immediate enclosing list. If the calls introduced at that operator are
    covered by the selected rule's static children, the entire focused step
    is one ranked block replacement. This formulation also covers atoms
    copied from formal holes, not only literal template atoms. -/
theorem RootExpansionEvidence.output_atom_head_context_frontier_block
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput (.atom outputHead) final)
    (after : List Tree)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 rootInput).isNone = true)
    (candidatesCovered : ListSubbag
      (targetsOfSignature outputHead.name after.length 0 rules)
      (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules (.list (rootInput :: after)))
      (callsFrontier rules (.list (.atom outputHead :: after))) := by
  have rootBlock := evidence.root_frontier_block_of_children_subbag graph
    (targetsOfSignature outputHead.name after.length 0 rules)
    beforeRows afterRows split firstMatch candidatesCovered
  obtain ⟨_, _, _, _, _, rootInputShape, _, _⟩ :=
    MacroTermination.successful_match_has_signature evidence.rule rootInput
      evidence.holes evidence.template evidence.matched
  have inputShape : callsFrontier rules (.list (rootInput :: after)) =
      callsFrontier rules rootInput ++ callsFrontierMany rules after := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany, rootInputShape]
  have outputShape : callsFrontier rules (.list (.atom outputHead :: after)) =
      targetsOfSignature outputHead.name after.length 0 rules ++
        callsFrontierMany rules after := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    have atomCalls : calls 1 rules [] (.atom outputHead) = some [] := by
      simp [calls, callOperations]
    have atomFrontier : callsFrontier rules (.atom outputHead) = [] :=
      MacroTermination.callsFrontier_eq_of_success rules (.atom outputHead) 1 []
        atomCalls
    simp [callsRootCandidates, callsFrontierMany, atomFrontier]
  rw [inputShape, outputShape]
  simpa using rootBlock.with_context [] (callsFrontierMany rules after)

/-- A literal template atom automatically satisfies the output-head coverage
    premise through the row's latent root-call targets. -/
theorem RootExpansionEvidence.literal_atom_head_context_frontier_block
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput (.atom outputHead) final)
    (after : List Tree) (templateHead : Atom)
    (templateShape : evidence.template = .atom templateHead)
    (headNotHole : templateHead.name ∉ evidence.holes.map Prod.fst)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template))
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 rootInput).isNone = true) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules (.list (rootInput :: after)))
      (callsFrontier rules (.list (.atom outputHead :: after))) := by
  have candidatesCovered : ListSubbag
      (targetsOfSignature outputHead.name after.length 0 rules)
      (staticChildren graph.edges beforeRows.length) := by
    obtain ⟨dependencies, _dependencyCheck, childrenEq⟩ :=
      graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
        evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
    obtain ⟨copiedHead, outputEq, copiedName, _copiedOrigin⟩ :=
      evidence.literal_atom_template_output templateHead templateShape headNotHole
    rw [childrenEq, templateShape]
    have sameNameCandidates := targetsOfSignature_subbag_targetsOfName
      templateHead.name after.length rules 0
    have prefixedCandidates := ListSubbag.append_prefix sameNameCandidates dependencies
    have outputName : outputHead.name = templateHead.name := by
      have atomsEqual := Tree.atom.inj outputEq
      rw [atomsEqual, copiedName]
    simpa [rootLiteralAtomTargets, headNotHole, outputName] using prefixedCandidates
  exact evidence.output_atom_head_context_frontier_block graph after
    beforeRows afterRows split firstMatch candidatesCovered

/- A context is liftable when its wrapper candidates stay fixed, except for
   the directly handled case where an expansion result atom becomes the
   operator of a list. The exceptional leaf stores the checked rule evidence
   and static-child coverage for those newly created calls. -/
mutual
  inductive ExpansionContextFrontierLiftable
      (rules : List (Nat × Tree)) (graph : CheckedMacroGraph rules) :
      {rootInput rootOutput input output : Tree} →
      ExpansionContext rootInput rootOutput input output → Prop where
    | root {rootInput rootOutput : Tree} :
        ExpansionContextFrontierLiftable rules graph (.hole rootInput rootOutput)
    | stable {rootInput rootOutput input output : Tree}
        {context : ExpansionContext rootInput rootOutput input output}
        (proof : ExpansionContextFrontierStable rules context) :
        ExpansionContextFrontierLiftable rules graph context
    | literalHead {copyFuel fresh final : Nat} {rootInput : Tree}
        {outputHead : Atom} (after : List Tree) (templateHead : Atom)
        (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
          rootInput (.atom outputHead) final)
        (templateShape : evidence.template = .atom templateHead)
        (headNotHole : templateHead.name ∉ evidence.holes.map Prod.fst)
        (parsed : parameters evidence.rule =
          some (evidence.holes.map Prod.fst, evidence.template))
        (beforeRows afterRows : List (Nat × Tree))
        (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
        (firstMatch : ∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true) :
        ExpansionContextFrontierLiftable rules graph
          (.listWrap (.selected [] after (.hole rootInput (.atom outputHead))))
    | outputAtomHead {copyFuel fresh final : Nat} {rootInput : Tree}
        {outputHead : Atom} (after : List Tree)
        (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
          rootInput (.atom outputHead) final)
        (beforeRows afterRows : List (Nat × Tree))
        (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
        (firstMatch : ∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)
        (candidatesCovered : ListSubbag
          (targetsOfSignature outputHead.name after.length 0 rules)
          (staticChildren graph.edges beforeRows.length)) :
        ExpansionContextFrontierLiftable rules graph
          (.listWrap (.selected [] after (.hole rootInput (.atom outputHead))))
    | listWrap {rootInput rootOutput : Tree} {inputs outputs : List Tree}
        {contextProof : ExpansionListContext rootInput rootOutput inputs outputs}
        (context : ExpansionListContextFrontierLiftable rules graph contextProof)
        (rootCandidatesStable :
          callsRootCandidates rules [] inputs = callsRootCandidates rules [] outputs) :
        ExpansionContextFrontierLiftable rules graph (.listWrap contextProof)

  inductive ExpansionListContextFrontierLiftable
      (rules : List (Nat × Tree)) (graph : CheckedMacroGraph rules) :
      {rootInput rootOutput : Tree} → {inputs outputs : List Tree} →
      ExpansionListContext rootInput rootOutput inputs outputs → Prop where
    | selected (before after : List Tree)
        {rootInput rootOutput input output : Tree}
        {contextProof : ExpansionContext rootInput rootOutput input output}
        (context : ExpansionContextFrontierLiftable rules graph contextProof) :
        ExpansionListContextFrontierLiftable rules graph
          (.selected before after contextProof)
    | preserveHead (head : Tree) {rootInput rootOutput : Tree}
        {inputs outputs : List Tree}
        {contextProof : ExpansionListContext rootInput rootOutput inputs outputs}
        (context : ExpansionListContextFrontierLiftable rules graph contextProof) :
        ExpansionListContextFrontierLiftable rules graph
          (.preserveHead head contextProof)
end

theorem ExpansionListContext.frontierLift_length_eq
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs) :
    inputs.length = outputs.length := by
  refine ExpansionListContext.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ inputs outputs _ => inputs.length = outputs.length)
    ?_ ?_ ?_ ?_ context
  · intro input output
    trivial
  · intro rootInput rootOutput inputs outputs children childrenIH
    trivial
  · intro before after rootInput rootOutput input output inner innerIH
    simp
  · intro head rootInput rootOutput inputs outputs inner innerIH
    simp [innerIH]

def ExpansionListContextFrontierBuild
    (rules : List (Nat × Tree)) (graph : CheckedMacroGraph rules)
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs) : Prop :=
  ExpansionListContextFrontierLiftable rules graph context ∧
    ExpansionContextFrontierLiftable rules graph (.listWrap context)

theorem ExpansionContextFrontierLiftable.frontierExpansionBlock_lift
    {rules : List (Nat × Tree)} {graph : CheckedMacroGraph rules}
    {rootInput rootOutput input output : Tree}
    {context : ExpansionContext rootInput rootOutput input output}
    (liftable : ExpansionContextFrontierLiftable rules graph context)
    (rootBlock : FrontierExpansionBlock graph.edges
      (callsFrontier rules rootInput) (callsFrontier rules rootOutput)) :
    FrontierExpansionBlock graph.edges (callsFrontier rules input)
      (callsFrontier rules output) := by
  exact ExpansionContextFrontierLiftable.rec
    (motive_1 := fun {rootInput rootOutput input output} _ _ =>
      FrontierExpansionBlock graph.edges
        (callsFrontier rules rootInput) (callsFrontier rules rootOutput) →
        FrontierExpansionBlock graph.edges (callsFrontier rules input)
          (callsFrontier rules output))
    (motive_2 := fun {rootInput rootOutput inputs outputs} _ _ =>
      FrontierExpansionBlock graph.edges
        (callsFrontier rules rootInput) (callsFrontier rules rootOutput) →
        FrontierExpansionBlock graph.edges (callsFrontierMany rules inputs)
          (callsFrontierMany rules outputs))
    (by
      intro rootInput rootOutput rootBlock
      exact rootBlock)
    (by
      intro rootInput rootOutput input output contextProof stable rootBlock
      exact stable.frontierExpansionBlock_lift rootBlock)
    (by
      intro copyFuel fresh final rootInput outputHead after templateHead evidence
        templateShape headNotHole parsed beforeRows afterRows split firstMatch rootBlock
      simpa using evidence.literal_atom_head_context_frontier_block graph after templateHead
        templateShape headNotHole parsed beforeRows afterRows split firstMatch)
    (by
      intro copyFuel fresh final rootInput outputHead after evidence beforeRows afterRows
        split firstMatch candidatesCovered rootBlock
      simpa using evidence.output_atom_head_context_frontier_block graph after
        beforeRows afterRows split firstMatch candidatesCovered)
    (by
      intro rootInput rootOutput inputs outputs contextProof context rootCandidatesStable
        ih rootBlock
      have childrenBlock := ih rootBlock
      rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
        callsFrontier_list_eq_rootCandidates_append_frontierMany,
        rootCandidatesStable]
      simpa using childrenBlock.with_context (callsRootCandidates rules [] outputs) [])
    (by
      intro before after rootInput rootOutput input output contextProof context ih rootBlock
      have childBlock := ih rootBlock
      have inputShape :
          callsFrontierMany rules (before ++ input :: after) =
            callsFrontierMany rules before ++ callsFrontier rules input ++
              callsFrontierMany rules after := by
        rw [callsFrontierMany_append]
        simp [callsFrontierMany, List.append_assoc]
      have outputShape :
          callsFrontierMany rules (before ++ output :: after) =
            callsFrontierMany rules before ++ callsFrontier rules output ++
              callsFrontierMany rules after := by
        rw [callsFrontierMany_append]
        simp [callsFrontierMany, List.append_assoc]
      rw [inputShape, outputShape]
      exact childBlock.with_context (callsFrontierMany rules before)
        (callsFrontierMany rules after))
    (by
      intro head rootInput rootOutput inputs outputs contextProof context ih rootBlock
      have tailBlock := ih rootBlock
      simpa [callsFrontierMany] using tailBlock.with_context (callsFrontier rules head) [])
    liftable rootBlock

theorem targetsOfSignature_subbag_targetsOfAnyArity
    (name : String) (arity start : Nat) (rules : List (Nat × Tree)) :
    ListSubbag (targetsOfSignature name arity start rules)
      (targetsOfAnyArity start rules) := by
  induction rules generalizing start with
  | nil => exact .nil []
  | cons entry tail ih =>
      rcases entry with ⟨owner, rule⟩
      by_cases signatureMatch : signature rule = some (name, arity)
      · simpa [targetsOfSignature, targetsOfAnyArity, signatureMatch] using
          (ListSubbag.keep start _ _ (ih (start + 1)))
      · simpa [targetsOfSignature, targetsOfAnyArity, signatureMatch] using
          (ListSubbag.skip start _ _ (ih (start + 1)))

/-- If a root copy returns an atom, its possible enclosing call candidates
    are covered by the selected row. A copied literal atom is accounted for
    by the row's latent root targets; a hole atom is accounted for by the
    conservative all arities dependency emitted by `calls`. -/
theorem RootExpansionEvidence.output_atom_candidates_subbag_staticChildren
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput : Tree} {outputHead templateHead : Atom}
    (arity : Nat)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput (.atom outputHead) final)
    (templateShape : evidence.template = .atom templateHead)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template))
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    ListSubbag (targetsOfSignature outputHead.name arity 0 rules)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  rw [templateShape] at dependencyCheck childrenEq
  have copyAccepted : copyWithMacros (macroNames rules) (copyFuel + 1)
      evidence.origin evidence.holes [] fresh (.atom templateHead) =
        some (.atom outputHead, final) := by
    simpa [templateShape] using evidence.copied
  cases holeLookup : lookup templateHead.name evidence.holes with
  | some argument =>
      have copyAccepted' := copyAccepted
      simp [copyWithMacros, operations, lookup, holeLookup] at copyAccepted'
      obtain ⟨_argumentEq, _freshEq⟩ := copyAccepted'
      have holeMember : templateHead.name ∈ evidence.holes.map Prod.fst :=
        lookup_some_implies_mem_keys templateHead.name evidence.holes _ holeLookup
      have candidateCovered := targetsOfSignature_subbag_targetsOfAnyArity
        outputHead.name arity 0 rules
      have dependenciesEq : dependencies = targetsOfAnyArity 0 rules := by
        cases fuelEq : graph.graphFuel with
        | zero => simp [calls, callOperations, fuelEq] at dependencyCheck
        | succ fuel =>
            have raw : some (targetsOfAnyArity 0 rules) = some dependencies := by
              simpa [calls, callOperations, fuelEq, holeMember] using dependencyCheck
            exact (Option.some.inj raw).symm
      rw [childrenEq, dependenciesEq]
      simpa using ListSubbag.append_suffix
        (suffix := rootLiteralAtomTargets rules (evidence.holes.map Prod.fst)
          (.atom templateHead)) candidateCovered
  | none =>
      have nameNotHole : templateHead.name ∉ evidence.holes.map Prod.fst := by
        intro member
        have present := lookup_isSome_of_mem_keys templateHead.name evidence.holes member
        rw [holeLookup] at present
        simp at present
      have outputName : outputHead.name = templateHead.name := by
        have copyAccepted' := copyAccepted
        simp [copyWithMacros, operations, lookup, holeLookup] at copyAccepted'
        obtain ⟨treeShape, _freshEq⟩ := copyAccepted'
        exact congrArg Atom.name treeShape |>.symm
      have candidateCovered := targetsOfSignature_subbag_targetsOfName
        templateHead.name arity rules 0
      rw [childrenEq, outputName]
      simpa [rootLiteralAtomTargets, nameNotHole] using
        ListSubbag.append_prefix candidateCovered dependencies

/-- Use the structural copy relation to obtain output-frontier coverage at a
    particular ordered row occurrence. Keeping the supplied split avoids
    confusing duplicate rule entries with a later equal entry in the table. -/
private theorem callsFrontier_parameter_entry_subbag
    (rules : List (Nat × Tree)) (sourceName copiedName : Atom) (annotation : Tree)
    (noCopiedCandidates : targetsOfSignature copiedName.name 1 0 rules = []) :
    ListSubbag
      (callsFrontier rules (.list [.atom copiedName, annotation]))
      (callsFrontier rules (.list [.atom sourceName, annotation])) := by
  have sourceAtomFrontier : callsFrontier rules (.atom sourceName) = [] := by
    apply callsFrontier_eq_of_success rules (.atom sourceName) 1 []
    simp [calls, callOperations]
  have copiedAtomFrontier : callsFrontier rules (.atom copiedName) = [] := by
    apply callsFrontier_eq_of_success rules (.atom copiedName) 1 []
    simp [calls, callOperations]
  have copiedShape : callsFrontier rules (.list [.atom copiedName, annotation]) =
      callsFrontier rules annotation := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany, copiedAtomFrontier, noCopiedCandidates]
  have sourceShape : callsFrontier rules (.list [.atom sourceName, annotation]) =
      targetsOfSignature sourceName.name 1 0 rules ++ callsFrontier rules annotation := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany, sourceAtomFrontier]
  rw [copiedShape, sourceShape]
  exact ListSubbag.append_prefix (ListSubbag.refl _) _

/-- Freshened lambda parameter names cannot create frontier calls when every
    rename environment has no candidates for its generated values. Their
    annotations remain in place, so their output frontier is a subbag of the
    source parameter frontier. -/
theorem ShapePreservingParametersCopy.callsFrontierMany_subbag
    {copyOrigin : Nat} {holes : Holes} {rules : List (Nat × Tree)}
    {source copied : List Tree}
    (shape : CopyParametersShape source copied)
    (copies : ShapePreservingParametersCopy copyOrigin holes source copied)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules) :
    ListSubbag (callsFrontierMany rules copied)
      (callsFrontierMany rules source) := by
  induction copies with
  | nil => cases shape; exact .nil []
  | @cons sourceName copiedName annotation sourceTail copiedTail binderEvidence tailCopies ih =>
      cases shape with
      | @cons _ shapeCopiedAtom _ _ _ shapeTail =>
          obtain ⟨binderNames, generated, counter, copiedNameEq, _binderCopy,
              generatedLookup, generatedName, _generatedToken⟩ :=
            binderEvidence
          have copiedAtomEq : Tree.atom shapeCopiedAtom = Tree.atom generated := by
            simpa using copiedNameEq
          have copiedAtomNamesEq : shapeCopiedAtom = generated :=
            Tree.atom.inj copiedAtomEq
          subst shapeCopiedAtom
          have noCandidates : targetsOfSignature generated.name 1 0 rules = [] := by
            rw [generatedName]
            change ∀ (counter arity : Nat),
              targetsOfSignature ("#%nlisp" ++ toString counter) arity 0 rules = []
              at generatedNamesAvoid
            exact generatedNamesAvoid counter 1
          have headSubbag := callsFrontier_parameter_entry_subbag rules sourceName generated
            annotation noCandidates
          have tailSubbag := ih shapeTail
          simpa [callsFrontierMany] using ListSubbag.append headSubbag tailSubbag

private theorem CopyParametersShape.rootCandidates_empty
    (rules : List (Nat × Tree)) {source copied : List Tree}
    (shape : CopyParametersShape source copied) :
    callsRootCandidates rules [] source = [] ∧
      callsRootCandidates rules [] copied = [] := by
  induction shape with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ => exact ⟨rfl, rfl⟩

/-- A lambda template whose body takes the ordinary recursive-copy path has
    no more output calls than its source template. Parameter declarations
    that resemble calls disappear under freshening; annotations and body calls
    remain covered by the source syntax. -/
theorem copyWithMacros_lambda_parameter_body_shapes_of_copyShape
    (macros : List String) (fuel copyOrigin fresh : Nat) (holes : Holes)
    (head : Atom) (parameters : List Tree) (result body output : Tree) (final : Nat)
    (originalNames : List String)
    (lambdaForm : head.name = "lambda")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodyShapeAll : CopyShapeAtAllFuels macros copyOrigin holes body)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes [] fresh
      (.list [.atom head, .list parameters, result, body]) = some (output, final)) :
    ∃ (copiedParameters : List Tree) (names : Renames) (next : Nat)
      (copiedBody : Tree),
      CopyParametersShape parameters copiedParameters ∧
      ShapePreservingParametersCopy copyOrigin holes parameters copiedParameters ∧
      RenameValuesHaveBinderForm names ∧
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
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  have namesBinderForm := copyParametersWithMacros_success_preserves_binderForm macros fuel
    holes [] fresh parameters copiedParameters names next emptyBinderForm parameterCopy
  have bodyAccepted : copyWithMacros macros fuel copyOrigin holes names next body =
      some (copiedBody, final) := by
    simpa [copyWithMacros] using bodyCopy
  have bodyCopies := bodyShapeAll fuel names next copiedBody final bodyAccepted
  exact ⟨copiedParameters, names, next, copiedBody, parameterShape, parameterCopies,
    namesBinderForm, bodyCopies, outputShape⟩

/-- A lambda needs only rank-relevant evidence for its body. Parameter
    freshening preserves the parameter frontier, while the body may change
    shape as long as its calls remain a subbag under the updated names. -/
theorem copyWithMacros_lambda_rankRelevant_of_components
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules) (holes : Holes)
    (head : Atom) (parameters : List Tree) (result body : Tree)
    (originalNames : List String)
    (lambdaForm : head.name = "lambda")
    (notMacro : macros.contains head.name = false)
    (notHole : lookup head.name holes = none)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodyRank : CopyRankRelevantForRules macros copyOrigin holes rules body) :
    ∀ fuel (renames : Renames) (fresh : Nat) (copied : Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst)
        (.list [.atom head, .list parameters, result, body]) →
      copyWithMacros macros fuel copyOrigin holes renames fresh
        (.list [.atom head, .list parameters, result, body]) = some (copied, final) →
      (∀ outputHead, copied = .atom outputHead →
        ∃ sourceHead : Atom,
          Tree.list [.atom head, .list parameters, result, body] = .atom sourceHead) ∧
      ListSubbag (callsFrontier rules copied)
        (callsFrontier rules (.list [.atom head, .list parameters, result, body])) := by
  intro fuel
  induction fuel with
  | zero =>
      intro renames fresh copied final binderForm noHoles accepted
      simp [copyWithMacros, operations] at accepted
  | succ fuel ih =>
      intro renames fresh copied final binderForm noHoles accepted
      obtain ⟨copiedParameters, names, next, copiedBody, parameterCopy, bodyCopy,
          outputShape⟩ :=
        MacroTermination.copyWithMacros_lambda_parts macros fuel copyOrigin fresh final holes
          renames head parameters result body copied originalNames lambdaForm notMacro
          (by simpa [Option.isNone, notHole])
          parameterNamesMatch parametersDistinct accepted
      have parameterShape := copyParameters_success_shape macros fuel holes renames fresh
        parameters copiedParameters names next parameterCopy
      have parameterCopies := copyParameters_success_shapePreserving macros copyOrigin fuel
        holes renames fresh parameters copiedParameters names next parameterCopy
      have namesBinderForm := copyParametersWithMacros_success_preserves_binderForm
        macros fuel holes renames fresh parameters copiedParameters names next binderForm
        parameterCopy
      have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      have bodyAccepted : copyWithMacros macros fuel copyOrigin holes names next body =
          some (copiedBody, final) := by
        simpa [copyWithMacros] using bodyCopy
      obtain ⟨_bodyAtomRoot, bodySubbag⟩ := bodyRank generatedAvoid fuel names next
        copiedBody final namesBinderForm bodyNoHoles bodyAccepted
      have parametersSubbag := parameterCopies.callsFrontierMany_subbag parameterShape
        generatedAvoid
      have headFrontier : callsFrontier rules (.atom head) = [] := by
        apply callsFrontier_eq_of_success rules (.atom head) 1 []
        simp [calls, callOperations]
      obtain ⟨sourceParametersRootEmpty, copiedParametersRootEmpty⟩ :=
        parameterShape.rootCandidates_empty rules
      have sourceParametersFrontier :
          callsFrontier rules (.list parameters) = callsFrontierMany rules parameters := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [sourceParametersRootEmpty]
      have copiedParametersFrontier :
          callsFrontier rules (.list copiedParameters) =
            callsFrontierMany rules copiedParameters := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [copiedParametersRootEmpty]
      have sourceFrontier :
          callsFrontier rules (.list [.atom head, .list parameters, result, body]) =
            callsFrontierMany rules parameters ++ callsFrontier rules result ++
              callsFrontier rules body := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsRootCandidates, noLambdaCandidates, callsFrontierMany, headFrontier,
          sourceParametersFrontier]
      have outputFrontier : callsFrontier rules copied =
          callsFrontierMany rules copiedParameters ++ callsFrontier rules result ++
            callsFrontier rules copiedBody := by
        rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsRootCandidates, noLambdaCandidates, callsFrontierMany, headFrontier,
          copiedParametersFrontier]
      constructor
      · intro outputHead outputEq
        have impossible := outputShape.symm.trans outputEq
        cases impossible
      · rw [outputFrontier, sourceFrontier]
        simpa [List.append_assoc] using
          ListSubbag.append
            (ListSubbag.append parametersSubbag
              (ListSubbag.refl (callsFrontier rules result))) bodySubbag

/-- A lambda copy can use the general recursive shape invariant for its body,
    including bodies with nested macro calls. -/
theorem RootExpansionEvidence.lambda_output_frontier_subbag_at_split
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (parameters : List Tree) (result body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, result, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (originalNames : List String)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodyShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed atom occurs holeMember
  have bodyNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) body := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  obtain ⟨copiedParameters, names, next, copiedBody, parameterShape, parameterCopies,
      namesBinderForm, bodyShape, outputShape⟩ :=
      copyWithMacros_lambda_parameter_body_shapes_of_copyShape
      (macroNames rules) copyFuel evidence.origin
      fresh evidence.holes head parameters result body rootOutput final
      originalNames
      lambdaForm notMacro notHole parameterNamesMatch parametersDistinct bodyShapeAll
      (by simpa [templateShape] using evidence.copied)
  have parametersSubbag := parameterCopies.callsFrontierMany_subbag parameterShape
    generatedNamesAvoid
  have bodyCallsSubbag := bodyShape.calls_subbag_of_noHoles bodyNoHoles
    (by
      intro sourceHead replacement found arity
      exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
        namesBinderForm sourceHead replacement found arity)
    (2 * treeNodeCount copiedBody) (callsFrontier rules copiedBody)
    (callsFrontier_spec rules copiedBody)
  obtain ⟨sourceBodyCalls, sourceBodyAccepted, bodySubbag⟩ := bodyCallsSubbag
  have sourceBodyEq : sourceBodyCalls = callsFrontier rules body := by
    exact (callsFrontier_eq_of_success rules body (2 * treeNodeCount copiedBody)
      sourceBodyCalls sourceBodyAccepted).symm
  rw [sourceBodyEq] at bodySubbag
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  obtain ⟨sourceParametersRootEmpty, copiedParametersRootEmpty⟩ :=
    parameterShape.rootCandidates_empty rules
  have sourceParametersFrontier :
      callsFrontier rules (.list parameters) = callsFrontierMany rules parameters := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [sourceParametersRootEmpty]
  have copiedParametersFrontier :
      callsFrontier rules (.list copiedParameters) =
        callsFrontierMany rules copiedParameters := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [copiedParametersRootEmpty]
  have sourceFrontier : callsFrontier rules evidence.template =
      callsFrontierMany rules parameters ++ callsFrontier rules result ++
        callsFrontier rules body := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, noLambdaCandidates, callsFrontierMany, headFrontier,
      sourceParametersFrontier]
  have outputFrontier : callsFrontier rules rootOutput =
      callsFrontierMany rules copiedParameters ++ callsFrontier rules result ++
        callsFrontier rules copiedBody := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, noLambdaCandidates, callsFrontierMany, headFrontier,
      copiedParametersFrontier]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier]
    simpa [List.append_assoc] using
      ListSubbag.append
        (ListSubbag.append parametersSubbag
          (ListSubbag.refl (callsFrontier rules result))) bodySubbag
  have noHoleCalls := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        noHoleCalls.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  have outputWithLiteralSuffix : ListSubbag (callsFrontier rules rootOutput)
      (dependencies ++ rootLiteralAtomTargets rules (evidence.holes.map Prod.fst)
        evidence.template) := ListSubbag.append_suffix outputSubbagTemplate
  rw [childrenEq]
  exact outputWithLiteralSuffix

/-- The same lambda frontier bound needs only rank-relevant evidence for the
    body, so callers can handle nested binder copies without proving that the
    body keeps every tree position unchanged. -/
theorem RootExpansionEvidence.lambda_output_frontier_subbag_at_split_rankRelevant
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (parameters : List Tree) (result body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, result, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (originalNames : List String)
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodyRank : CopyRankRelevantForRules (macroNames rules) evidence.origin
      evidence.holes rules body)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed atom occurs holeMember
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro sourceHead replacement found
    simp [lookup] at found
  have lambdaNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      (.list [.atom head, .list parameters, result, body]) := by
    intro atom occurs holeMember
    apply noTemplateHoles atom ?_ holeMember
    simpa [templateShape] using occurs
  have notHole' : lookup head.name evidence.holes = none := by
    cases found : lookup head.name evidence.holes with
    | none => rfl
    | some argument => simp [Option.isNone, found] at notHole
  have rankResult := copyWithMacros_lambda_rankRelevant_of_components
    (macroNames rules) evidence.origin rules generatedAvoid evidence.holes head parameters
    result body originalNames lambdaForm notMacro notHole' noLambdaCandidates
    parameterNamesMatch parametersDistinct bodyRank
  obtain ⟨_atomRoot, outputSubbagTemplate⟩ := rankResult (copyFuel + 1) [] fresh
    rootOutput final emptyBinderForm lambdaNoHoles
    (by simpa [templateShape] using evidence.copied)
  have noHoleCalls := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        noHoleCalls.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  have outputSubbagEvidence : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [templateShape]
    exact outputSubbagTemplate
  rw [templateFrontierEq] at outputSubbagEvidence
  rw [childrenEq]
  exact ListSubbag.append_suffix outputSubbagEvidence

theorem RootExpansionEvidence.shapePreserving_output_frontier_subbag_at_split
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (shapeCopies : ShapePreservingTreeCopy evidence.origin evidence.holes []
      evidence.template rootOutput)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template))
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed
      atom occurs holeMember
  have outputCopiesSubbag := shapeCopies.calls_subbag_of_noHoles noTemplateHoles
    (by intro sourceHead replacement renameFound arity; simp [lookup] at renameFound)
    (2 * treeNodeCount rootOutput) (callsFrontier rules rootOutput)
    (callsFrontier_spec rules rootOutput)
  obtain ⟨sourceTargets, sourceAccepted, outputSubbag⟩ := outputCopiesSubbag
  have sourceFrontierEq := callsFrontier_eq_of_success rules evidence.template
    (2 * treeNodeCount rootOutput) sourceTargets sourceAccepted
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateDependenciesEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  have outputSubbagDependencies : ListSubbag (callsFrontier rules rootOutput)
      dependencies := by
    have targetsEq : sourceTargets = dependencies := sourceFrontierEq.symm.trans
      templateDependenciesEq
    rw [targetsEq] at outputSubbag
    exact outputSubbag
  rw [childrenEq]
  exact ListSubbag.append_suffix outputSubbagDependencies

theorem ShapePreservingTreeCopy.source_atom_of_atom_output
    {copyOrigin : Nat} {holes : Holes} {renames : Renames}
    {source copied : Tree} {outputHead : Atom}
    (copies : ShapePreservingTreeCopy copyOrigin holes renames source copied)
    (copiedAtom : copied = .atom outputHead) :
    ∃ sourceHead, source = .atom sourceHead := by
  cases source with
  | atom sourceHead => exact ⟨sourceHead, rfl⟩
  | list sourceItems =>
      cases copies with
      | list children => cases copiedAtom

/-- Package the checked output-atom coverage as a liftable context witness.
    This discharges the operator-position exception for both literal atoms
    and atoms returned through formal-hole substitution. -/
theorem ExpansionContextFrontierLiftable.of_checked_output_atom_head
    {rules : List (Nat × Tree)} {graph : CheckedMacroGraph rules}
    {copyFuel fresh final : Nat} {rootInput : Tree} {outputHead templateHead : Atom}
    (after : List Tree)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput (.atom outputHead) final)
    (templateShape : evidence.template = .atom templateHead)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template))
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 rootInput).isNone = true) :
    ExpansionContextFrontierLiftable rules graph
      (.listWrap (.selected [] after (.hole rootInput (.atom outputHead)))) := by
  exact .outputAtomHead after evidence beforeRows afterRows split firstMatch
    (evidence.output_atom_candidates_subbag_staticChildren graph after.length templateShape parsed
      beforeRows afterRows split)

/-- Build a liftable context directly from its structural witness. A copied
    atom in operator position is handled at the exact list wrapper where it
    introduces new candidates; all other wrappers preserve their candidates. -/
theorem ExpansionContextFrontierLiftable.of_checked_context
    {rules : List (Nat × Tree)} {graph : CheckedMacroGraph rules}
    {copyFuel fresh final : Nat} {rootInput rootOutput sourceTree targetTree : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (context : ExpansionContext rootInput rootOutput sourceTree targetTree)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 rootInput).isNone = true)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template))
    (atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) :
    ExpansionContextFrontierLiftable rules graph context := by
  refine ExpansionContext.rec
    (motive_1 := fun rootInput rootOutput _ _ contextProof =>
      ∀ (ev : RootExpansionEvidence rules (copyFuel + 1) fresh rootInput rootOutput final),
      ∀ beforeRows afterRows,
        rules = beforeRows ++ (ev.origin, ev.rule) :: afterRows →
        (∀ prior, prior ∈ beforeRows → (matchRule prior.2 rootInput).isNone = true) →
        parameters ev.rule = some (ev.holes.map Prod.fst, ev.template) →
        (∀ outputHead, rootOutput = .atom outputHead →
          ∃ templateHead, ev.template = .atom templateHead) →
        ExpansionContextFrontierLiftable rules graph contextProof)
    (motive_2 := fun rootInput rootOutput inputs outputs contextProof =>
      ∀ (ev : RootExpansionEvidence rules (copyFuel + 1) fresh rootInput rootOutput final),
      ∀ beforeRows afterRows,
        rules = beforeRows ++ (ev.origin, ev.rule) :: afterRows →
        (∀ prior, prior ∈ beforeRows → (matchRule prior.2 rootInput).isNone = true) →
        parameters ev.rule = some (ev.holes.map Prod.fst, ev.template) →
        (∀ outputHead, rootOutput = .atom outputHead →
          ∃ templateHead, ev.template = .atom templateHead) →
        ExpansionListContextFrontierBuild rules graph contextProof)
    ?_ ?_ ?_ ?_ context evidence beforeRows afterRows split firstMatch parsed atomTemplate
  · intro input output _ev _beforeRows _afterRows _split _firstMatch _parsed _atomTemplate
    exact .root
  · intro rootInput rootOutput inputs outputs contextProof listIH ev beforeRows afterRows
      rowsSplit rowsFirst parsed' atomTemplate'
    exact (listIH ev beforeRows afterRows rowsSplit rowsFirst parsed' atomTemplate').2
  · intro before after rootInput rootOutput input output inner innerIH ev beforeRows
      afterRows rowsSplit rowsFirst parsed' atomTemplate'
    obtain ⟨inputHead, inputArguments, inputShape⟩ := ev.input_call_shape
    let innerLiftable := innerIH ev beforeRows afterRows rowsSplit rowsFirst parsed' atomTemplate'
    let listLiftable := ExpansionListContextFrontierLiftable.selected before after innerLiftable
    cases before with
    | nil =>
        cases inner with
        | hole _ _ =>
            cases rootOutput with
            | atom outputHead =>
                obtain ⟨templateHead, templateShape⟩ := atomTemplate' outputHead rfl
                exact ⟨listLiftable, .outputAtomHead after ev beforeRows afterRows rowsSplit
                  rowsFirst (ev.output_atom_candidates_subbag_staticChildren graph after.length
                    templateShape parsed' beforeRows afterRows rowsSplit)⟩
            | list outputItems =>
                exact ⟨listLiftable, .listWrap listLiftable (by
                  simp [callsRootCandidates, inputShape])⟩
        | listWrap nested =>
            exact ⟨listLiftable, .listWrap listLiftable (by simp [callsRootCandidates])⟩
    | cons head beforeTail =>
        have wrapped : ExpansionContextFrontierLiftable rules graph
            (.listWrap (.selected (head :: beforeTail) after inner)) :=
          .listWrap listLiftable (by
            cases head <;> simp [callsRootCandidates, List.length_append])
        exact ⟨listLiftable, wrapped⟩
  · intro head rootInput rootOutput inputs outputs inner innerBuild ev beforeRows afterRows
      rowsSplit rowsFirst parsed' atomTemplate'
    let innerResult := innerBuild ev beforeRows afterRows rowsSplit rowsFirst parsed' atomTemplate'
    let listLiftable := ExpansionListContextFrontierLiftable.preserveHead head innerResult.1
    have lengthEq := inner.frontierLift_length_eq
    have stableEq : callsRootCandidates rules [] (head :: inputs) =
        callsRootCandidates rules [] (head :: outputs) := by
      cases head with
      | atom atom =>
          simpa [callsRootCandidates] using
            congrArg (fun length => targetsOfSignature atom.name length 0 rules) lengthEq
      | list items => simp [callsRootCandidates]
    have wrapped : ExpansionContextFrontierLiftable rules graph
        (.listWrap (.preserveHead head inner)) :=
      ExpansionContextFrontierLiftable.listWrap listLiftable stableEq
    exact ⟨listLiftable, wrapped⟩

theorem CStep.frontier_block_of_liftable_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (conditions : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierLiftable rules graph context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
          (∀ prior, prior ∈ beforeRows →
            (matchRule prior.2 rootInput).isNone = true)) →
        ListSubbag (callsFrontier rules rootOutput)
          (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  obtain ⟨rootInput, rootOutput, evidenceNonempty, context⟩ :=
    CStep.expansionContext rules step
  have sourceFuelEq : source.fuel = target.fuel + 1 := by
    rcases step with ⟨expanded, finalFresh, fuelEq, _progressed, _targetEq⟩
    exact fuelEq
  have evidenceNonemptySucc :
      Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh) := by
    rcases evidenceNonempty with ⟨sourceEvidence⟩
    exact ⟨sourceFuelEq ▸ sourceEvidence⟩
  let evidenceNonempty := evidenceNonemptySucc
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨liftable, outputCoveredForPrefix⟩ := conditions evidenceNonempty context
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    evidence.first_match_prefix
  have outputCovered := outputCoveredForPrefix selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have rootBlock := selected.root_frontier_block_of_output_subbag graph beforeRows
    afterRows split firstMatch outputCovered
  exact liftable.frontierExpansionBlock_lift rootBlock

structure LambdaRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  parameters : List Tree
  resultExpr : Tree
  lambdaBody : Tree
  originalNames : List String
  templateShape : evidence.template =
    .list [.atom head, .list parameters, resultExpr, lambdaBody]
  lambdaForm : head.name = "lambda"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  noLambdaCandidates : targetsOfSignature head.name 3 0 rules = []
  parameterNamesMatch : parameterNames parameters = some originalNames
  parametersDistinct : Lexical.distinctNames originalNames = true
  bodyShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes lambdaBody
  parsed : MacroTermination.parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

structure LambdaRootRankRelevantFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  parameters : List Tree
  resultExpr : Tree
  lambdaBody : Tree
  originalNames : List String
  templateShape : evidence.template =
    .list [.atom head, .list parameters, resultExpr, lambdaBody]
  lambdaForm : head.name = "lambda"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  noLambdaCandidates : targetsOfSignature head.name 3 0 rules = []
  parameterNamesMatch : parameterNames parameters = some originalNames
  parametersDistinct : Lexical.distinctNames originalNames = true
  bodyRank : CopyRankRelevantForRules (macroNames rules) evidence.origin
    evidence.holes rules lambdaBody
  parsed : MacroTermination.parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

theorem LambdaRootRankRelevantFacts.toRootCopyReductionFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final}
    (facts : LambdaRootRankRelevantFacts evidence)
    (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    (∀ outputHead, output = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules output)
      (staticChildren graph.edges beforeRows.length) := by
  have accepted := evidence.copied
  rw [facts.templateShape] at accepted
  obtain ⟨copiedParameters, _names, _next, copiedBody, _parameterCopy, _bodyCopy,
      outputShape⟩ :=
    MacroTermination.copyWithMacros_lambda_parts (macroNames rules) copyFuel evidence.origin
      fresh final evidence.holes [] facts.head facts.parameters facts.resultExpr facts.lambdaBody
      output facts.originalNames facts.lambdaForm facts.notMacro
      (by simpa [Option.isNone] using facts.notHole) facts.parameterNamesMatch
      facts.parametersDistinct accepted
  constructor
  · intro outputHead outputEq
    have impossible :
        Tree.list [.atom facts.head, .list copiedParameters, facts.resultExpr, copiedBody] =
          Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  · exact evidence.lambda_output_frontier_subbag_at_split_rankRelevant graph generatedAvoid
      facts.head facts.parameters facts.resultExpr facts.lambdaBody facts.templateShape
      facts.lambdaForm facts.notMacro facts.notHole facts.noLambdaCandidates
      facts.originalNames facts.parameterNamesMatch facts.parametersDistinct facts.bodyRank
      beforeRows afterRows split facts.parsed

def LambdaRootCopyFacts.of_counterNeutralBody
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (originalNames : List String)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LambdaRootCopyFacts evidence := by
  exact ⟨head, parameters, resultExpr, body, originalNames, templateShape,
    lambdaForm, notMacro, notHole, noLambdaCandidates, parameterNamesMatch,
    parametersDistinct,
    copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
      evidence.holes body bodySafe,
    parsed⟩

/-- A CStep whose selected expansion is a lambda template with a neutral
    body induces the checked ranked block replacement. The lambda-copy facts
    expose freshened parameters and keep their generated names from adding
    static calls; the context traversal then lifts the root block to the full
    source and target trees. -/
theorem CStep.frontier_block_of_lambda_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      LambdaRootCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have selectedCopied := selected.copied
  rw [selectedFacts.templateShape] at selectedCopied
  obtain ⟨copiedParameters, _names, _next, copiedBody, _parameterShape,
      _parameterCopies, _namesBinderForm, _bodyShape, outputShape⟩ :=
    copyWithMacros_lambda_parameter_body_shapes_of_copyShape (macroNames rules) target.fuel
      selected.origin source.fresh selected.holes selectedFacts.head
      selectedFacts.parameters selectedFacts.resultExpr selectedFacts.lambdaBody rootOutput
      target.fresh selectedFacts.originalNames selectedFacts.lambdaForm
      selectedFacts.notMacro selectedFacts.notHole selectedFacts.parameterNamesMatch
      selectedFacts.parametersDistinct selectedFacts.bodyShapeAll selectedCopied
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    have impossible : Tree.list [.atom selectedFacts.head,
        .list copiedParameters, selectedFacts.resultExpr, copiedBody] = Tree.atom outputHead :=
      outputShape.symm.trans outputEq
    cases impossible
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch selectedFacts.parsed atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  obtain ⟨split', firstMatch'⟩ := splitAndFirst
  let facts' := facts evidenceNonempty context selected' beforeRows' afterRows'
    ⟨split', firstMatch'⟩
  exact selected'.lambda_output_frontier_subbag_at_split graph facts'.head
    facts'.parameters facts'.resultExpr facts'.lambdaBody facts'.templateShape facts'.lambdaForm
    facts'.notMacro facts'.notHole facts'.noLambdaCandidates facts'.originalNames
    facts'.parameterNamesMatch facts'.parametersDistinct facts'.bodyShapeAll
    generatedAvoid beforeRows' afterRows' split' facts'.parsed

/-- Turn a syntax-preserving copy certificate into the concrete ranked block
    annotation for a `CStep`. The caller supplies the structural copier and
    context-lifting cases; the selected ordered graph row and its output
    frontier coverage are derived here. -/
theorem CStep.frontier_block_of_shapePreserving_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (conditions : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierLiftable rules graph context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
          (∀ prior, prior ∈ beforeRows →
            (matchRule prior.2 rootInput).isNone = true)) →
        ShapePreservingTreeCopy selected.origin selected.holes []
          selected.template rootOutput ∧
        parameters selected.rule =
          some (selected.holes.map Prod.fst, selected.template)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  obtain ⟨liftable, copyFacts⟩ := conditions evidenceNonempty context
  refine ⟨liftable, ?_⟩
  intro selected beforeRows afterRows splitAndFirst
  obtain ⟨split, firstMatch⟩ := splitAndFirst
  obtain ⟨shapeCopies, parsed⟩ :=
    copyFacts selected beforeRows afterRows ⟨split, firstMatch⟩
  exact selected.shapePreserving_output_frontier_subbag_at_split graph
    shapeCopies parsed beforeRows afterRows split

/-- Combine the structural copier witness with the automatic context
    traversal. Callers provide only the selected copy's shape certificate and
    parsed rule; context candidate stability is derived from the context itself. -/
theorem CStep.frontier_block_of_shape_copy_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (copyFacts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      ShapePreservingTreeCopy selected.origin selected.holes []
        selected.template rootOutput ∧
      parameters selected.rule =
        some (selected.holes.map Prod.fst, selected.template)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_shapePreserving_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  have selectedFacts := copyFacts evidenceNonempty context selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    exact selectedFacts.1.source_atom_of_atom_output outputEq
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context (graph := graph)
      selected context beforeRows afterRows split firstMatch selectedFacts.2
        atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  exact copyFacts evidenceNonempty context selected' beforeRows' afterRows' splitAndFirst

/-- An empty match has no case rows, so the copier treats its two items as
    ordinary list elements. Prove its copy shape from the elementwise neutral
    copier even though `match` itself is conservatively excluded from
    `CounterNeutralTree` at list-head position. -/
theorem RootExpansionEvidence.empty_match_shapePreserving_copy
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (matchHead : Atom) (scrutinee : Tree)
    (templateShape : evidence.template = .list [.atom matchHead, scrutinee])
    (matchForm : matchHead.name = "match")
    (notMacro : (macroNames rules).contains matchHead.name = false)
    (notHole : (lookup matchHead.name evidence.holes).isNone = true)
    (scrutineeSafe : CounterNeutralTree (macroNames rules) scrutinee) :
    ShapePreservingTreeCopy evidence.origin evidence.holes []
      evidence.template rootOutput := by
  have accepted := evidence.copied
  rw [templateShape] at accepted
  unfold copyWithMacros at accepted
  rw [copyWithMacros_empty_match_uses_copyMany (macroNames rules) copyFuel
    evidence.origin evidence.holes [] fresh matchHead scrutinee matchForm notMacro notHole]
    at accepted
  cases copyFuel with
  | zero => simp [copyManyWithMacros, operations] at accepted
  | succ childFuel =>
      cases listResult : (operations (macroNames rules) (childFuel + 1)).copyMany
          evidence.origin evidence.holes [] fresh [.atom matchHead, scrutinee] with
      | none => simp [listResult] at accepted
      | some result =>
        rcases result with ⟨items, copiedFinal⟩
        simp [listResult] at accepted
        obtain ⟨outputEq, _finalEq⟩ := accepted
        have listAccepted : copyManyWithMacros (macroNames rules) (childFuel + 1)
            evidence.origin evidence.holes [] fresh [.atom matchHead, scrutinee] =
              some (items, copiedFinal) := by
          simpa [copyManyWithMacros] using listResult
        have headSafe : CounterNeutralTree (macroNames rules) (.atom matchHead) :=
          .atom matchHead
        have itemsSafe : CounterNeutralTrees (macroNames rules)
            [.atom matchHead, scrutinee] :=
          .cons (.atom matchHead) headSafe [scrutinee]
            (.cons scrutinee scrutineeSafe [] .nil)
        have copies := copyManyWithMacros_counterNeutralTrees_copies
          (macroNames rules) [.atom matchHead, scrutinee] itemsSafe childFuel
          evidence.origin fresh evidence.holes [] items copiedFinal listAccepted
        simpa only [templateShape, outputEq] using
          (ShapePreservingTreeCopy.list copies.toShapePreserving)

structure EmptyMatchRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutinee : Tree
  templateShape : evidence.template = .list [.atom head, scrutinee]
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeSafe : CounterNeutralTree (macroNames rules) scrutinee
  parsed : MacroTermination.parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

/-- Rank-decrease result for the two-element `match` syntax with no case rows.
    Its conditions assert that dispatch takes ordinary `copyMany` and that
    the scrutinee follows the neutral recursive copier. -/
theorem CStep.empty_match_rank_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      EmptyMatchRootCopyFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := step.frontier_block_of_shape_copy_conditions graph
    (by
      intro rootInput rootOutput evidenceNonempty context selected beforeRows afterRows
        splitAndFirst
      obtain ⟨split, firstMatch⟩ := splitAndFirst
      let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
        ⟨split, firstMatch⟩
      exact ⟨selected.empty_match_shapePreserving_copy selectedFacts.head
        selectedFacts.scrutinee selectedFacts.templateShape selectedFacts.matchForm
        selectedFacts.notMacro selectedFacts.notHole selectedFacts.scrutineeSafe,
        selectedFacts.parsed⟩)
  exact block.toRankFrontierBlock graph.ranksAccepted |>.profile_decreases

structure MacroCallRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  arguments : List Tree
  templateShape : evidence.template = .list (.atom head :: arguments)
  knownMacro : (macroNames rules).contains head.name = true
  headNotHole : lookup head.name evidence.holes = none
  argumentsSafe : CounterNeutralTrees (macroNames rules) arguments
  parsed : MacroTermination.parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

/-- A one-row default match preserves every tree position when its scrutinee
    and body use the ordinary recursive copier. -/
private theorem copyWithMacros_default_match_shapePreserving_succ
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (matchHead : Atom) (scrutinee body output : Tree)
    (matchForm : matchHead.name = "match")
    (matchNotMacro : macros.contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels macros origin holes scrutinee)
    (bodyShapeAll : CopyShapeAtAllFuels macros origin holes body)
    (accepted : copyWithMacros macros (fuel + 2) origin holes renames fresh
      (.list [.atom matchHead, scrutinee, .list [.list [], body]]) =
        some (output, final)) :
    ShapePreservingTreeCopy origin holes renames
      (.list [.atom matchHead, scrutinee, .list [.list [], body]]) output := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, outputEq⟩ :=
    MacroTermination.copyWithMacros_match_tree_default_parts macros (fuel + 1)
      origin fresh final holes renames matchHead scrutinee (.list [.list [], body])
      output matchForm matchNotMacro matchNotHole accepted
  have scrutineeCopies := scrutineeShapeAll (fuel + 1) renames fresh
    copiedScrutinee afterScrutinee (by simpa [copyWithMacros] using scrutineeAccepted)
  have casesAccepted' : copyCasesWithMacros macros (fuel + 1) origin holes renames
      afterScrutinee [.list [.list [], body]] = some (copiedCases, final) := by
    simpa [copyCasesWithMacros] using casesAccepted
  obtain ⟨copiedBody, afterBody, copiedTail, bodyAccepted, tailAccepted, casesShape⟩ :=
    MacroTermination.copyCasesWithMacros_default_parts macros fuel origin afterScrutinee
      final holes renames body [] copiedCases casesAccepted'
  have tailEmpty : copiedTail = [] := by
    cases fuel with
    | zero => simp [copyCasesWithMacros, operations] at tailAccepted
    | succ fuel =>
        have pairEq : ([], afterBody) = (copiedTail, final) := by
          simpa [copyCasesWithMacros, operations] using tailAccepted
        exact congrArg Prod.fst pairEq.symm
  have casesShape' : copiedCases = [.list [.list [], copiedBody]] := by
    simpa [tailEmpty] using casesShape
  have bodyCopies : ShapePreservingTreeCopy origin holes renames body copiedBody := by
    cases fuel with
    | zero => simp [copyWithMacros, operations] at bodyAccepted
    | succ fuel =>
        exact bodyShapeAll (fuel + 1) renames afterScrutinee copiedBody afterBody
          (by simpa [copyWithMacros] using bodyAccepted)
  have caseRow : ShapePreservingTreeCopy origin holes renames
      (.list [.list [], body]) (.list [.list [], copiedBody]) := by
    apply ShapePreservingTreeCopy.list
    exact ShapePreservingTreesCopy.cons
      (ShapePreservingTreeCopy.list ShapePreservingTreesCopy.nil)
      (ShapePreservingTreesCopy.cons bodyCopies ShapePreservingTreesCopy.nil)
  have outputShape : output =
      .list [.atom matchHead, copiedScrutinee, .list [.list [], copiedBody]] := by
    rw [outputEq, casesShape']
  rw [outputShape]
  apply ShapePreservingTreeCopy.list
  exact ShapePreservingTreesCopy.cons
    (ShapePreservingTreeCopy.unchangedAtom (source := matchHead))
    (ShapePreservingTreesCopy.cons scrutineeCopies
      (ShapePreservingTreesCopy.cons caseRow ShapePreservingTreesCopy.nil))

theorem copyWithMacros_default_match_shapePreserving
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (matchHead : Atom) (scrutinee body output : Tree)
    (matchForm : matchHead.name = "match")
    (matchNotMacro : macros.contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels macros origin holes scrutinee)
    (bodyShapeAll : CopyShapeAtAllFuels macros origin holes body)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom matchHead, scrutinee, .list [.list [], body]]) =
        some (output, final)) :
    ShapePreservingTreeCopy origin holes renames
      (.list [.atom matchHead, scrutinee, .list [.list [], body]]) output := by
  cases fuel with
  | zero =>
      obtain ⟨_, _, _, scrutineeAccepted, _, _⟩ :=
        MacroTermination.copyWithMacros_match_tree_default_parts macros 0 origin fresh final
          holes renames matchHead scrutinee (.list [.list [], body]) output
          matchForm matchNotMacro matchNotHole accepted
      simp [operations] at scrutineeAccepted
  | succ fuel =>
      exact copyWithMacros_default_match_shapePreserving_succ macros fuel origin fresh final
        holes renames matchHead scrutinee body output matchForm matchNotMacro matchNotHole
        scrutineeShapeAll bodyShapeAll accepted

/-- A default-match subtree inherits the all-fuels copy-shape invariant from
    its scrutinee and default body. -/
theorem copyShapeAtAllFuels_of_defaultMatch
    (macros : List String) (origin : Nat) (holes : Holes)
    (head : Atom) (scrutinee body : Tree)
    (matchForm : head.name = "match")
    (matchNotMacro : macros.contains head.name = false)
    (matchNotHole : (lookup head.name holes).isNone = true)
    (scrutineeShape : CopyShapeAtAllFuels macros origin holes scrutinee)
    (bodyShape : CopyShapeAtAllFuels macros origin holes body) :
    CopyShapeAtAllFuels macros origin holes
      (.list [.atom head, scrutinee, .list [.list [], body]]) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations, matchForm, matchNotMacro,
      matchNotHole] at accepted
  | succ fuel =>
      exact copyWithMacros_default_match_shapePreserving macros fuel origin fresh
        final holes renames head scrutinee body copied matchForm matchNotMacro
        matchNotHole scrutineeShape bodyShape (by simpa using accepted)

private theorem copyParameters_empty_result (macros : List String) (fuel : Nat)
    (holes : Holes) (renames : Renames) (fresh : Nat)
    (copied : List Tree) (names : Renames) (final : Nat)
    (accepted : (operations macros fuel).copyParameters holes renames fresh [] =
      some (copied, names, final)) :
    copied = [] ∧ names = renames ∧ final = fresh := by
  cases fuel with
  | zero => simp [operations] at accepted
  | succ fuel =>
      have tupleEq : ([], renames, fresh) = (copied, names, final) := by
        apply Option.some.inj
        simpa [operations] using accepted
      cases tupleEq
      exact ⟨rfl, rfl, rfl⟩

/-- A zero-parameter lambda inherits the all-fuels shape invariant from its
    body. With no binders, the general positional tree-copy relation applies
    to the full wrapper. -/
theorem copyShapeAtAllFuels_of_zeroParameterLambda
    (macros : List String) (origin : Nat) (holes : Holes)
    (head : Atom) (result body : Tree)
    (lambdaForm : head.name = "lambda")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (bodyShape : CopyShapeAtAllFuels macros origin holes body) :
    CopyShapeAtAllFuels macros origin holes
      (.list [.atom head, .list [], result, body]) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      obtain ⟨copiedParameters, names, next, copiedBody, parameterCopy, bodyCopy,
        outputShape⟩ :=
        copyWithMacros_lambda_parts macros fuel origin fresh final holes renames head []
          result body copied [] lambdaForm notMacro notHole (by rfl) (by decide) accepted
      have parameterResult := copyParameters_empty_result macros fuel holes renames fresh
        copiedParameters names next parameterCopy
      have bodyAccepted : copyWithMacros macros fuel origin holes renames fresh body =
          some (copiedBody, final) := by
        simpa [copyWithMacros, parameterResult.2.1, parameterResult.2.2] using bodyCopy
      have bodyCopies := bodyShape fuel renames fresh copiedBody final bodyAccepted
      rw [outputShape, parameterResult.1]
      apply ShapePreservingTreeCopy.list
      exact ShapePreservingTreesCopy.cons
        (ShapePreservingTreeCopy.unchangedAtom (source := head))
        (ShapePreservingTreesCopy.cons (ShapePreservingTreeCopy.list
          ShapePreservingTreesCopy.nil)
          (ShapePreservingTreesCopy.cons (ShapePreservingTreeCopy.identity result)
            (ShapePreservingTreesCopy.cons bodyCopies ShapePreservingTreesCopy.nil)))

private theorem copyBindings_empty_result (macros : List String) (fuel origin : Nat)
    (holes : Holes) (outside names : Renames) (fresh : Nat)
    (copied : List Tree) (finalNames : Renames) (final : Nat)
    (accepted : (operations macros fuel).copyBindings origin holes outside names fresh [] =
      some (copied, finalNames, final)) :
    copied = [] ∧ finalNames = names ∧ final = fresh := by
  cases fuel with
  | zero => simp [operations] at accepted
  | succ fuel =>
      have tupleEq : ([], names, fresh) = (copied, finalNames, final) := by
        apply Option.some.inj
        simpa [operations] using accepted
      cases tupleEq
      exact ⟨rfl, rfl, rfl⟩

/-- An empty-binding let form inherits the all-fuels shape invariant from its
    body; the binding phase leaves both the rename table and fresh counter
    unchanged. -/
theorem copyShapeAtAllFuels_of_emptyLet
    (macros : List String) (origin : Nat) (holes : Holes)
    (head : Atom) (body : Tree)
    (letForm : head.name = "let")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (bodyShape : CopyShapeAtAllFuels macros origin holes body) :
    CopyShapeAtAllFuels macros origin holes (.list [.atom head, .list [], body]) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      obtain ⟨copiedBindings, names, next, copiedBody, bindingCopy, bodyCopy,
        outputShape⟩ :=
        copyWithMacros_let_parts macros fuel origin fresh final holes renames head []
          body copied [] letForm notMacro notHole (by rfl) (by decide) accepted
      have bindingResult := copyBindings_empty_result macros fuel origin holes renames renames
        fresh copiedBindings names next bindingCopy
      have bodyAccepted : copyWithMacros macros fuel origin holes renames fresh body =
          some (copiedBody, final) := by
        simpa [copyWithMacros, bindingResult.2.1, bindingResult.2.2] using bodyCopy
      have bodyCopies := bodyShape fuel renames fresh copiedBody final bodyAccepted
      rw [outputShape, bindingResult.1]
      apply ShapePreservingTreeCopy.list
      exact ShapePreservingTreesCopy.cons
        (ShapePreservingTreeCopy.unchangedAtom (source := head))
        (ShapePreservingTreesCopy.cons (ShapePreservingTreeCopy.list
          ShapePreservingTreesCopy.nil)
          (ShapePreservingTreesCopy.cons bodyCopies ShapePreservingTreesCopy.nil))

/-- A literal macro call at the selected template root also yields a checked
    rank block when its argument copier follows the neutral recursive path. -/
theorem CStep.frontier_block_of_macro_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MacroCallRootCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_shape_copy_conditions graph
  intro rootInput rootOutput evidenceNonempty context selected beforeRows afterRows splitAndFirst
  let rootFacts := facts evidenceNonempty context selected beforeRows afterRows splitAndFirst
  have selectedCopied := selected.copied
  rw [rootFacts.templateShape] at selectedCopied
  have copiedShape := copyWithMacros_root_macro_call_shapePreserving
    (macroNames rules) target.fuel selected.origin source.fresh selected.holes rootFacts.head
    rootFacts.arguments rootOutput target.fresh rootFacts.knownMacro
    (by simpa using rootFacts.headNotHole) rootFacts.argumentsSafe selectedCopied
  have copiedShape' : ShapePreservingTreeCopy selected.origin selected.holes []
      selected.template rootOutput := by
    rw [rootFacts.templateShape]
    exact copiedShape
  exact ⟨copiedShape', rootFacts.parsed⟩

structure MatchDefaultRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutinee : Tree
  matchBody : Tree
  templateShape : evidence.template =
    .list [.atom head, scrutinee, .list [.list [], matchBody]]
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes scrutinee
  bodyShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes matchBody
  parsed : MacroTermination.parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def MatchDefaultRootCopyFacts.of_counterNeutralChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, scrutinee, .list [.list [], body]])
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : CounterNeutralTree (macroNames rules) scrutinee)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchDefaultRootCopyFacts evidence := by
  exact ⟨head, scrutinee, body, templateShape, matchForm, notMacro, notHole,
    copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
      evidence.holes scrutinee scrutineeSafe,
    copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
      evidence.holes body bodySafe,
    parsed⟩

/-- A one-row default match at the selected template root yields a checked
    rank block when both its scrutinee and body use the ordinary copier. -/
theorem CStep.frontier_block_of_match_default_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchDefaultRootCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_shape_copy_conditions graph
  intro rootInput rootOutput evidenceNonempty context selected beforeRows afterRows splitAndFirst
  let rootFacts := facts evidenceNonempty context selected beforeRows afterRows splitAndFirst
  have selectedCopied := selected.copied
  rw [rootFacts.templateShape] at selectedCopied
  have copiedShape := copyWithMacros_default_match_shapePreserving
    (macroNames rules) target.fuel selected.origin source.fresh target.fresh selected.holes []
    rootFacts.head rootFacts.scrutinee rootFacts.matchBody rootOutput rootFacts.matchForm
    rootFacts.notMacro rootFacts.notHole rootFacts.scrutineeShapeAll rootFacts.bodyShapeAll
    selectedCopied
  have copiedShape' : ShapePreservingTreeCopy selected.origin selected.holes []
      selected.template rootOutput := by
    rw [rootFacts.templateShape]
    exact copiedShape
  exact ⟨copiedShape', rootFacts.parsed⟩

theorem copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels
    (macros : List String) (copyOrigin : Nat) (holes : Holes) (tree : Tree)
    (copyShapes : CopyShapeAtAllFuels macros copyOrigin holes tree) :
    CopyRankRelevantAtAllFuels macros copyOrigin holes tree := by
  intro rules generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  have shape := copyShapes fuel renames fresh copied final accepted
  constructor
  · intro outputHead outputEq
    exact shape.source_atom_of_atom_output outputEq
  · have noRenamedMacroCandidates : ∀ (sourceHead replacement : Atom),
        lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
      intro sourceHead replacement found arity
      exact RenameValuesHaveBinderForm.noMacroCandidates generatedAvoid
        binderForm sourceHead replacement found arity
    obtain ⟨sourceTargets, sourceAccepted, subbag⟩ :=
      shape.calls_subbag_of_noHoles noHoles noRenamedMacroCandidates
        (2 * treeNodeCount copied) (callsFrontier rules copied)
        (callsFrontier_spec rules copied)
    have sourceFrontierEq := callsFrontier_eq_of_success rules tree
      (2 * treeNodeCount copied) sourceTargets sourceAccepted
    rw [← sourceFrontierEq] at subbag
    exact subbag

theorem copyRankRelevantForRules_of_copyShapeAtAllFuels
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (rules : List (Nat × Tree)) (tree : Tree)
    (copyShapes : CopyShapeAtAllFuels macros copyOrigin holes tree) :
    CopyRankRelevantForRules macros copyOrigin holes rules tree := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  exact (copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels macros copyOrigin holes tree
    copyShapes) generatedAvoid fuel renames fresh copied final binderForm noHoles accepted


inductive CounterNeutralBindings (macros : List String) : List Tree → Prop where
  | nil : CounterNeutralBindings macros []
  | cons (name : Atom) (annotation value : Tree) (tail : List Tree) :
      CounterNeutralTree macros value →
      CounterNeutralBindings macros tail →
      CounterNeutralBindings macros
        (.list [.list [.atom name, annotation], value] :: tail)

inductive ShapePreservingBindingsCopy (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (outside : Renames) : List Tree → List Tree → Prop where
  | nil : ShapePreservingBindingsCopy macros copyOrigin holes outside [] []
  | cons {sourceName : Atom} {copiedName annotation value copiedValue : Tree}
      {sourceTail copiedTail : List Tree} :
      (∃ (binderNames : Renames) (generated : Atom) (counter : Nat),
        copiedName = .atom generated ∧
        ShapePreservingTreeCopy copyOrigin holes binderNames
          (.atom sourceName) copiedName ∧
        lookup sourceName.name binderNames = some generated ∧
        generated.name = "#%nlisp" ++ toString counter ∧
        generated.token = 3 * counter + 2) →
      ShapePreservingTreeCopy copyOrigin holes outside value copiedValue →
      ShapePreservingBindingsCopy macros copyOrigin holes outside sourceTail copiedTail →
      ShapePreservingBindingsCopy macros copyOrigin holes outside
        (.list [.list [.atom sourceName, annotation], value] :: sourceTail)
        (.list [.list [copiedName, annotation], copiedValue] :: copiedTail)

inductive BindingRowsShape : List Tree → Prop where
  | nil : BindingRowsShape []
  | cons (name : Atom) (annotation value : Tree) (tail : List Tree)
      (tailShape : BindingRowsShape tail) :
      BindingRowsShape
        (.list [.list [.atom name, annotation], value] :: tail)

inductive BindingRowsWithCopyShapes (macros : List String) (copyOrigin : Nat)
    (holes : Holes) : List Tree → Prop where
  | nil : BindingRowsWithCopyShapes macros copyOrigin holes []
  | cons (name : Atom) (annotation value : Tree) (tail : List Tree) :
      CopyShapeAtAllFuels macros copyOrigin holes value →
      BindingRowsWithCopyShapes macros copyOrigin holes tail →
      BindingRowsWithCopyShapes macros copyOrigin holes
        (.list [.list [.atom name, annotation], value] :: tail)

/-- Neutral binding values provide the recursive shape certificates required
    by the let-root route. The binding names and annotations are copied by the
    dedicated binder operation; only each value needs this child invariant. -/
theorem CounterNeutralBindings.toBindingRowsWithCopyShapes
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {bindings : List Tree} (safe : CounterNeutralBindings macros bindings) :
    BindingRowsWithCopyShapes macros copyOrigin holes bindings := by
  induction safe with
  | nil => exact .nil
  | @cons name annotation value tail valueSafe tailSafe tailShapes =>
      refine .cons name annotation value tail ?_ tailShapes
      intro fuel renames fresh copied final accepted
      exact (copyWithMacros_counterNeutralTree_copies_any_fuel macros value valueSafe
        fuel copyOrigin fresh holes renames copied final accepted).toShapePreserving

inductive BindingRowsWithRankRelevantCopies (macros : List String) (copyOrigin : Nat)
    (holes : Holes) : List Tree → Prop where
  | nil : BindingRowsWithRankRelevantCopies macros copyOrigin holes []
  | cons (name : Atom) (annotation value : Tree) (tail : List Tree) :
      CopyRankRelevantAtAllFuels macros copyOrigin holes value →
      BindingRowsWithRankRelevantCopies macros copyOrigin holes tail →
      BindingRowsWithRankRelevantCopies macros copyOrigin holes
        (.list [.list [.atom name, annotation], value] :: tail)

inductive BindingRowsWithRankRelevantForRules (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (rules : List (Nat × Tree)) : List Tree → Prop where
  | nil : BindingRowsWithRankRelevantForRules macros copyOrigin holes rules []
  | cons (name : Atom) (annotation value : Tree) (tail : List Tree) :
      CopyRankRelevantForRules macros copyOrigin holes rules value →
      BindingRowsWithRankRelevantForRules macros copyOrigin holes rules tail →
      BindingRowsWithRankRelevantForRules macros copyOrigin holes rules
        (.list [.list [.atom name, annotation], value] :: tail)

theorem CounterNeutralBindings.toBindingRowsWithRankRelevantCopies
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {bindings : List Tree}
    (safe : CounterNeutralBindings macros bindings) :
    BindingRowsWithRankRelevantCopies macros copyOrigin holes bindings := by
  induction safe with
  | nil => exact .nil
  | @cons name annotation value tail valueSafe tailSafe tailRows =>
      refine .cons name annotation value tail ?_ tailRows
      exact copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels macros copyOrigin holes value
        (copyShapeAtAllFuels_of_counterNeutral macros copyOrigin holes value valueSafe)

theorem BindingRowsWithCopyShapes.toBindingRowsShape
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {rows : List Tree}
    (shapes : BindingRowsWithCopyShapes macros copyOrigin holes rows) :
    BindingRowsShape rows := by
  induction shapes with
  | nil => exact .nil
  | @cons name annotation value tail _ tailShapes ih =>
      exact .cons name annotation value tail ih

theorem copyBindings_counterNeutral_shapePreserving (macros : List String)
    (copyOrigin : Nat) :
    ∀ (fuel : Nat) (holes : Holes) (outside names : Renames) (fresh : Nat)
      (source copied : List Tree) (finalNames : Renames) (final : Nat),
      CounterNeutralBindings macros source →
      (operations macros fuel).copyBindings copyOrigin holes outside names fresh source =
        some (copied, finalNames, final) →
      ShapePreservingBindingsCopy macros copyOrigin holes outside source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes outside names fresh source copied finalNames final _ accepted
      simp [operations] at accepted
  | succ fuel ih =>
      intro holes outside names fresh source copied finalNames final safe accepted
      cases safe with
      | nil =>
          simp [operations] at accepted
          rcases accepted with ⟨rfl, rfl, rfl⟩
          exact .nil
      | @cons sourceName annotation value sourceTail valueSafe tailSafe =>
          have accepted' : copyBindingsWithMacros macros (fuel + 1) copyOrigin holes
              outside names fresh
              (.list [.list [.atom sourceName, annotation], value] :: sourceTail) =
              some (copied, finalNames, final) := by
            simpa [copyBindingsWithMacros] using accepted
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
              finalNames', binderAccepted, valueAccepted, tailAccepted, copiedEq,
              _finalNamesEq⟩ :=
            MacroTermination.copyBindingsWithMacros_cons_parts macros fuel copyOrigin holes
              outside names finalNames fresh final (.atom sourceName) annotation value sourceTail
              copied accepted'
          have binderShape := binder_success_shapePreserving copyOrigin holes names names'
            fresh next sourceName copiedName binderAccepted
          obtain ⟨generated, copiedNameEq, generatedName, generatedToken,
              namesEq, _finalCounterEq⟩ := binder_success_generated_atom
            holes names fresh sourceName copiedName names' next binderAccepted
          have generatedLookup : lookup sourceName.name names' = some generated := by
            rw [namesEq]
            simp [lookup]
          have valueCopies := copyWithMacros_counterNeutralTree_copies_any_fuel macros value
            valueSafe fuel copyOrigin next holes outside copiedValue afterValue
            (by simpa [copyWithMacros] using valueAccepted)
          have tailCopies := ih holes outside names' afterValue sourceTail copiedTail finalNames'
            final tailSafe tailAccepted
          rw [copiedEq]
          exact .cons ⟨names', generated, fresh + 1, copiedNameEq, binderShape,
            generatedLookup, generatedName, generatedToken⟩
            valueCopies.toShapePreserving tailCopies

theorem copyBindingsWithMacros_shapePreserving_of_treeCopy (macros : List String)
    (copyOrigin : Nat) :
    ∀ fuel,
      (∀ copyFuel, copyFuel ≤ fuel →
        ∀ holes renames fresh tree copied final,
        (operations macros copyFuel).copy copyOrigin holes renames fresh tree =
          some (copied, final) →
        ShapePreservingTreeCopy copyOrigin holes renames tree copied) →
      ∀ holes outside names fresh source copied finalNames final,
        BindingRowsShape source →
        copyBindingsWithMacros macros fuel copyOrigin holes outside names fresh source =
          some (copied, finalNames, final) →
        ShapePreservingBindingsCopy macros copyOrigin holes outside source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ holes outside names fresh source copied finalNames final _ accepted
      simp [copyBindingsWithMacros, operations] at accepted
  | succ fuel ih =>
      intro treeCopy holes outside names fresh source copied finalNames final sourceShape accepted
      cases sourceShape with
      | nil =>
          have tupleEq : ([], names, fresh) = (copied, finalNames, final) := by
            apply Option.some.inj
            simpa [copyBindingsWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst tupleEq).symm
          subst copied
          exact .nil
      | @cons sourceName annotation value tail tailShape =>
          have accepted' : copyBindingsWithMacros macros (fuel + 1) copyOrigin holes outside
              names fresh
              (.list [.list [.atom sourceName, annotation], value] :: tail) =
              some (copied, finalNames, final) := by
            simpa [copyBindingsWithMacros] using accepted
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
              finalNames', binderAccepted, valueAccepted, tailAccepted, copiedEq,
              finalNamesEq⟩ :=
            MacroTermination.copyBindingsWithMacros_cons_parts macros fuel copyOrigin holes
              outside names finalNames fresh final (.atom sourceName) annotation value tail
              copied accepted'
          have binderShape := binder_success_shapePreserving copyOrigin holes names names'
            fresh next sourceName copiedName binderAccepted
          obtain ⟨generated, copiedNameEq, generatedName, generatedToken,
              namesEq, _finalCounterEq⟩ := binder_success_generated_atom holes names fresh
                sourceName copiedName names' next binderAccepted
          have generatedLookup : lookup sourceName.name names' = some generated := by
            rw [namesEq]
            simp [lookup]
          have valueShape := treeCopy fuel (Nat.le_succ fuel) holes outside next value
            copiedValue afterValue valueAccepted
          have tailShape' := ih
            (by
              intro childFuel childLe holes renames fresh tree copied final accepted
              exact treeCopy childFuel (Nat.le_trans childLe (Nat.le_succ fuel))
                holes renames fresh tree copied final accepted)
            holes outside names' afterValue tail copiedTail finalNames' final tailShape
            (by simpa [copyBindingsWithMacros] using tailAccepted)
          have copiedEq' : copied =
              .list [.list [copiedName, annotation], copiedValue] :: copiedTail := copiedEq
          rw [copiedEq']
          exact .cons ⟨names', generated, fresh + 1, copiedNameEq, binderShape,
            generatedLookup, generatedName, generatedToken⟩ valueShape tailShape'

theorem copyBindingsWithMacros_shapePreserving_of_valueShapes
    (macros : List String) (copyOrigin : Nat) :
    ∀ fuel holes outside names fresh source copied finalNames final,
      BindingRowsWithCopyShapes macros copyOrigin holes source →
      copyBindingsWithMacros macros fuel copyOrigin holes outside names fresh source =
        some (copied, finalNames, final) →
      ShapePreservingBindingsCopy macros copyOrigin holes outside source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes outside names fresh source copied finalNames final _ accepted
      simp [copyBindingsWithMacros, operations] at accepted
  | succ fuel ih =>
      intro holes outside names fresh source copied finalNames final shapes accepted
      cases shapes with
      | nil =>
          have tupleEq : ([], names, fresh) = (copied, finalNames, final) := by
            apply Option.some.inj
            simpa [copyBindingsWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst tupleEq).symm
          subst copied
          exact .nil
      | @cons sourceName annotation value tail valueShape tailShapes =>
          have accepted' : copyBindingsWithMacros macros (fuel + 1) copyOrigin holes
              outside names fresh
              (.list [.list [.atom sourceName, annotation], value] :: tail) =
              some (copied, finalNames, final) := by
            simpa [copyBindingsWithMacros] using accepted
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
              finalNames', binderAccepted, valueAccepted, tailAccepted, copiedEq,
              _finalNamesEq⟩ :=
            MacroTermination.copyBindingsWithMacros_cons_parts macros fuel copyOrigin holes
              outside names finalNames fresh final (.atom sourceName) annotation value tail
              copied accepted'
          have binderShape := binder_success_shapePreserving copyOrigin holes names names'
            fresh next sourceName copiedName binderAccepted
          obtain ⟨generated, copiedNameEq, generatedName, generatedToken,
              namesEq, _finalCounterEq⟩ := binder_success_generated_atom holes names fresh
                sourceName copiedName names' next binderAccepted
          have generatedLookup : lookup sourceName.name names' = some generated := by
            rw [namesEq]
            simp [lookup]
          have valueShape' : ShapePreservingTreeCopy copyOrigin holes outside value copiedValue :=
            valueShape fuel outside next copiedValue afterValue
              (by simpa [copyWithMacros] using valueAccepted)
          have tailShape' := ih holes outside names' afterValue tail copiedTail finalNames'
            final tailShapes tailAccepted
          rw [copiedEq]
          exact .cons ⟨names', generated, fresh + 1, copiedNameEq, binderShape,
            generatedLookup, generatedName, generatedToken⟩ valueShape' tailShape'

private theorem callsFrontier_binding_entry_subbag
    {rules : List (Nat × Tree)} (sourceName generated : Atom)
    (annotation value copiedValue : Tree)
    (noGeneratedCandidates : targetsOfSignature generated.name 1 0 rules = [])
    (valueSubbag : ListSubbag (callsFrontier rules copiedValue)
      (callsFrontier rules value)) :
    ListSubbag
      (callsFrontier rules (.list [.list [Tree.atom generated, annotation], copiedValue]))
      (callsFrontier rules (.list [.list [.atom sourceName, annotation], value])) := by
  have binderSubbag := callsFrontier_parameter_entry_subbag rules sourceName generated
    annotation noGeneratedCandidates
  have sourceRowShape :
      callsFrontier rules (.list [.list [.atom sourceName, annotation], value]) =
        callsFrontier rules (.list [.atom sourceName, annotation]) ++
          callsFrontier rules value := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany]
  have copiedRowShape :
      callsFrontier rules (.list [.list [.atom generated, annotation], copiedValue]) =
        callsFrontier rules (.list [.atom generated, annotation]) ++
          callsFrontier rules copiedValue := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany]
  rw [copiedRowShape, sourceRowShape]
  exact ListSubbag.append binderSubbag valueSubbag

theorem ShapePreservingBindingsCopy.callsFrontierMany_subbag
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {outside : Renames}
    {rules : List (Nat × Tree)} {source copied : List Tree}
    (copies : ShapePreservingBindingsCopy macros copyOrigin holes outside source copied)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) (.list source))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (outsideBinderForm : RenameValuesHaveBinderForm outside) :
    ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) := by
  induction copies with
  | nil => exact .nil []
  | @cons sourceName copiedName annotation value copiedValue sourceTail copiedTail
      binderEvidence valueCopies tailCopies ih =>
      obtain ⟨binderNames, generated, counter, copiedNameEq, _binderShape,
        generatedLookup, generatedName, _generatedToken⟩ :=
        binderEvidence
      have noGeneratedCandidates : targetsOfSignature generated.name 1 0 rules = [] := by
        rw [generatedName]
        change ∀ (counter arity : Nat),
          targetsOfSignature ("#%nlisp" ++ toString counter) arity 0 rules = []
          at generatedNamesAvoid
        exact generatedNamesAvoid counter 1
      have rowNoHoles :
          NoHoleOccurrence (holes.map Prod.fst)
            (.list [.list [.atom sourceName, annotation], value]) := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      have valueNoHoles : NoHoleOccurrence (holes.map Prod.fst) value := by
        intro atom occurs
        exact rowNoHoles atom (.inList (by simp) occurs)
      have copiedValueSubbag :
          ListSubbag (callsFrontier rules copiedValue) (callsFrontier rules value) := by
        obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
          valueCopies.calls_subbag_of_noHoles valueNoHoles
            (by
              intro sourceHead replacement found arity
              exact outsideBinderForm.noMacroCandidates generatedNamesAvoid
                sourceHead replacement found arity)
            (2 * treeNodeCount copiedValue) (callsFrontier rules copiedValue)
            (callsFrontier_spec rules copiedValue)
        have sourceEq := callsFrontier_eq_of_success rules value
          (2 * treeNodeCount copiedValue) sourceTargets sourceAccepted
        rw [← sourceEq] at copiedSubbag
        exact copiedSubbag
      have rowSubbag := callsFrontier_binding_entry_subbag (rules := rules) sourceName generated
        annotation value copiedValue noGeneratedCandidates copiedValueSubbag
      have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list sourceTail) := by
        intro atom occurs
        cases occurs with
        | inList member nested =>
            exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
      have tailSubbag := ih tailNoHoles
      rw [copiedNameEq]
      simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailSubbag

/-! ### Rank-relevant let binding rows -/

/-- Rank-relevant initializer certificates lift through the actual let
    binding copier. Binder freshening removes its synthetic parameter calls,
    while each initializer and the remaining rows stay within their source
    frontier. -/
theorem copyBindingsWithMacros_rankRelevant_subbag (macros : List String)
    (copyOrigin : Nat) (rules : List (Nat × Tree))
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules) :
    ∀ fuel (holes : Holes) (outside names : Renames) (fresh : Nat)
      (source copied : List Tree) (finalNames : Renames) (final : Nat),
      BindingRowsWithRankRelevantCopies macros copyOrigin holes source →
      RenameValuesHaveBinderForm outside →
      RenameValuesHaveBinderForm names →
      NoHoleOccurrence (holes.map Prod.fst) (.list source) →
      copyBindingsWithMacros macros fuel copyOrigin holes outside names fresh source =
        some (copied, finalNames, final) →
      ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) ∧
        copied.length = source.length ∧ BindingRowsShape copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes outside names fresh source copied finalNames final _ _ _ _ accepted
      simp [copyBindingsWithMacros, operations] at accepted
  | succ fuel ih =>
      intro holes outside names fresh source copied finalNames final safe outsideForm
        namesForm noHoles accepted
      cases safe with
      | nil =>
          have tupleEq : ([], names, fresh) = (copied, finalNames, final) := by
            apply Option.some.inj
            simpa [copyBindingsWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst tupleEq).symm
          subst copied
          exact ⟨.nil _, rfl, .nil⟩
      | @cons sourceName annotation value tail valueRank tailSafe =>
          have accepted' : copyBindingsWithMacros macros (fuel + 1) copyOrigin holes
              outside names fresh
              (.list [.list [.atom sourceName, annotation], value] :: tail) =
              some (copied, finalNames, final) := by
            simpa [copyBindingsWithMacros] using accepted
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
              finalNames', binderAccepted, valueAccepted, tailAccepted, copiedEq,
              _finalNamesEq⟩ :=
            MacroTermination.copyBindingsWithMacros_cons_parts macros fuel copyOrigin holes
              outside names finalNames fresh final (.atom sourceName) annotation value tail
              copied accepted'
          obtain ⟨generated, copiedNameEq, _generatedName, _generatedToken,
              namesEq, _finalCounterEq⟩ :=
            binder_success_generated_atom holes names fresh sourceName copiedName names'
              next binderAccepted
          have generatedLookup : lookup sourceName.name names' = some generated := by
            rw [namesEq]
            simp [lookup]
          have localNamesForm := binder_success_preserves_binderForm
            holes names fresh sourceName copiedName names' next namesForm binderAccepted
          have bindingNoHoles :
              NoHoleOccurrence (holes.map Prod.fst)
                (.list [.list [.atom sourceName, annotation], value]) := by
            intro atom occurs
            exact noHoles atom (.inList (by simp) occurs)
          have valueNoHoles : NoHoleOccurrence (holes.map Prod.fst) value := by
            intro atom occurs
            exact bindingNoHoles atom (.inList (by simp) occurs)
          obtain ⟨_atomRoot, valueSubbag⟩ := valueRank generatedAvoid fuel outside next
            copiedValue afterValue outsideForm valueNoHoles
            (by simpa [copyWithMacros] using valueAccepted)
          have noGeneratedCandidates : targetsOfSignature generated.name 1 0 rules = [] := by
            obtain ⟨counter, generatedName, _token⟩ :=
              (binder_success_preserves_binderForm holes names fresh sourceName copiedName
                names' next namesForm binderAccepted) sourceName.name generated generatedLookup
            rw [generatedName]
            change ∀ (counter arity : Nat),
              targetsOfSignature ("#%nlisp" ++ toString counter) arity 0 rules = []
              at generatedAvoid
            exact generatedAvoid counter 1
          have rowSubbag := callsFrontier_binding_entry_subbag (rules := rules)
            sourceName generated annotation value copiedValue noGeneratedCandidates valueSubbag
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
          have ⟨tailSubbag, tailLength, tailShape⟩ := ih holes outside names' afterValue tail copiedTail
            finalNames' final tailSafe outsideForm localNamesForm tailNoHoles tailAccepted
          constructor
          · rw [copiedEq, copiedNameEq]
            simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailSubbag
          · constructor
            · simp [copiedEq, tailLength]
            · rw [copiedEq, copiedNameEq]
              exact .cons generated annotation copiedValue copiedTail tailShape

theorem copyBindingsWithMacros_rankRelevantForRules_subbag
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules) :
    ∀ fuel (holes : Holes) (outside names : Renames) (fresh : Nat)
      (source copied : List Tree) (finalNames : Renames) (final : Nat),
      BindingRowsWithRankRelevantForRules macros copyOrigin holes rules source →
      RenameValuesHaveBinderForm outside →
      RenameValuesHaveBinderForm names →
      NoHoleOccurrence (holes.map Prod.fst) (.list source) →
      copyBindingsWithMacros macros fuel copyOrigin holes outside names fresh source =
        some (copied, finalNames, final) →
      ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) ∧
        copied.length = source.length ∧ BindingRowsShape copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes outside names fresh source copied finalNames final _ _ _ _ accepted
      simp [copyBindingsWithMacros, operations] at accepted
  | succ fuel ih =>
      intro holes outside names fresh source copied finalNames final safe outsideForm
        namesForm noHoles accepted
      cases safe with
      | nil =>
          have tupleEq : ([], names, fresh) = (copied, finalNames, final) := by
            apply Option.some.inj
            simpa [copyBindingsWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst tupleEq).symm
          subst copied
          exact ⟨.nil _, rfl, .nil⟩
      | @cons sourceName annotation value tail valueRank tailSafe =>
          have accepted' : copyBindingsWithMacros macros (fuel + 1) copyOrigin holes
              outside names fresh
              (.list [.list [.atom sourceName, annotation], value] :: tail) =
              some (copied, finalNames, final) := by
            simpa [copyBindingsWithMacros] using accepted
          obtain ⟨copiedName, names', next, copiedValue, afterValue, copiedTail,
              finalNames', binderAccepted, valueAccepted, tailAccepted, copiedEq,
              _finalNamesEq⟩ :=
            MacroTermination.copyBindingsWithMacros_cons_parts macros fuel copyOrigin holes
              outside names finalNames fresh final (.atom sourceName) annotation value tail
              copied accepted'
          obtain ⟨generated, copiedNameEq, _generatedName, _generatedToken,
              namesEq, _finalCounterEq⟩ :=
            binder_success_generated_atom holes names fresh sourceName copiedName names'
              next binderAccepted
          have generatedLookup : lookup sourceName.name names' = some generated := by
            rw [namesEq]
            simp [lookup]
          have localNamesForm := binder_success_preserves_binderForm
            holes names fresh sourceName copiedName names' next namesForm binderAccepted
          have bindingNoHoles :
              NoHoleOccurrence (holes.map Prod.fst)
                (.list [.list [.atom sourceName, annotation], value]) := by
            intro atom occurs
            exact noHoles atom (.inList (by simp) occurs)
          have valueNoHoles : NoHoleOccurrence (holes.map Prod.fst) value := by
            intro atom occurs
            exact bindingNoHoles atom (.inList (by simp) occurs)
          obtain ⟨_atomRoot, valueSubbag⟩ := valueRank generatedAvoid fuel outside next
            copiedValue afterValue outsideForm valueNoHoles
            (by simpa [copyWithMacros] using valueAccepted)
          have noGeneratedCandidates : targetsOfSignature generated.name 1 0 rules = [] := by
            obtain ⟨counter, generatedName, _token⟩ :=
              (binder_success_preserves_binderForm holes names fresh sourceName copiedName
                names' next namesForm binderAccepted) sourceName.name generated generatedLookup
            rw [generatedName]
            change ∀ (counter arity : Nat),
              targetsOfSignature ("#%nlisp" ++ toString counter) arity 0 rules = []
              at generatedAvoid
            exact generatedAvoid counter 1
          have rowSubbag := callsFrontier_binding_entry_subbag (rules := rules)
            sourceName generated annotation value copiedValue noGeneratedCandidates valueSubbag
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
          have ⟨tailSubbag, tailLength, tailShape⟩ := ih holes outside names' afterValue
            tail copiedTail finalNames' final tailSafe outsideForm localNamesForm
            tailNoHoles tailAccepted
          constructor
          · rw [copiedEq, copiedNameEq]
            simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailSubbag
          · constructor
            · simp [copiedEq, tailLength]
            · rw [copiedEq, copiedNameEq]
              exact .cons generated annotation copiedValue copiedTail tailShape

inductive CopyShapesAtAllFuels (macros : List String) (copyOrigin : Nat)
    (holes : Holes) : List Tree → Prop where
  | nil : CopyShapesAtAllFuels macros copyOrigin holes []
  | cons (tree : Tree) (tail : List Tree) :
      CopyShapeAtAllFuels macros copyOrigin holes tree →
      CopyShapesAtAllFuels macros copyOrigin holes tail →
      CopyShapesAtAllFuels macros copyOrigin holes (tree :: tail)

theorem CounterNeutralTrees.toCopyShapesAtAllFuels
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {trees : List Tree} (safe : CounterNeutralTrees macros trees) :
    CopyShapesAtAllFuels macros copyOrigin holes trees := by
  refine CounterNeutralTrees.rec
    (motive_1 := fun _ _ => True)
    (motive_2 := fun source _ =>
      CopyShapesAtAllFuels macros copyOrigin holes source)
    ?_ ?_ ?_ ?_ safe
  · intro atom
    trivial
  · intro items headSafe children _childrenIH
    trivial
  · exact CopyShapesAtAllFuels.nil
  · intro head headSafe tail tailSafe _headIH tailIH
    refine CopyShapesAtAllFuels.cons head tail ?_ tailIH
    intro fuel renames fresh copied final accepted
    exact (copyWithMacros_counterNeutralTree_copies_any_fuel macros head headSafe
      fuel copyOrigin fresh holes renames copied final accepted).toShapePreserving

inductive CounterNeutralDefaultCases (macros : List String) : List Tree → Prop where
  | nil : CounterNeutralDefaultCases macros []
  | cons (body : Tree) (bodySafe : CounterNeutralTree macros body)
      (tail : List Tree) (tailSafe : CounterNeutralDefaultCases macros tail) :
      CounterNeutralDefaultCases macros (.list [.list [], body] :: tail)

inductive DefaultRowsWithCopyShapes (macros : List String) (copyOrigin : Nat)
    (holes : Holes) : List Tree → Prop where
  | nil : DefaultRowsWithCopyShapes macros copyOrigin holes []
  | cons (body : Tree) (tail : List Tree) :
      CopyShapeAtAllFuels macros copyOrigin holes body →
      DefaultRowsWithCopyShapes macros copyOrigin holes tail →
      DefaultRowsWithCopyShapes macros copyOrigin holes (.list [.list [], body] :: tail)

theorem CounterNeutralDefaultCases.toDefaultRowsWithCopyShapes
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {source : List Tree}
    (safe : CounterNeutralDefaultCases macros source) :
    DefaultRowsWithCopyShapes macros copyOrigin holes source := by
  induction safe with
  | nil => exact .nil
  | @cons body bodySafe tail tailSafe tailShapes =>
      refine DefaultRowsWithCopyShapes.cons body tail ?_ tailShapes
      intro fuel renames fresh copied final accepted
      exact (copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
        fuel copyOrigin fresh holes renames copied final accepted).toShapePreserving

theorem copyCasesWithMacros_default_shapePreserving
    (macros : List String) (fuel origin : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source copied : List Tree) (final : Nat)
    (safe : DefaultRowsWithCopyShapes macros origin holes source)
    (accepted : copyCasesWithMacros macros fuel origin holes renames fresh source =
      some (copied, final)) :
    ShapePreservingTreesCopy origin holes renames source copied := by
  induction fuel generalizing holes renames fresh source copied final with
  | zero => simp [copyCasesWithMacros, operations] at accepted
  | succ fuel ih =>
      cases safe with
      | nil =>
          simp [copyCasesWithMacros, operations] at accepted
          rcases accepted with ⟨rfl, rfl⟩
          exact .nil
      | @cons body tail bodyShapeAll tailSafe =>
          obtain ⟨copiedBody, afterBody, copiedTail, bodyAccepted, tailAccepted,
              copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_default_parts macros fuel
              origin fresh final holes renames body tail copied accepted
          have bodyShape := bodyShapeAll fuel renames fresh copiedBody afterBody
            (by simpa [copyWithMacros] using bodyAccepted)
          have rowShape : ShapePreservingTreeCopy origin holes renames
              (.list [.list [], body]) (.list [.list [], copiedBody]) := by
            apply ShapePreservingTreeCopy.list
            exact ShapePreservingTreesCopy.cons
              (ShapePreservingTreeCopy.list ShapePreservingTreesCopy.nil)
              (ShapePreservingTreesCopy.cons bodyShape ShapePreservingTreesCopy.nil)
          have tailCopies := ih holes renames afterBody tail copiedTail final tailSafe
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          exact ShapePreservingTreesCopy.cons rowShape tailCopies

theorem copyWithMacros_match_default_cases_shapePreserving
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (matchHead : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree) (copied : Tree)
    (matchForm : matchHead.name = "match")
    (matchNotMacro : macros.contains matchHead.name = false)
    (matchNotHole : (lookup matchHead.name holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels macros origin holes
      (.list scrutineeItems))
    (casesSafe : DefaultRowsWithCopyShapes macros origin holes
      (firstCase :: secondCase :: tail))
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: tail)) =
        some (copied, final)) :
    ShapePreservingTreeCopy origin holes renames
      (.list (.atom matchHead :: .list scrutineeItems :: firstCase :: secondCase :: tail))
      copied := by
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_cases_parts macros fuel origin fresh final holes
      renames matchHead scrutineeItems firstCase secondCase tail copied matchForm
      matchNotMacro matchNotHole accepted
  cases fuel with
  | zero => simp [operations] at scrutineeAccepted
  | succ fuel =>
      have scrutineeCopies := scrutineeShapeAll (fuel + 1) renames fresh
        copiedScrutinee afterScrutinee
        (by simpa [copyWithMacros] using scrutineeAccepted)
      have casesCopies := copyCasesWithMacros_default_shapePreserving macros (fuel + 1) origin
        holes renames afterScrutinee (firstCase :: secondCase :: tail) copiedCases final
        casesSafe (by simpa [copyCasesWithMacros] using casesAccepted)
      rw [outputShape]
      apply ShapePreservingTreeCopy.list
      exact ShapePreservingTreesCopy.cons
        (ShapePreservingTreeCopy.unchangedAtom (source := matchHead))
        (ShapePreservingTreesCopy.cons scrutineeCopies casesCopies)

private theorem copyPatternWithMacros_outputs_atoms (macros : List String) :
    ∀ (fuel : Nat) (holes : Holes) (renames : Renames) (fresh : Nat)
      (source copied : List Tree) (finalNames : Renames) (final : Nat),
      (∀ item, item ∈ source → ∃ atom, item = .atom atom) →
      copyPatternWithMacros macros fuel holes renames fresh source =
        some (copied, finalNames, final) →
      (∀ item, item ∈ copied → ∃ atom, item = .atom atom) ∧
        copied.length = source.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes renames fresh source copied finalNames final _ accepted
      simp [copyPatternWithMacros, operations] at accepted
  | succ fuel ih =>
      intro holes renames fresh source copied finalNames final sourceAtoms accepted
      cases source with
      | nil =>
          have tupleEq : ([], renames, fresh) = (copied, finalNames, final) := by
            apply Option.some.inj
            simpa [copyPatternWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst tupleEq).symm
          subst copied
          refine ⟨?_, rfl⟩
          intro item member
          cases member
      | cons sourceHead sourceTail =>
          obtain ⟨sourceAtom, rfl⟩ := sourceAtoms sourceHead (by simp)
          have accepted' : (operations macros (fuel + 1)).copyPattern holes renames fresh
              (.atom sourceAtom :: sourceTail) = some (copied, finalNames, final) := by
            simpa [copyPatternWithMacros] using accepted
          simp only [operations] at accepted'
          generalize binderResult : binder holes renames fresh (.atom sourceAtom) =
            binderOption at accepted'
          cases binderOption with
          | none => simp [binderResult] at accepted'
          | some result =>
              rcases result with ⟨copiedName, nextNames, next⟩
              generalize tailResult : (operations macros fuel).copyPattern holes nextNames next
                sourceTail = tailOption at accepted'
              cases tailOption with
              | none => simp [binderResult, tailResult] at accepted'
              | some tailResultValue =>
                  rcases tailResultValue with ⟨copiedTail, endNames, endFuel⟩
                  have acceptedShape := accepted'
                  simp [binderResult, tailResult] at acceptedShape
                  have copiedEq : copied = copiedName :: copiedTail := acceptedShape.1.symm
                  have binderAccepted : binder holes renames fresh (.atom sourceAtom) =
                      some (copiedName, nextNames, next) := by
                    simpa [binderResult] using binderResult
                  obtain ⟨generated, copiedNameEq, _originEq⟩ :=
                    binder_atom_origin_preserved holes renames fresh sourceAtom copiedName
                      nextNames next binderAccepted
                  have tailAtoms := ih holes nextNames next sourceTail copiedTail endNames endFuel
                    (by
                      intro item member
                      exact sourceAtoms item (List.mem_cons_of_mem _ member))
                    (by simpa [copyPatternWithMacros] using tailResult)
                  refine ⟨?_, ?_⟩
                  · intro item member
                    rw [copiedEq] at member
                    rcases List.mem_cons.mp member with same | inTail
                    · subst item
                      exact ⟨generated, copiedNameEq⟩
                    · obtain ⟨atom, atomEq⟩ := tailAtoms.1 item inTail
                      exact ⟨atom, atomEq⟩
                  · rw [copiedEq]
                    simp [tailAtoms.2]

/-- A successful pattern copy retains its positional binder correspondence
    even when later copies are not counter-neutral. Each copied binder is
    recorded in the environment returned at that point. -/
inductive ShapePreservingPatternCopies (copyOrigin : Nat) (holes : Holes) :
    List Tree → List Tree → Prop where
  | nil : ShapePreservingPatternCopies copyOrigin holes [] []
  | cons {sourceName : Atom} {copiedName : Tree}
      {sourceTail copiedTail : List Tree} :
      (∃ (binderNames : Renames) (generated : Atom) (counter : Nat),
        copiedName = .atom generated ∧
        ShapePreservingTreeCopy copyOrigin holes binderNames
          (.atom sourceName) copiedName ∧
        lookup sourceName.name binderNames = some generated ∧
        generated.name = "#%nlisp" ++ toString counter ∧
        generated.token = 3 * counter + 2) →
      ShapePreservingPatternCopies copyOrigin holes sourceTail copiedTail →
      ShapePreservingPatternCopies copyOrigin holes
        (.atom sourceName :: sourceTail) (copiedName :: copiedTail)

theorem copyPatternWithMacros_shapePreserving (macros : List String)
    (copyOrigin : Nat) :
    ∀ (fuel : Nat) (holes : Holes) (renames : Renames) (fresh : Nat)
      (source copied : List Tree) (finalNames : Renames) (final : Nat),
      copyPatternWithMacros macros fuel holes renames fresh source =
        some (copied, finalNames, final) →
      ShapePreservingPatternCopies copyOrigin holes source copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes renames fresh source copied finalNames final accepted
      simp [copyPatternWithMacros, operations] at accepted
  | succ fuel ih =>
      intro holes renames fresh source copied finalNames final accepted
      cases source with
      | nil =>
          have tupleEq : ([], renames, fresh) = (copied, finalNames, final) := by
            apply Option.some.inj
            simpa [copyPatternWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst tupleEq).symm
          subst copied
          exact .nil
      | cons sourceName sourceTail =>
          cases sourceName with
          | list items =>
              simp [copyPatternWithMacros, operations, binder] at accepted
          | atom sourceAtom =>
              have accepted' : (operations macros (fuel + 1)).copyPattern
                  holes renames fresh (.atom sourceAtom :: sourceTail) =
                    some (copied, finalNames, final) := by
                simpa [copyPatternWithMacros] using accepted
              simp only [operations] at accepted'
              generalize binderResult : binder holes renames fresh
                (.atom sourceAtom) = binderOption at accepted'
              cases binderOption with
              | none => simp [binderResult] at accepted'
              | some binderValue =>
                  rcases binderValue with ⟨copiedName, middleNames, next⟩
                  generalize tailResult : (operations macros fuel).copyPattern holes
                    middleNames next sourceTail = tailOption at accepted'
                  cases tailOption with
                  | none => simp [binderResult, tailResult] at accepted'
                  | some tailValue =>
                      rcases tailValue with ⟨copiedTail, endNames, endFresh⟩
                      have tupleEq :
                          (copiedName :: copiedTail, endNames, endFresh) =
                            (copied, finalNames, final) := by
                        simpa [binderResult, tailResult] using accepted'
                      have copiedEq : copied = copiedName :: copiedTail :=
                        (congrArg Prod.fst tupleEq).symm
                      have binderAccepted : binder holes renames fresh
                          (.atom sourceAtom) = some (copiedName, middleNames, next) := by
                        simpa [binderResult] using binderResult
                      have binderShape := binder_success_shapePreserving copyOrigin holes
                        renames middleNames fresh next sourceAtom copiedName
                        binderAccepted
                      obtain ⟨generated, generatedCopyEq, generatedName, generatedToken,
                          generatedNamesEq, _generatedFinalEq⟩ :=
                        binder_success_generated_atom holes renames fresh sourceAtom copiedName
                          middleNames next binderAccepted
                      have copiedNameEq : copiedName = .atom generated := generatedCopyEq
                      have namesLookup : lookup sourceAtom.name middleNames =
                          some generated := by
                        rw [generatedNamesEq]
                        simp [lookup]
                      have tailAccepted : copyPatternWithMacros macros fuel holes middleNames
                          next sourceTail = some (copiedTail, endNames, endFresh) := by
                        change (operations macros fuel).copyPattern holes middleNames
                          next sourceTail = some (copiedTail, endNames, endFresh)
                        exact tailResult
                      have tailAtoms := ih holes middleNames next sourceTail copiedTail
                        endNames endFresh tailAccepted
                      rw [copiedEq]
                      exact .cons ⟨middleNames, generated, fresh + 1, copiedNameEq, binderShape,
                        namesLookup, generatedName, generatedToken⟩ tailAtoms

theorem ShapePreservingPatternCopies.output_atoms_and_length
    {copyOrigin : Nat} {holes : Holes} {source copied : List Tree}
    (copies : ShapePreservingPatternCopies copyOrigin holes source copied) :
    (∀ item, item ∈ copied → ∃ atom, item = .atom atom) ∧
      copied.length = source.length := by
  induction copies with
  | nil =>
      constructor
      · intro item member
        cases member
      · rfl
  | @cons sourceName copiedName sourceTail copiedTail binderEvidence tailCopies ih =>
      obtain ⟨_binderNames, generated, _counter, copiedNameEq, _copy, _lookup,
        _generatedName, _generatedToken⟩ := binderEvidence
      constructor
      · intro item member
        rw [List.mem_cons] at member
        rcases member with head | tail
        · subst item
          exact ⟨generated, copiedNameEq⟩
        · obtain ⟨atom, atomEq⟩ := ih.1 item tail
          exact ⟨atom, by simp [atomEq]⟩
      · simp [ih.2]

/-- Lift a per-element copy-shape invariant to the ordinary list copier.
    This isolates the copyMany recursion needed by the general successor-fuel
    proof from the syntax-specific dispatch in `copyWithMacros`. -/
theorem copyManyWithMacros_shapePreserving_of_treeCopy (macros : List String)
    (copyOrigin : Nat) :
    ∀ fuel,
      (∀ copyFuel, copyFuel ≤ fuel →
        ∀ holes renames fresh tree copied final,
        (operations macros copyFuel).copy copyOrigin holes renames fresh tree =
          some (copied, final) →
        ShapePreservingTreeCopy copyOrigin holes renames tree copied) →
      ∀ holes renames fresh trees copied final,
        copyManyWithMacros macros fuel copyOrigin holes renames fresh trees =
          some (copied, final) →
        ShapePreservingTreesCopy copyOrigin holes renames trees copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ holes renames fresh trees copied final accepted
      simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      intro treeCopy holes renames fresh trees copied final accepted
      cases trees with
      | nil =>
          have pairEq : ([], fresh) = (copied, final) := by
            apply Option.some.inj
            simpa [copyManyWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst pairEq).symm
          subst copied
          exact .nil
      | cons head tail =>
          obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted,
            copiedEq⟩ := copyManyWithMacros_cons_parts_succ macros fuel copyOrigin
              holes renames fresh head tail copied final accepted
          have headShape := treeCopy fuel (Nat.le_succ fuel) holes renames fresh head
            copiedHead middle headAccepted
          have tailShape := ih
            (by
              intro childFuel childLe holes renames fresh tree copied final accepted
              exact treeCopy childFuel (Nat.le_trans childLe (Nat.le_succ fuel))
                holes renames fresh tree copied final accepted)
            holes renames middle tail copiedTail final tailAccepted
          rw [copiedEq]
          exact .cons headShape tailShape

/-- A position-wise proof that every argument copier preserves shape lifts
    through the recursive argument-list copier. -/
theorem copyManyWithMacros_shapePreserving_of_copyShapes
    (macros : List String) (copyOrigin : Nat) :
    ∀ fuel holes renames fresh trees copied final,
      CopyShapesAtAllFuels macros copyOrigin holes trees →
      copyManyWithMacros macros fuel copyOrigin holes renames fresh trees =
        some (copied, final) →
      ShapePreservingTreesCopy copyOrigin holes renames trees copied := by
  intro fuel
  induction fuel with
  | zero =>
      intro holes renames fresh trees copied final _ accepted
      simp [copyManyWithMacros, operations] at accepted
  | succ fuel ih =>
      intro holes renames fresh trees copied final shapes accepted
      cases shapes with
      | nil =>
          have pairEq : ([], fresh) = (copied, final) := by
            apply Option.some.inj
            simpa [copyManyWithMacros, operations] using accepted
          have copiedEq : copied = [] := (congrArg Prod.fst pairEq).symm
          subst copied
          exact .nil
      | @cons head tail headShape tailShapes =>
          obtain ⟨copiedHead, copiedTail, middle, headAccepted, tailAccepted,
              copiedEq⟩ := copyManyWithMacros_cons_parts_succ macros fuel copyOrigin
                holes renames fresh head tail copied final accepted
          have copiedHeadShape := headShape fuel renames fresh copiedHead middle
            (by simpa [copyWithMacros] using headAccepted)
          have copiedTailShape := ih holes renames middle tail copiedTail final
            tailShapes tailAccepted
          rw [copiedEq]
          exact .cons copiedHeadShape copiedTailShape

/-- For an ordinary list head, positional shape evidence for the children
    lifts through the copier's list dispatch at every fuel. -/
theorem copyShapeAtAllFuels_of_ordinaryList
    (macros : List String) (copyOrigin : Nat) (holes : Holes) (items : List Tree)
    (headSafe : counterNeutralListHead macros items = true)
    (childrenShape : CopyShapesAtAllFuels macros copyOrigin holes items) :
    CopyShapeAtAllFuels macros copyOrigin holes (.list items) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      have copyAccepted :
          (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
            (.list items) = some (copied, final) := by
        simpa [copyWithMacros] using accepted
      rw [copyNeutralList_uses_copyMany macros fuel copyOrigin holes renames fresh
        items headSafe] at copyAccepted
      cases manyAccepted : (operations macros fuel).copyMany
          copyOrigin holes renames fresh items with
      | none => simp [manyAccepted] at copyAccepted
      | some result =>
          rcases result with ⟨copiedItems, finalFresh⟩
          have outputEq : (.list copiedItems, finalFresh) = (copied, final) := by
            simpa [manyAccepted] using copyAccepted
          have copiedItemsAccepted :
              copyManyWithMacros macros fuel copyOrigin holes renames fresh items =
                some (copiedItems, finalFresh) := by
            change (operations macros fuel).copyMany copyOrigin holes renames fresh items = _
            exact manyAccepted
          have childrenCopied := copyManyWithMacros_shapePreserving_of_copyShapes
            macros copyOrigin fuel holes renames fresh items copiedItems finalFresh
            childrenShape copiedItemsAccepted
          have copiedEq : copied = .list copiedItems := (congrArg Prod.fst outputEq).symm
          subst copied
          exact .list childrenCopied

/-- A macro-call root preserves its syntax whenever each argument's
    successful recursive copy preserves syntax, including nested macro calls. -/
theorem copyWithMacros_root_macro_call_shapePreserving_of_argumentShapes
    (macros : List String) (fuel copyOrigin fresh : Nat) (holes : Holes)
    (renames : Renames) (head : Atom) (arguments : List Tree) (output : Tree) (final : Nat)
    (known : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (argumentsShape : CopyShapesAtAllFuels macros copyOrigin holes arguments)
    (accepted : copyWithMacros macros (fuel + 1) copyOrigin holes renames fresh
      (.list (.atom head :: arguments)) = some (output, final)) :
    ShapePreservingTreeCopy copyOrigin holes renames
      (.list (.atom head :: arguments)) output := by
  cases fuel with
  | zero =>
      simp [copyWithMacros, operations, known, headNotHole] at accepted
  | succ fuel =>
      obtain ⟨copiedArguments, argumentsAccepted, outputEq⟩ :=
        copyWithMacros_root_macro_call_parts macros (fuel + 1) copyOrigin holes renames fresh final
          head arguments output known (by simp [headNotHole]) accepted
      have argumentsCopies := copyManyWithMacros_shapePreserving_of_copyShapes
        macros copyOrigin (fuel + 1) holes renames fresh arguments copiedArguments final
        argumentsShape argumentsAccepted
      have headProvenance : ShapePreservingTreeCopy copyOrigin holes renames (.atom head)
          (.atom {head with origin := some copyOrigin}) :=
        .macroHeadAtom (by simpa using headNotHole)
      rw [outputEq]
      apply ShapePreservingTreeCopy.list
      exact ShapePreservingTreesCopy.cons
        headProvenance argumentsCopies

/-- A literal macro-call list has the same fuel-uniform shape property once
    its recursively copied arguments do. The dedicated macro-head copy case
    accounts for macro dispatch taking precedence over lexical renaming. -/
theorem copyShapeAtAllFuels_of_macroCall
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (head : Atom) (arguments : List Tree)
    (known : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (argumentsShape : CopyShapesAtAllFuels macros copyOrigin holes arguments) :
    CopyShapeAtAllFuels macros copyOrigin holes (.list (.atom head :: arguments)) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations, known, headNotHole] at accepted
  | succ fuel =>
      exact copyWithMacros_root_macro_call_shapePreserving_of_argumentShapes
        macros fuel copyOrigin fresh holes renames head arguments copied final known
        headNotHole argumentsShape (by simpa using accepted)

theorem copyShapeAtAllFuels_of_emptyMatch
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (head : Atom) (scrutinee : Tree)
    (matchForm : head.name = "match")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (scrutineeShape : CopyShapeAtAllFuels macros copyOrigin holes scrutinee) :
    CopyShapeAtAllFuels macros copyOrigin holes (.list [.atom head, scrutinee]) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations, matchForm, notMacro, notHole] at accepted
  | succ fuel =>
      have accepted' :
          (operations macros (fuel + 1)).copy copyOrigin holes renames fresh
            (.list [.atom head, scrutinee]) = some (copied, final) := by
        simpa [copyWithMacros] using accepted
      rw [copyWithMacros_empty_match_uses_copyMany macros fuel copyOrigin holes
        renames fresh head scrutinee matchForm notMacro notHole] at accepted'
      cases listResult : (operations macros fuel).copyMany copyOrigin holes
          renames fresh [.atom head, scrutinee] with
      | none => simp [listResult] at accepted'
      | some result =>
          rcases result with ⟨items, copiedFinal⟩
          have outputEq : (.list items, copiedFinal) = (copied, final) := by
            simpa [listResult] using accepted'
          have itemsAccepted : copyManyWithMacros macros fuel copyOrigin holes
              renames fresh [.atom head, scrutinee] = some (items, copiedFinal) := by
            change (operations macros fuel).copyMany copyOrigin holes renames fresh
              [.atom head, scrutinee] = some (items, copiedFinal)
            exact listResult
          have itemsShape : CopyShapesAtAllFuels macros copyOrigin holes
              [.atom head, scrutinee] := by
            exact .cons (.atom head) [scrutinee]
              (copyShapeAtAllFuels_atom macros copyOrigin holes head)
              (.cons scrutinee [] scrutineeShape .nil)
          have copies := copyManyWithMacros_shapePreserving_of_copyShapes
            macros copyOrigin fuel holes renames fresh [.atom head, scrutinee]
            items copiedFinal itemsShape itemsAccepted
          have copiedEq : copied = .list items := (congrArg Prod.fst outputEq).symm
          subst copied
          exact .list copies

theorem copyShapeAtAllFuels_of_defaultMatchCases
    (macros : List String) (copyOrigin : Nat) (holes : Holes)
    (head : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree)
    (matchForm : head.name = "match")
    (notMacro : macros.contains head.name = false)
    (notHole : (lookup head.name holes).isNone = true)
    (scrutineeShape : CopyShapeAtAllFuels macros copyOrigin holes
      (.list scrutineeItems))
    (casesSafe : CounterNeutralDefaultCases macros (firstCase :: secondCase :: tail)) :
    CopyShapeAtAllFuels macros copyOrigin holes
      (.list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)) := by
  intro fuel renames fresh copied final accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      exact copyWithMacros_match_default_cases_shapePreserving macros fuel copyOrigin
        fresh final holes renames head scrutineeItems firstCase secondCase tail copied
        matchForm notMacro notHole scrutineeShape casesSafe.toDefaultRowsWithCopyShapes
        (by simpa using accepted)

/-- Recursive dispatcher safety for trees built from ordinary recursive-copy
    lists and literal macro calls. This extends counter-neutral syntax to
    nested macro calls while keeping the head and child-copy obligations
    explicit. Dedicated binder and match forms are handled by their own
    syntax-directed certificates. -/
inductive OrdinaryOrMacroCopySafeTree (macros : List String) (holes : Holes) :
    Tree → Prop where
  | atom (value : Atom) : OrdinaryOrMacroCopySafeTree macros holes (.atom value)
  | emptyMatch (head : Atom) (scrutinee : Tree)
      (matchForm : head.name = "match")
      (notMacro : macros.contains head.name = false)
      (notHole : (lookup head.name holes).isNone = true)
      (scrutineeSafe : OrdinaryOrMacroCopySafeTree macros holes scrutinee) :
      OrdinaryOrMacroCopySafeTree macros holes (.list [.atom head, scrutinee])
  | defaultMatchCases (head : Atom) (scrutineeItems : List Tree)
      (firstCase secondCase : Tree) (tail : List Tree)
      (matchForm : head.name = "match")
      (notMacro : macros.contains head.name = false)
      (notHole : (lookup head.name holes).isNone = true)
      (scrutineeSafe : OrdinaryOrMacroCopySafeTree macros holes (.list scrutineeItems))
      (casesSafe : CounterNeutralDefaultCases macros (firstCase :: secondCase :: tail)) :
      OrdinaryOrMacroCopySafeTree macros holes
        (.list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail))
  | defaultMatch (head : Atom) (scrutinee body : Tree)
      (matchForm : head.name = "match")
      (notMacro : macros.contains head.name = false)
      (notHole : (lookup head.name holes).isNone = true)
      (scrutineeSafe : OrdinaryOrMacroCopySafeTree macros holes scrutinee)
      (bodySafe : OrdinaryOrMacroCopySafeTree macros holes body) :
      OrdinaryOrMacroCopySafeTree macros holes
        (.list [.atom head, scrutinee, .list [.list [], body]])
  | zeroParameterLambda (head : Atom) (result body : Tree)
      (lambdaForm : head.name = "lambda")
      (notMacro : macros.contains head.name = false)
      (notHole : (lookup head.name holes).isNone = true)
      (bodySafe : OrdinaryOrMacroCopySafeTree macros holes body) :
      OrdinaryOrMacroCopySafeTree macros holes
        (.list [.atom head, .list [], result, body])
  | emptyLet (head : Atom) (body : Tree)
      (letForm : head.name = "let")
      (notMacro : macros.contains head.name = false)
      (notHole : (lookup head.name holes).isNone = true)
      (bodySafe : OrdinaryOrMacroCopySafeTree macros holes body) :
      OrdinaryOrMacroCopySafeTree macros holes (.list [.atom head, .list [], body])
  | ordinaryList (items : List Tree)
      (headSafe : counterNeutralListHead macros items = true)
      (children : ∀ child, child ∈ items → OrdinaryOrMacroCopySafeTree macros holes child) :
      OrdinaryOrMacroCopySafeTree macros holes (.list items)
  | macroCall (head : Atom) (arguments : List Tree)
      (known : macros.contains head.name = true)
      (headNotHole : lookup head.name holes = none)
      (children : ∀ child, child ∈ arguments → OrdinaryOrMacroCopySafeTree macros holes child) :
      OrdinaryOrMacroCopySafeTree macros holes (.list (.atom head :: arguments))

theorem copyShapesAtAllFuels_of_forall
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    (trees : List Tree)
    (safe : ∀ tree, tree ∈ trees → CopyShapeAtAllFuels macros copyOrigin holes tree) :
    CopyShapesAtAllFuels macros copyOrigin holes trees := by
  induction trees with
  | nil => exact .nil
  | cons head tail ih =>
      exact .cons head tail (safe head (by simp)) (ih (by
        intro tree member
        exact safe tree (List.mem_cons_of_mem head member)))

theorem OrdinaryOrMacroCopySafeTree.toCopyShapesAtAllFuels
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {tree : Tree} (safe : OrdinaryOrMacroCopySafeTree macros holes tree) :
    CopyShapeAtAllFuels macros copyOrigin holes tree := by
  induction safe with
  | atom value => exact copyShapeAtAllFuels_atom macros copyOrigin holes value
  | emptyMatch head scrutinee matchForm notMacro notHole scrutineeSafe scrutineeSafeIH =>
      exact copyShapeAtAllFuels_of_emptyMatch macros copyOrigin holes head scrutinee
        matchForm notMacro notHole scrutineeSafeIH
  | defaultMatchCases head scrutineeItems firstCase secondCase tail matchForm notMacro notHole
      scrutineeSafe casesSafe scrutineeSafeIH =>
      exact copyShapeAtAllFuels_of_defaultMatchCases macros copyOrigin holes head
        scrutineeItems firstCase secondCase tail matchForm notMacro notHole
        scrutineeSafeIH casesSafe
  | defaultMatch head scrutinee body matchForm notMacro notHole scrutineeSafe bodySafe
      scrutineeSafeIH bodySafeIH =>
      exact copyShapeAtAllFuels_of_defaultMatch macros copyOrigin holes head scrutinee body
        matchForm notMacro notHole scrutineeSafeIH bodySafeIH
  | zeroParameterLambda head result body lambdaForm notMacro notHole bodySafe bodySafeIH =>
      exact copyShapeAtAllFuels_of_zeroParameterLambda macros copyOrigin holes head result
        body lambdaForm notMacro notHole bodySafeIH
  | emptyLet head body letForm notMacro notHole bodySafe bodySafeIH =>
      exact copyShapeAtAllFuels_of_emptyLet macros copyOrigin holes head body letForm
        notMacro notHole bodySafeIH
  | ordinaryList items headSafe children childrenIH =>
      exact copyShapeAtAllFuels_of_ordinaryList macros copyOrigin holes items
        headSafe (copyShapesAtAllFuels_of_forall items childrenIH)
  | macroCall head arguments known headNotHole children childrenIH =>
      exact copyShapeAtAllFuels_of_macroCall macros copyOrigin holes head arguments
        known headNotHole (copyShapesAtAllFuels_of_forall arguments childrenIH)

inductive CaseRowsWithRankRelevantForRules (macros : List String) (copyOrigin : Nat)
    (holes : Holes) (rules : List (Nat × Tree)) : List Tree → Prop where
  | nil : CaseRowsWithRankRelevantForRules macros copyOrigin holes rules []
  | default (body : Tree) (tail : List Tree) :
      CopyRankRelevantForRules macros copyOrigin holes rules body →
      CaseRowsWithRankRelevantForRules macros copyOrigin holes rules tail →
      CaseRowsWithRankRelevantForRules macros copyOrigin holes rules
        (.list [.list [], body] :: tail)
  | pattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree) :
      patternNames parameters = some originalNames →
      Lexical.distinctNames originalNames = true →
      CopyRankRelevantForRules macros copyOrigin holes rules body →
      CaseRowsWithRankRelevantForRules macros copyOrigin holes rules tail →
      CaseRowsWithRankRelevantForRules macros copyOrigin holes rules
        (.list [.list (constructor :: parameters), body] :: tail)


mutual
/- Recursive safety for ordinary syntax containing parameterized lambda
   bodies, lets, and case-row bodies. -/
inductive OrdinaryOrLambdaRankSafeTree (rules : List (Nat × Tree)) (holes : Holes) :
    Tree → Prop where
  | positional {tree : Tree} :
      OrdinaryOrMacroCopySafeTree (macroNames rules) holes tree →
      OrdinaryOrLambdaRankSafeTree rules holes tree
  | lambda (head : Atom) (parameters : List Tree) (result body : Tree)
      (originalNames : List String)
      (templateForm : head.name = "lambda")
      (notMacro : (macroNames rules).contains head.name = false)
      (notHole : lookup head.name holes = none)
      (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
      (parameterNamesMatch : parameterNames parameters = some originalNames)
      (parametersDistinct : Lexical.distinctNames originalNames = true)
      (bodySafe : OrdinaryOrLambdaRankSafeTree rules holes body) :
      OrdinaryOrLambdaRankSafeTree rules holes
        (.list [.atom head, .list parameters, result, body])
  | letRoot (head : Atom) (bindings : List Tree) (body : Tree)
      (originalNames : List String)
      (letForm : head.name = "let")
      (notMacro : (macroNames rules).contains head.name = false)
      (notHole : lookup head.name holes = none)
      (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
      (bindingNamesMatch : bindingNames bindings = some originalNames)
      (bindingsDistinct : Lexical.distinctNames originalNames = true)
      (bindingsRank : ∀ copyOrigin, BindingRowsWithRankRelevantForRules
        (macroNames rules) copyOrigin holes rules bindings)
      (bodySafe : OrdinaryOrLambdaRankSafeTree rules holes body) :
      OrdinaryOrLambdaRankSafeTree rules holes
        (.list [.atom head, .list bindings, body])
  | matchRows (head : Atom) (scrutinee firstCase secondCase : Tree) (tail : List Tree)
      (matchForm : head.name = "match")
      (notMacro : (macroNames rules).contains head.name = false)
      (notHole : lookup head.name holes = none)
      (scrutineeSafe : OrdinaryOrLambdaRankSafeTree rules holes scrutinee)
      (casesSafe : OrdinaryOrLambdaRankSafeCaseRows rules holes
        (firstCase :: secondCase :: tail)) :
      OrdinaryOrLambdaRankSafeTree rules holes
        (.list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
  | matchSingleRow (head : Atom) (scrutinee caseRow : Tree)
      (matchForm : head.name = "match")
      (notMacro : (macroNames rules).contains head.name = false)
      (notHole : lookup head.name holes = none)
      (scrutineeSafe : OrdinaryOrLambdaRankSafeTree rules holes scrutinee)
      (caseSafe : OrdinaryOrLambdaRankSafeCaseRows rules holes [caseRow]) :
      OrdinaryOrLambdaRankSafeTree rules holes
        (.list [.atom head, scrutinee, caseRow])
  | macroCall (head : Atom) (arguments : List Tree)
      (knownMacro : (macroNames rules).contains head.name = true)
      (headNotHole : lookup head.name holes = none)
      (children : ∀ argument, argument ∈ arguments →
        OrdinaryOrLambdaRankSafeTree rules holes argument) :
      OrdinaryOrLambdaRankSafeTree rules holes
        (.list (.atom head :: arguments))
  | ordinaryListRank (items : List Tree)
      (headSafe : counterNeutralListHead (macroNames rules) items = true)
      (children : ∀ child, child ∈ items →
        OrdinaryOrLambdaRankSafeTree rules holes child) :
      OrdinaryOrLambdaRankSafeTree rules holes (.list items)
  | fallbackListRank (items : List Tree)
      (usesCopyMany : CopyListUsesCopyMany (macroNames rules) holes items)
      (rootCandidatesSubbag : ∀ copyOrigin, CopyRootCandidatesSubbagForRules
        (macroNames rules) copyOrigin holes rules items)
      (children : ∀ child, child ∈ items →
        OrdinaryOrLambdaRankSafeTree rules holes child) :
      OrdinaryOrLambdaRankSafeTree rules holes (.list items)

inductive OrdinaryOrLambdaRankSafeCaseRows (rules : List (Nat × Tree)) (holes : Holes) :
    List Tree → Prop where
  | nil : OrdinaryOrLambdaRankSafeCaseRows rules holes []
  | default (body : Tree) (tail : List Tree)
      (bodySafe : OrdinaryOrLambdaRankSafeTree rules holes body)
      (tailSafe : OrdinaryOrLambdaRankSafeCaseRows rules holes tail) :
      OrdinaryOrLambdaRankSafeCaseRows rules holes (.list [.list [], body] :: tail)
  | pattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree)
      (namesMatch : patternNames parameters = some originalNames)
      (namesDistinct : Lexical.distinctNames originalNames = true)
      (bodySafe : OrdinaryOrLambdaRankSafeTree rules holes body)
      (tailSafe : OrdinaryOrLambdaRankSafeCaseRows rules holes tail) :
      OrdinaryOrLambdaRankSafeCaseRows rules holes
        (.list [.list (constructor :: parameters), body] :: tail)
end

/-- A successful case scan supplies row syntax and binder parsing; supplying
    rank-safe bodies then upgrades that syntactic evidence to the recursive
    match-row safety family. -/
theorem caseRows_toOrdinaryOrLambdaRankSafeCaseRows
    {rules : List (Nat × Tree)} {holes : Holes} {rows : List Tree}
    (shape : CaseRows rows)
    (bodySafe : ∀ (pattern : List Tree) (body : Tree),
      .list [.list pattern, body] ∈ rows →
        OrdinaryOrLambdaRankSafeTree rules holes body) :
    OrdinaryOrLambdaRankSafeCaseRows rules holes rows := by
  induction shape with
  | nil => exact .nil
  | default body tail tailShape tailIH =>
      exact .default body tail (bodySafe [] body (by simp))
        (tailIH (by
          intro pattern nextBody member
          exact bodySafe pattern nextBody (List.mem_cons_of_mem _ member)))
  | pattern constructor parameters body tail names namesMatch namesDistinct
      tailShape tailIH =>
      exact .pattern constructor parameters body names tail namesMatch namesDistinct
        (bodySafe (constructor :: parameters) body (by simp))
        (tailIH (by
          intro pattern nextBody member
          exact bodySafe pattern nextBody (List.mem_cons_of_mem _ member)))

/-- Decompose a successful one-row `match` copy when the scrutinee is an
    atom. List scrutinees use the existing default-match decomposition. -/
private theorem rootOptionBind_some {α β : Type} {source : Option α}
    {f : α → Option β} {result : β}
    (accepted : source.bind f = some result) :
    ∃ value, source = some value ∧ f value = some result := by
  cases source with
  | none => simp at accepted
  | some value => exact ⟨value, rfl, accepted⟩

theorem copyWithMacros_match_tree_single_row_parts
    (macros : List String) (fuel origin fresh final : Nat) (holes : Holes)
    (renames : Renames) (matchHead : Atom) (scrutinee caseRow copied : Tree)
    (matchForm : matchHead.name = "match")
    (notMacro : macros.contains matchHead.name = false)
    (notHole : (lookup matchHead.name holes).isNone = true)
    (accepted : copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.list [.atom matchHead, scrutinee, caseRow]) = some (copied, final)) :
    ∃ copiedScrutinee afterScrutinee copiedCases,
      (operations macros fuel).copy origin holes renames fresh scrutinee =
        some (copiedScrutinee, afterScrutinee) ∧
      (operations macros fuel).copyCases origin holes renames afterScrutinee [caseRow] =
        some (copiedCases, final) ∧
      copied = .list (.atom matchHead :: copiedScrutinee :: copiedCases) := by
  cases scrutinee with
  | list items =>
      exact MacroTermination.copyWithMacros_match_default_parts macros fuel origin fresh final
        holes renames matchHead items caseRow copied matchForm notMacro notHole accepted
  | atom value =>
      have notMacro' : macros.contains "match" = false := by
        simpa [matchForm] using notMacro
      have notHole' : (lookup "match" holes).isNone = true := by
        simpa [matchForm] using notHole
      have isMatch : named (.atom matchHead) "match" = true := by
        change (matchHead.name == "match") = true
        rw [matchForm]
        decide
      have notLet : named (.atom matchHead) "let" = false := by
        change (matchHead.name == "let") = false
        rw [matchForm]
        decide
      have notLambda : named (.atom matchHead) "lambda" = false := by
        change (matchHead.name == "lambda") = false
        rw [matchForm]
        decide
      have raw : (do
          let (copiedScrutinee, afterScrutinee) ←
            (operations macros fuel).copy origin holes renames fresh (.atom value)
          let (copiedCases, afterCases) ←
            (operations macros fuel).copyCases origin holes renames afterScrutinee [caseRow]
          pure (Tree.list (Tree.atom matchHead :: copiedScrutinee :: copiedCases), afterCases)) =
            some (copied, final) := by
        simpa [copyWithMacros, operations, matchForm, notMacro', notHole', isMatch,
          notLet, notLambda] using accepted
      obtain ⟨scrutineePair, scrutineeAccepted, casesResult⟩ := rootOptionBind_some raw
      rcases scrutineePair with ⟨copiedScrutinee, afterScrutinee⟩
      obtain ⟨casesPair, casesAccepted, outputAccepted⟩ := rootOptionBind_some casesResult
      rcases casesPair with ⟨copiedCases, afterCases⟩
      have outputEq : (Tree.list (Tree.atom matchHead :: copiedScrutinee :: copiedCases),
          afterCases) = (copied, final) := by
        simpa using outputAccepted
      rcases Prod.mk.inj outputEq with ⟨copiedEq, finalEq⟩
      subst finalEq
      exact ⟨copiedScrutinee, afterScrutinee, copiedCases, scrutineeAccepted,
        casesAccepted, copiedEq.symm⟩

/-- Successful copying of a nonempty match row list implies that every row
    has the default or pattern syntax accepted by the case copier. -/
theorem RootExpansionEvidence.match_case_rows_valid_of_copied
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee firstCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none) :
    CaseRows (firstCase :: tail) := by
  have accepted := evidence.copied
  rw [templateShape] at accepted
  cases tail with
  | nil =>
      obtain ⟨_copiedScrutinee, afterScrutinee, copiedCases,
          _scrutineeAccepted, casesAccepted, _shape⟩ :=
        copyWithMacros_match_tree_single_row_parts (macroNames rules) copyFuel
          evidence.origin fresh final evidence.holes [] head scrutinee firstCase output
          matchForm notMacro (by simp [notHole]) accepted
      exact MacroTermination.copyCasesWithMacros_success_caseRows
        (macroNames rules) copyFuel evidence.origin evidence.holes [] afterScrutinee
        [firstCase] copiedCases final (by
          simpa [copyCasesWithMacros] using casesAccepted)
  | cons second rest =>
      obtain ⟨_copiedScrutinee, afterScrutinee, copiedCases,
          _scrutineeAccepted, casesAccepted, _shape⟩ :=
        MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules)
          copyFuel evidence.origin fresh final evidence.holes [] head scrutinee
          firstCase second rest output matchForm notMacro (by simp [notHole]) accepted
      exact MacroTermination.copyCasesWithMacros_success_caseRows
        (macroNames rules) copyFuel evidence.origin evidence.holes [] afterScrutinee
        (firstCase :: second :: rest) copiedCases final (by
          simpa [copyCasesWithMacros] using casesAccepted)

theorem OrdinaryOrLambdaRankSafeTree.caseRowBody
    {rules : List (Nat × Tree)} {holes : Holes} {pattern : List Tree} {body : Tree}
    (safe : OrdinaryOrLambdaRankSafeTree rules holes (.list [.list pattern, body])) :
    OrdinaryOrLambdaRankSafeTree rules holes body := by
  cases safe with
  | positional inner =>
      cases inner with
      | ordinaryList items _ children => exact .positional (children body (by simp))
  | ordinaryListRank items _ children => exact children body (by simp)
  | fallbackListRank items _ _ children => exact children body (by simp)

def MatchDefaultRootCopyFacts.of_ordinaryOrMacroChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, scrutinee, .list [.list [], body]])
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes
      scrutinee)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchDefaultRootCopyFacts evidence := by
  exact ⟨head, scrutinee, body, templateShape, matchForm, notMacro, notHole,
    scrutineeSafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin),
    bodySafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin), parsed⟩

inductive OrdinaryOrMacroBindingRowsSafe (macros : List String) (holes : Holes) :
    List Tree → Prop where
  | nil : OrdinaryOrMacroBindingRowsSafe macros holes []
  | cons (name : Atom) (annotation value : Tree) (tail : List Tree)
      (valueSafe : OrdinaryOrMacroCopySafeTree macros holes value)
      (tailSafe : OrdinaryOrMacroBindingRowsSafe macros holes tail) :
      OrdinaryOrMacroBindingRowsSafe macros holes
        (.list [.list [.atom name, annotation], value] :: tail)

theorem OrdinaryOrMacroBindingRowsSafe.toBindingRowsWithCopyShapes
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {bindings : List Tree} (safe : OrdinaryOrMacroBindingRowsSafe macros holes bindings) :
    BindingRowsWithCopyShapes macros copyOrigin holes bindings := by
  induction safe with
  | nil => exact .nil
  | @cons name annotation value tail valueSafe tailSafe tailIH =>
      exact .cons name annotation value tail valueSafe.toCopyShapesAtAllFuels tailIH

inductive OrdinaryOrMacroDefaultRowsSafe (macros : List String) (holes : Holes) :
    List Tree → Prop where
  | nil : OrdinaryOrMacroDefaultRowsSafe macros holes []
  | cons (body : Tree) (tail : List Tree)
      (bodySafe : OrdinaryOrMacroCopySafeTree macros holes body)
      (tailSafe : OrdinaryOrMacroDefaultRowsSafe macros holes tail) :
      OrdinaryOrMacroDefaultRowsSafe macros holes
        (.list [.list [], body] :: tail)

theorem OrdinaryOrMacroDefaultRowsSafe.toDefaultRowsWithCopyShapes
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {rows : List Tree} (safe : OrdinaryOrMacroDefaultRowsSafe macros holes rows) :
    DefaultRowsWithCopyShapes macros copyOrigin holes rows := by
  induction safe with
  | nil => exact .nil
  | @cons body tail bodySafe tailSafe tailIH =>
      exact .cons body tail bodySafe.toCopyShapesAtAllFuels tailIH

/-- Assemble lambda root facts when the body belongs to the recursive
    ordinary-or-macro grammar. Binder parsing, distinctness, and head
    dispatch conditions remain explicit; the recursive body shape follows
    from the syntax induction above. -/
def LambdaRootCopyFacts.of_ordinaryOrMacroBody
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (originalNames : List String)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LambdaRootCopyFacts evidence := by
  exact ⟨head, parameters, resultExpr, body, originalNames, templateShape,
    lambdaForm, notMacro, notHole, noLambdaCandidates, parameterNamesMatch,
    parametersDistinct, bodySafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin),
    parsed⟩

structure MacroCallRootShapeCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  arguments : List Tree
  templateShape : evidence.template = .list (.atom head :: arguments)
  knownMacro : (macroNames rules).contains head.name = true
  headNotHole : lookup head.name evidence.holes = none
  argumentsShape : CopyShapesAtAllFuels (macroNames rules) evidence.origin
    evidence.holes arguments
  parsed : MacroTermination.parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def MacroCallRootShapeCopyFacts.of_counterNeutralArguments
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (arguments : List Tree)
    (templateShape : evidence.template = .list (.atom head :: arguments))
    (knownMacro : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name evidence.holes = none)
    (argumentsSafe : CounterNeutralTrees (macroNames rules) arguments)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MacroCallRootShapeCopyFacts evidence := by
  exact ⟨head, arguments, templateShape, knownMacro, headNotHole,
    CounterNeutralTrees.toCopyShapesAtAllFuels argumentsSafe, parsed⟩

/-- The macro-root rank block can use arbitrary per-argument copy-shape
    proofs, so nested call expressions are admitted without assuming the
    stronger counter-neutral grammar. -/
theorem CStep.frontier_block_of_macro_root_shape_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MacroCallRootShapeCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_shape_copy_conditions graph
  intro rootInput rootOutput evidenceNonempty context selected beforeRows afterRows splitAndFirst
  let rootFacts := facts evidenceNonempty context selected beforeRows afterRows splitAndFirst
  have selectedCopied := selected.copied
  rw [rootFacts.templateShape] at selectedCopied
  have headNotHole : lookup rootFacts.head.name selected.holes = none := by
    cases lookupResult : lookup rootFacts.head.name selected.holes with
    | none => rfl
    | some replacement =>
        have notNone := rootFacts.headNotHole
        simp [lookupResult] at notNone
  have copiedShape := copyWithMacros_root_macro_call_shapePreserving_of_argumentShapes
    (macroNames rules) target.fuel selected.origin source.fresh selected.holes [] rootFacts.head
    rootFacts.arguments rootOutput target.fresh rootFacts.knownMacro
    headNotHole rootFacts.argumentsShape selectedCopied
  have copiedShape' : ShapePreservingTreeCopy selected.origin selected.holes []
      selected.template rootOutput := by
    rw [rootFacts.templateShape]
    exact copiedShape
  exact ⟨copiedShape', rootFacts.parsed⟩

private theorem callsFrontierMany_atoms_eq_nil (rules : List (Nat × Tree)) :
    ∀ (items : List Tree),
      (∀ item, item ∈ items → ∃ atom, item = .atom atom) →
      callsFrontierMany rules items = [] := by
  intro items
  induction items with
  | nil => simp [callsFrontierMany]
  | cons head tail ih =>
      intro atomItems
      obtain ⟨atom, headEq⟩ := atomItems head (by simp)
      subst head
      have tailEmpty : callsFrontierMany rules tail = [] := by
        apply ih
        intro item member
        exact atomItems item (List.mem_cons_of_mem _ member)
      have headEmpty : callsFrontier rules (.atom atom) = [] := by
        apply callsFrontier_eq_of_success rules (.atom atom) 1 []
        simp [calls, callOperations]
      simp [callsFrontierMany, headEmpty, tailEmpty]

private theorem callsFrontier_pattern_same_arity
    (rules : List (Nat × Tree)) (constructor : Tree)
    (sourceParameters copiedParameters : List Tree)
    (sourceAtoms : ∀ item, item ∈ sourceParameters → ∃ atom, item = .atom atom)
    (copiedAtoms : ∀ item, item ∈ copiedParameters → ∃ atom, item = .atom atom)
    (sameArity : copiedParameters.length = sourceParameters.length) :
    callsFrontier rules (.list (constructor :: copiedParameters)) =
      callsFrontier rules (.list (constructor :: sourceParameters)) := by
  have sourceChildren := callsFrontierMany_atoms_eq_nil rules sourceParameters sourceAtoms
  have copiedChildren := callsFrontierMany_atoms_eq_nil rules copiedParameters copiedAtoms
  cases constructor with
  | atom head =>
      rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
        callsFrontier_list_eq_rootCandidates_append_frontierMany]
      simp [callsRootCandidates, callsFrontierMany, sourceChildren, copiedChildren, sameArity]
  | list items =>
      rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
        callsFrontier_list_eq_rootCandidates_append_frontierMany]
      simp [callsRootCandidates, callsFrontierMany, sourceChildren, copiedChildren]

private theorem callsFrontier_pattern_case_row_subbag
    (rules : List (Nat × Tree)) (constructor : Tree)
    (sourceParameters copiedParameters : List Tree) (body copiedBody : Tree)
    (sourceAtoms : ∀ item, item ∈ sourceParameters → ∃ atom, item = .atom atom)
    (copiedAtoms : ∀ item, item ∈ copiedParameters → ∃ atom, item = .atom atom)
    (sameArity : copiedParameters.length = sourceParameters.length)
    (bodySubbag : ListSubbag (callsFrontier rules copiedBody)
      (callsFrontier rules body)) :
    ListSubbag
      (callsFrontier rules (.list [.list (constructor :: copiedParameters), copiedBody]))
      (callsFrontier rules (.list [.list (constructor :: sourceParameters), body])) := by
  have patternEq := callsFrontier_pattern_same_arity rules constructor
    sourceParameters copiedParameters sourceAtoms copiedAtoms sameArity
  have sourceRow : callsFrontier rules
      (.list [.list (constructor :: sourceParameters), body]) =
      callsFrontier rules (.list (constructor :: sourceParameters)) ++
        callsFrontier rules body := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany]
  have copiedRow : callsFrontier rules
      (.list [.list (constructor :: copiedParameters), copiedBody]) =
      callsFrontier rules (.list (constructor :: copiedParameters)) ++
        callsFrontier rules copiedBody := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, callsFrontierMany]
  rw [copiedRow, sourceRow, patternEq]
  exact ListSubbag.append (ListSubbag.refl _) bodySubbag

inductive CounterNeutralPatternCases (macros : List String) : List Tree → Prop where
  | nil : CounterNeutralPatternCases macros []
  | cons (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree) :
      patternNames parameters = some originalNames →
      Lexical.distinctNames originalNames = true →
      CounterNeutralTree macros body →
      CounterNeutralPatternCases macros tail →
      CounterNeutralPatternCases macros
        (.list [.list (constructor :: parameters), body] :: tail)

private theorem patternNames_sound_atoms (items : List Tree) (names : List String)
    (namesMatch : patternNames items = some names) :
    ∀ item, item ∈ items → ∃ atom, item = .atom atom := by
  induction items generalizing names with
  | nil => intro item member; simp at member
  | cons head tail ih =>
      cases head with
      | atom atom =>
          intro item member
          simp only [List.mem_cons] at member
          rcases member with same | inTail
          · subst item
            exact ⟨atom, rfl⟩
          · have namesParts : ∃ tailNames, patternNames tail = some tailNames ∧
                atom.name :: tailNames = names := by
              simpa [patternNames] using namesMatch
            obtain ⟨tailNames, tailNamesMatch, namesEq⟩ := namesParts
            subst names
            exact ih tailNames tailNamesMatch item inTail
      | list nested =>
          simp [patternNames] at namesMatch

theorem copyCasesWithMacros_pattern_frontier_subbag
    (macros : List String) (rules : List (Nat × Tree))
    (copyOrigin : Nat) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source copied : List Tree) (final : Nat)
    (safe : CounterNeutralPatternCases macros source)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) (.list source))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyCasesWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) ∧
      copied.length = source.length := by
  induction fuel generalizing holes renames fresh source copied final with
  | zero => simp [copyCasesWithMacros, operations] at accepted
  | succ fuel ih =>
      cases safe with
      | nil =>
          simp [copyCasesWithMacros, operations] at accepted
          obtain ⟨copiedEq, _finalEq⟩ := accepted
          subst copied
          exact ⟨.nil [], rfl⟩
      | @cons constructor parameters body originalNames tail namesMatch namesDistinct
          bodySafe tailSafe =>
          obtain ⟨copiedParameters, localNames, afterPattern, copiedBody, afterBody,
              copiedTail, patternAccepted, bodyAccepted, tailAccepted, copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_pattern_parts macros fuel copyOrigin fresh
              final holes renames constructor parameters body tail copied originalNames
              namesMatch namesDistinct accepted
          have patternCopies := copyPatternWithMacros_shapePreserving macros copyOrigin
            fuel holes renames fresh parameters copiedParameters localNames afterPattern
            (by simpa [copyPatternWithMacros] using patternAccepted)
          have patternShape := patternCopies.output_atoms_and_length
          have localNamesBinderForm := copyPatternWithMacros_success_preserves_binderForm
            macros fuel holes renames fresh parameters copiedParameters localNames afterPattern
            renamesBinderForm (by simpa [copyPatternWithMacros] using patternAccepted)
          have bodyCopies := copyWithMacros_counterNeutralTree_copies_any_fuel
            macros body bodySafe fuel copyOrigin afterPattern holes localNames copiedBody afterBody
            (by simpa [copyWithMacros] using bodyAccepted)
          have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
            intro atom occurs
            exact noHoles atom
              (.inList (List.mem_cons_self _ _)
                (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _)) occurs))
          have bodySubbag : ListSubbag (callsFrontier rules copiedBody)
              (callsFrontier rules body) := by
            obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
              bodyCopies.toShapePreserving.calls_subbag_of_noHoles bodyNoHoles
                (by
                  intro sourceHead replacement found arity
                  exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
                    localNamesBinderForm sourceHead replacement found arity)
                (2 * treeNodeCount copiedBody) (callsFrontier rules copiedBody)
                (callsFrontier_spec rules copiedBody)
            have sourceEq := callsFrontier_eq_of_success rules body
              (2 * treeNodeCount copiedBody) sourceTargets sourceAccepted
            rw [← sourceEq] at copiedSubbag
            exact copiedSubbag
          have rowSubbag := callsFrontier_pattern_case_row_subbag rules constructor
            parameters copiedParameters body copiedBody
            (patternNames_sound_atoms parameters originalNames namesMatch)
            patternShape.1 patternShape.2 bodySubbag
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
          have tailSubbag := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles
            renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailSubbag.1
          · simp [tailSubbag.2]

/-- A mixed case table is safe when each row is either a neutral default body
    or a neutral, well-formed binding pattern. -/
inductive CounterNeutralCaseRows (macros : List String) : List Tree → Prop where
  | nil : CounterNeutralCaseRows macros []
  | default (body : Tree) (tail : List Tree) :
      CounterNeutralTree macros body → CounterNeutralCaseRows macros tail →
      CounterNeutralCaseRows macros (.list [.list [], body] :: tail)
  | pattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree) :
      patternNames parameters = some originalNames →
      Lexical.distinctNames originalNames = true →
      CounterNeutralTree macros body → CounterNeutralCaseRows macros tail →
      CounterNeutralCaseRows macros
        (.list [.list (constructor :: parameters), body] :: tail)

/-- A body may use any copier branch as long as each successful recursive copy
    preserves its source positions. This is deliberately independent of the
    counter-neutral restriction, which excludes macro and special-form heads. -/
inductive CaseRowsWithCopyShapes (macros : List String) (copyOrigin : Nat)
    (holes : Holes) : List Tree → Prop where
  | nil : CaseRowsWithCopyShapes macros copyOrigin holes []
  | default (body : Tree) (tail : List Tree) :
      CopyShapeAtAllFuels macros copyOrigin holes body →
      CaseRowsWithCopyShapes macros copyOrigin holes tail →
      CaseRowsWithCopyShapes macros copyOrigin holes
        (.list [.list [], body] :: tail)
  | pattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree) :
      patternNames parameters = some originalNames →
      Lexical.distinctNames originalNames = true →
      CopyShapeAtAllFuels macros copyOrigin holes body →
      CaseRowsWithCopyShapes macros copyOrigin holes tail →
      CaseRowsWithCopyShapes macros copyOrigin holes
        (.list [.list (constructor :: parameters), body] :: tail)

inductive OrdinaryOrMacroCaseRowsSafe (macros : List String) (holes : Holes) :
    List Tree → Prop where
  | nil : OrdinaryOrMacroCaseRowsSafe macros holes []
  | default (body : Tree) (tail : List Tree)
      (bodySafe : OrdinaryOrMacroCopySafeTree macros holes body)
      (tailSafe : OrdinaryOrMacroCaseRowsSafe macros holes tail) :
      OrdinaryOrMacroCaseRowsSafe macros holes (.list [.list [], body] :: tail)
  | pattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree)
      (namesMatch : patternNames parameters = some originalNames)
      (namesDistinct : Lexical.distinctNames originalNames = true)
      (bodySafe : OrdinaryOrMacroCopySafeTree macros holes body)
      (tailSafe : OrdinaryOrMacroCaseRowsSafe macros holes tail) :
      OrdinaryOrMacroCaseRowsSafe macros holes
        (.list [.list (constructor :: parameters), body] :: tail)

theorem OrdinaryOrMacroCaseRowsSafe.toCaseRowsWithCopyShapes
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {rows : List Tree} (safe : OrdinaryOrMacroCaseRowsSafe macros holes rows) :
    CaseRowsWithCopyShapes macros copyOrigin holes rows := by
  induction safe with
  | nil => exact .nil
  | @default body tail bodySafe tailSafe tailIH =>
      exact .default body tail bodySafe.toCopyShapesAtAllFuels tailIH
  | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
      bodySafe tailSafe tailIH =>
      exact .pattern constructor parameters body originalNames tail namesMatch namesDistinct
        bodySafe.toCopyShapesAtAllFuels tailIH

/-- Case rows whose bodies carry only the rank relevant copy facts. This
    permits binder and special form output in bodies while preserving the
    structural pattern information needed by `copyCasesWithMacros`. -/
inductive CaseRowsWithRankRelevantCopies (macros : List String) (copyOrigin : Nat)
    (holes : Holes) : List Tree → Prop where
  | nil : CaseRowsWithRankRelevantCopies macros copyOrigin holes []
  | default (body : Tree) (tail : List Tree) :
      CopyRankRelevantAtAllFuels macros copyOrigin holes body →
      CaseRowsWithRankRelevantCopies macros copyOrigin holes tail →
      CaseRowsWithRankRelevantCopies macros copyOrigin holes
        (.list [.list [], body] :: tail)
  | pattern (constructor : Tree) (parameters : List Tree) (body : Tree)
      (originalNames : List String) (tail : List Tree) :
      patternNames parameters = some originalNames →
      Lexical.distinctNames originalNames = true →
      CopyRankRelevantAtAllFuels macros copyOrigin holes body →
      CaseRowsWithRankRelevantCopies macros copyOrigin holes tail →
      CaseRowsWithRankRelevantCopies macros copyOrigin holes
        (.list [.list (constructor :: parameters), body] :: tail)

theorem CaseRowsWithRankRelevantCopies.toCaseRowsWithRankRelevantForRules
    {macros : List String} {copyOrigin : Nat} {holes : Holes}
    {rules : List (Nat × Tree)} {source : List Tree}
    (safe : CaseRowsWithRankRelevantCopies macros copyOrigin holes source) :
    CaseRowsWithRankRelevantForRules macros copyOrigin holes rules source := by
  induction safe with
  | nil => exact .nil
  | @default body tail bodyRank tailSafe tailIH =>
      exact .default body tail (copyRankRelevantForRules_of_atAllFuels bodyRank) tailIH
  | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
      bodyRank tailSafe tailIH =>
      exact .pattern constructor parameters body originalNames tail namesMatch namesDistinct
        (copyRankRelevantForRules_of_atAllFuels bodyRank) tailIH

theorem CounterNeutralCaseRows.toCaseRowsWithRankRelevantCopies
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {source : List Tree}
    (safe : CounterNeutralCaseRows macros source) :
    CaseRowsWithRankRelevantCopies macros copyOrigin holes source := by
  induction safe with
  | nil => exact .nil
  | @default body tail bodySafe tailSafe tailRows =>
      refine .default body tail ?_ tailRows
      exact copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels macros copyOrigin holes body
        (copyShapeAtAllFuels_of_counterNeutral macros copyOrigin holes body bodySafe)

  | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
      bodySafe tailSafe tailRows =>
      refine .pattern constructor parameters body originalNames tail namesMatch namesDistinct
        ?_ tailRows
      exact copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels macros copyOrigin holes body
        (copyShapeAtAllFuels_of_counterNeutral macros copyOrigin holes body bodySafe)

theorem CounterNeutralCaseRows.toCaseRowsWithCopyShapes
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {source : List Tree}
    (safe : CounterNeutralCaseRows macros source) :
    CaseRowsWithCopyShapes macros copyOrigin holes source := by
  induction safe with
  | nil => exact .nil
  | @default body tail bodySafe tailSafe tailShapes =>
      apply CaseRowsWithCopyShapes.default
      · intro fuel renames fresh copied final accepted
        exact (copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
          fuel copyOrigin fresh holes renames copied final accepted).toShapePreserving
      · exact tailShapes
  | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
      bodySafe tailSafe tailShapes =>
      refine CaseRowsWithCopyShapes.pattern constructor parameters body originalNames tail
        namesMatch namesDistinct ?_ tailShapes
      · intro fuel renames fresh copied final accepted
        exact (copyWithMacros_counterNeutralTree_copies_any_fuel macros body bodySafe
          fuel copyOrigin fresh holes renames copied final accepted).toShapePreserving

/-- Successful copying of a mixed case table preserves row count and can only
    remove static calls from its frontier. Pattern rows additionally require
    fresh binder names not to introduce a new statically callable signature. -/
theorem copyCasesWithMacros_caseRows_frontier_subbag
    (macros : List String) (rules : List (Nat × Tree))
    (copyOrigin : Nat) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source copied : List Tree) (final : Nat)
    (safe : CaseRowsWithCopyShapes macros copyOrigin holes source)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) (.list source))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyCasesWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) ∧
      copied.length = source.length := by
  induction fuel generalizing holes renames fresh source copied final with
  | zero => simp [copyCasesWithMacros, operations] at accepted
  | succ fuel ih =>
      cases safe with
      | nil =>
          simp [copyCasesWithMacros, operations] at accepted
          obtain ⟨copiedEq, _finalEq⟩ := accepted
          subst copied
          exact ⟨.nil [], rfl⟩
      | @default body tail bodyShapeAll tailSafe =>
          obtain ⟨copiedBody, afterBody, copiedTail, bodyAccepted, tailAccepted,
              copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_default_parts macros fuel copyOrigin fresh
              final holes renames body tail copied accepted
          have bodyShape := bodyShapeAll fuel renames fresh copiedBody afterBody
            (by simpa [copyWithMacros] using bodyAccepted)
          have rowShape : ShapePreservingTreeCopy copyOrigin holes renames
              (.list [.list [], body]) (.list [.list [], copiedBody]) := by
            apply ShapePreservingTreeCopy.list
            exact ShapePreservingTreesCopy.cons
              (ShapePreservingTreeCopy.list ShapePreservingTreesCopy.nil)
              (ShapePreservingTreesCopy.cons bodyShape
                ShapePreservingTreesCopy.nil)
          have rowNoHoles : NoHoleOccurrence (holes.map Prod.fst)
              (.list [.list [], body]) := by
            intro atom occurs holeMember
            cases occurs with
            | @inList child items rowMember rowOccurs =>
                rcases List.mem_cons.mp rowMember with emptyPattern | bodyMember
                · subst child
                  cases rowOccurs with
                  | inList emptyMember _ => cases emptyMember
                · have childEq : child = body := by simpa using bodyMember
                  subst child
                  exact noHoles atom
                    (.inList (List.mem_cons_self _ _)
                      (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
                        rowOccurs)) holeMember
          have rowSubbag : ListSubbag (callsFrontier rules (.list [.list [], copiedBody]))
              (callsFrontier rules (.list [.list [], body])) := by
            obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
              rowShape.calls_subbag_of_noHoles rowNoHoles
                (by
                  intro sourceHead replacement found arity
                  exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
                    renamesBinderForm sourceHead replacement found arity)
                (2 * treeNodeCount (.list [.list [], copiedBody]))
                (callsFrontier rules (.list [.list [], copiedBody]))
                (callsFrontier_spec rules (.list [.list [], copiedBody]))
            have sourceEq := callsFrontier_eq_of_success rules (.list [.list [], body])
              (2 * treeNodeCount (.list [.list [], copiedBody])) sourceTargets sourceAccepted
            rw [← sourceEq] at copiedSubbag
            exact copiedSubbag
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested) holeMember
          have tailCopies := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailCopies.1
          · simp [tailCopies.2]
      | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
          bodyShapeAll tailSafe =>
          obtain ⟨copiedParameters, localNames, afterPattern, copiedBody, afterBody,
              copiedTail, patternAccepted, bodyAccepted, tailAccepted, copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_pattern_parts macros fuel copyOrigin fresh
              final holes renames constructor parameters body tail copied originalNames
              namesMatch namesDistinct accepted
          have patternCopies := copyPatternWithMacros_shapePreserving macros copyOrigin
            fuel holes renames fresh parameters copiedParameters localNames afterPattern
            (by simpa [copyPatternWithMacros] using patternAccepted)
          have patternShape := patternCopies.output_atoms_and_length
          have localNamesBinderForm := copyPatternWithMacros_success_preserves_binderForm
            macros fuel holes renames fresh parameters copiedParameters localNames afterPattern
            renamesBinderForm (by simpa [copyPatternWithMacros] using patternAccepted)
          have bodyShape := bodyShapeAll fuel localNames afterPattern copiedBody afterBody
            (by simpa [copyWithMacros] using bodyAccepted)
          have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
            intro atom occurs holeMember
            exact noHoles atom
              (.inList (List.mem_cons_self _ _)
                (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _)) occurs)) holeMember
          have bodySubbag : ListSubbag (callsFrontier rules copiedBody)
              (callsFrontier rules body) := by
            obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
              bodyShape.calls_subbag_of_noHoles bodyNoHoles
                (by
                  intro sourceHead replacement found arity
                  exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
                    localNamesBinderForm sourceHead replacement found arity)
                (2 * treeNodeCount copiedBody) (callsFrontier rules copiedBody)
                (callsFrontier_spec rules copiedBody)
            have sourceEq := callsFrontier_eq_of_success rules body
              (2 * treeNodeCount copiedBody) sourceTargets sourceAccepted
            rw [← sourceEq] at copiedSubbag
            exact copiedSubbag
          have rowSubbag := callsFrontier_pattern_case_row_subbag rules constructor
            parameters copiedParameters body copiedBody
            (patternNames_sound_atoms parameters originalNames namesMatch)
            patternShape.1 patternShape.2 bodySubbag
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom
                  (.inList (List.mem_cons_of_mem _ member) nested) holeMember
          have tailCopies := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailCopies.1
          · simp [tailCopies.2]

/-- The case-table frontier bound needs only rank relevant body facts; the
    pattern copier itself supplies the binder-name exclusion and arity facts. -/
theorem copyCasesWithMacros_rankRelevant_caseRows_frontier_subbag
    (macros : List String) (rules : List (Nat × Tree))
    (copyOrigin : Nat) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source copied : List Tree) (final : Nat)
    (safe : CaseRowsWithRankRelevantCopies macros copyOrigin holes source)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) (.list source))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyCasesWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) ∧
      copied.length = source.length := by
  induction fuel generalizing holes renames fresh source copied final with
  | zero => simp [copyCasesWithMacros, operations] at accepted
  | succ fuel ih =>
      cases safe with
      | nil =>
          simp [copyCasesWithMacros, operations] at accepted
          obtain ⟨copiedEq, _finalEq⟩ := accepted
          subst copied
          exact ⟨.nil [], rfl⟩
      | @default body tail bodyRank tailSafe =>
          obtain ⟨copiedBody, afterBody, copiedTail, bodyAccepted, tailAccepted,
              copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_default_parts macros fuel copyOrigin fresh
              final holes renames body tail copied accepted
          have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
            intro atom occurs holeMember
            exact noHoles atom
              (.inList (List.mem_cons_self _ _)
                (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _)) occurs))
              holeMember
          have bodyFacts := bodyRank (rules := rules) generatedNamesAvoid fuel renames fresh
            copiedBody afterBody renamesBinderForm bodyNoHoles
            (by simpa [copyWithMacros] using bodyAccepted)
          have emptyPatternFrontier : callsFrontier rules (.list []) = [] := by
            apply callsFrontier_eq_of_success rules (.list []) 2 []
            simp [calls, callOperations]
          have rowSubbag : ListSubbag
              (callsFrontier rules (.list [.list [], copiedBody]))
              (callsFrontier rules (.list [.list [], body])) := by
            rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
              callsFrontier_list_eq_rootCandidates_append_frontierMany]
            simpa [callsRootCandidates, callsFrontierMany, emptyPatternFrontier]
              using bodyFacts.2
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
                  holeMember
          have tailFacts := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailFacts.1
          · simp [tailFacts.2]
      | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
          bodyRank tailSafe =>
          obtain ⟨copiedParameters, localNames, afterPattern, copiedBody, afterBody,
              copiedTail, patternAccepted, bodyAccepted, tailAccepted, copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_pattern_parts macros fuel copyOrigin fresh
              final holes renames constructor parameters body tail copied originalNames
              namesMatch namesDistinct accepted
          have patternCopies := copyPatternWithMacros_shapePreserving macros copyOrigin
            fuel holes renames fresh parameters copiedParameters localNames afterPattern
            (by simpa [copyPatternWithMacros] using patternAccepted)
          have patternShape := patternCopies.output_atoms_and_length
          have localNamesBinderForm := copyPatternWithMacros_success_preserves_binderForm
            macros fuel holes renames fresh parameters copiedParameters localNames afterPattern
            renamesBinderForm (by simpa [copyPatternWithMacros] using patternAccepted)
          have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
            intro atom occurs holeMember
            exact noHoles atom
              (.inList (List.mem_cons_self _ _)
                (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _)) occurs))
              holeMember
          have bodyFacts := bodyRank (rules := rules) generatedNamesAvoid fuel localNames
            afterPattern copiedBody afterBody localNamesBinderForm bodyNoHoles
            (by simpa [copyWithMacros] using bodyAccepted)
          have rowSubbag := callsFrontier_pattern_case_row_subbag rules constructor
            parameters copiedParameters body copiedBody
            (patternNames_sound_atoms parameters originalNames namesMatch)
            patternShape.1 patternShape.2 bodyFacts.2
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom
                  (.inList (List.mem_cons_of_mem _ member) nested) holeMember
          have tailFacts := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailFacts.1
          · simp [tailFacts.2]

theorem copyCasesWithMacros_rankRelevantForRules_caseRows_frontier_subbag
    (macros : List String) (rules : List (Nat × Tree))
    (copyOrigin : Nat) (fuel : Nat) (holes : Holes) (renames : Renames)
    (fresh : Nat) (source copied : List Tree) (final : Nat)
    (safe : CaseRowsWithRankRelevantForRules macros copyOrigin holes rules source)
    (noHoles : NoHoleOccurrence (holes.map Prod.fst) (.list source))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (renamesBinderForm : RenameValuesHaveBinderForm renames)
    (accepted : copyCasesWithMacros macros fuel copyOrigin holes renames fresh source =
      some (copied, final)) :
    ListSubbag (callsFrontierMany rules copied) (callsFrontierMany rules source) ∧
      copied.length = source.length := by
  induction fuel generalizing holes renames fresh source copied final with
  | zero => simp [copyCasesWithMacros, operations] at accepted
  | succ fuel ih =>
      cases safe with
      | nil =>
          simp [copyCasesWithMacros, operations] at accepted
          obtain ⟨copiedEq, _finalEq⟩ := accepted
          subst copied
          exact ⟨.nil [], rfl⟩
      | @default body tail bodyRank tailSafe =>
          obtain ⟨copiedBody, afterBody, copiedTail, bodyAccepted, tailAccepted,
              copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_default_parts macros fuel copyOrigin fresh
              final holes renames body tail copied accepted
          have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
            intro atom occurs holeMember
            exact noHoles atom
              (.inList (List.mem_cons_self _ _)
                (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _)) occurs))
              holeMember
          have bodyFacts := bodyRank generatedNamesAvoid fuel renames fresh
            copiedBody afterBody renamesBinderForm bodyNoHoles
            (by simpa [copyWithMacros] using bodyAccepted)
          have emptyPatternFrontier : callsFrontier rules (.list []) = [] := by
            apply callsFrontier_eq_of_success rules (.list []) 2 []
            simp [calls, callOperations]
          have rowSubbag : ListSubbag
              (callsFrontier rules (.list [.list [], copiedBody]))
              (callsFrontier rules (.list [.list [], body])) := by
            rw [callsFrontier_list_eq_rootCandidates_append_frontierMany,
              callsFrontier_list_eq_rootCandidates_append_frontierMany]
            simpa [callsRootCandidates, callsFrontierMany, emptyPatternFrontier]
              using bodyFacts.2
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested)
                  holeMember
          have tailFacts := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailFacts.1
          · simp [tailFacts.2]
      | @pattern constructor parameters body originalNames tail namesMatch namesDistinct
          bodyRank tailSafe =>
          obtain ⟨copiedParameters, localNames, afterPattern, copiedBody, afterBody,
              copiedTail, patternAccepted, bodyAccepted, tailAccepted, copiedCasesEq⟩ :=
            MacroTermination.copyCasesWithMacros_pattern_parts macros fuel copyOrigin fresh
              final holes renames constructor parameters body tail copied originalNames
              namesMatch namesDistinct accepted
          have patternCopies := copyPatternWithMacros_shapePreserving macros copyOrigin
            fuel holes renames fresh parameters copiedParameters localNames afterPattern
            (by simpa [copyPatternWithMacros] using patternAccepted)
          have patternShape := patternCopies.output_atoms_and_length
          have localNamesBinderForm := copyPatternWithMacros_success_preserves_binderForm
            macros fuel holes renames fresh parameters copiedParameters localNames afterPattern
            renamesBinderForm (by simpa [copyPatternWithMacros] using patternAccepted)
          have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
            intro atom occurs holeMember
            exact noHoles atom
              (.inList (List.mem_cons_self _ _)
                (.inList (List.mem_cons_of_mem _ (List.mem_cons_self _ _)) occurs))
              holeMember
          have bodyFacts := bodyRank generatedNamesAvoid fuel localNames
            afterPattern copiedBody afterBody localNamesBinderForm bodyNoHoles
            (by simpa [copyWithMacros] using bodyAccepted)
          have rowSubbag := callsFrontier_pattern_case_row_subbag rules constructor
            parameters copiedParameters body copiedBody
            (patternNames_sound_atoms parameters originalNames namesMatch)
            patternShape.1 patternShape.2 bodyFacts.2
          have tailNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list tail) := by
            intro atom occurs holeMember
            cases occurs with
            | inList member nested =>
                exact noHoles atom
                  (.inList (List.mem_cons_of_mem _ member) nested) holeMember
          have tailFacts := ih holes renames afterBody tail copiedTail final tailSafe
            tailNoHoles renamesBinderForm
            (by simpa [copyCasesWithMacros] using tailAccepted)
          rw [copiedCasesEq]
          refine ⟨?_, ?_⟩
          · simpa [callsFrontierMany] using ListSubbag.append rowSubbag tailFacts.1
          · simp [tailFacts.2]

theorem RootExpansionEvidence.match_case_rows_output_frontier_subbag_at_split
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (scrutinee : Tree) (firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes scrutinee)
    (casesSafe : CaseRowsWithCopyShapes (macroNames rules) evidence.origin
      evidence.holes (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed
      atom occurs holeMember
  have scrutineeNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) scrutinee := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  have casesNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      (.list (firstCase :: secondCase :: tail)) := by
    intro atom occurs holeMember
    cases occurs with
    | inList member nested =>
        exact noTemplateHoles atom (by
          rw [templateShape]
          exact .inList
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) nested) holeMember
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) copyFuel
      evidence.origin fresh final evidence.holes [] head scrutinee firstCase secondCase tail
      rootOutput matchForm notMacro notHole (by simpa [templateShape] using evidence.copied)
  have scrutineeCopies := scrutineeShapeAll copyFuel [] fresh copiedScrutinee afterScrutinee
    (by simpa [copyWithMacros] using scrutineeAccepted)
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  obtain ⟨casesSubbag, casesLength⟩ :=
    copyCasesWithMacros_caseRows_frontier_subbag (macroNames rules) rules evidence.origin
      copyFuel evidence.holes [] afterScrutinee (firstCase :: secondCase :: tail)
      copiedCases final casesSafe
      casesNoHoles generatedNamesAvoid emptyBinderForm
      (by simpa [copyCasesWithMacros] using casesAccepted)
  have scrutineeSubbag : ListSubbag (callsFrontier rules copiedScrutinee)
      (callsFrontier rules scrutinee) := by
    obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
      scrutineeCopies.calls_subbag_of_noHoles scrutineeNoHoles
        (by
          intro sourceHead replacement found arity
          exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
            emptyBinderForm sourceHead replacement found arity)
        (2 * treeNodeCount copiedScrutinee) (callsFrontier rules copiedScrutinee)
        (callsFrontier_spec rules copiedScrutinee)
    have sourceEq := callsFrontier_eq_of_success rules scrutinee
      (2 * treeNodeCount copiedScrutinee) sourceTargets sourceAccepted
    rw [← sourceEq] at copiedSubbag
    exact copiedSubbag
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  have rootCandidatesEq :
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) =
        callsRootCandidates rules [] (.atom head :: scrutinee :: firstCase :: secondCase :: tail) := by
    simp [callsRootCandidates, casesLength]
  have sourceFrontier : callsFrontier rules evidence.template =
      callsRootCandidates rules [] (.atom head :: scrutinee :: firstCase :: secondCase :: tail) ++
        callsFrontier rules scrutinee ++
          callsFrontierMany rules (firstCase :: secondCase :: tail) := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputFrontier : callsFrontier rules rootOutput =
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) ++
        callsFrontier rules copiedScrutinee ++ callsFrontierMany rules copiedCases := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier, rootCandidatesEq]
    simpa [List.append_assoc] using ListSubbag.append
      (ListSubbag.refl (callsRootCandidates rules []
        (.atom head :: scrutinee :: firstCase :: secondCase :: tail)))
      (ListSubbag.append scrutineeSubbag casesSubbag)
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  have outputWithLiteralSuffix : ListSubbag (callsFrontier rules rootOutput)
      (dependencies ++ rootLiteralAtomTargets rules (evidence.holes.map Prod.fst)
        evidence.template) := ListSubbag.append_suffix outputSubbagTemplate
  rw [childrenEq]
  exact outputWithLiteralSuffix

theorem RootExpansionEvidence.match_case_rows_output_frontier_subbag_at_split_rankRelevant
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (scrutinee : Tree) (firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeRank : CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
      evidence.holes scrutinee)
    (casesSafe : CaseRowsWithRankRelevantCopies (macroNames rules) evidence.origin
      evidence.holes (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed
      atom occurs holeMember
  have scrutineeNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) scrutinee := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  have casesNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      (.list (firstCase :: secondCase :: tail)) := by
    intro atom occurs holeMember
    cases occurs with
    | inList member nested =>
        exact noTemplateHoles atom (by
          rw [templateShape]
          exact .inList
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) nested) holeMember
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) copyFuel
      evidence.origin fresh final evidence.holes [] head scrutinee firstCase secondCase tail
      rootOutput matchForm notMacro notHole (by simpa [templateShape] using evidence.copied)
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  have scrutineeFacts := scrutineeRank generatedNamesAvoid copyFuel [] fresh
    copiedScrutinee afterScrutinee emptyBinderForm scrutineeNoHoles
    (by simpa [copyWithMacros] using scrutineeAccepted)
  obtain ⟨casesSubbag, casesLength⟩ :=
    copyCasesWithMacros_rankRelevant_caseRows_frontier_subbag
      (macroNames rules) rules evidence.origin copyFuel evidence.holes [] afterScrutinee
      (firstCase :: secondCase :: tail) copiedCases final casesSafe casesNoHoles
      generatedNamesAvoid emptyBinderForm
      (by simpa [copyCasesWithMacros] using casesAccepted)
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  have rootCandidatesEq :
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) =
        callsRootCandidates rules [] (.atom head :: scrutinee :: firstCase :: secondCase :: tail) := by
    simp [callsRootCandidates, casesLength]
  have sourceFrontier : callsFrontier rules evidence.template =
      callsRootCandidates rules [] (.atom head :: scrutinee :: firstCase :: secondCase :: tail) ++
        callsFrontier rules scrutinee ++
          callsFrontierMany rules (firstCase :: secondCase :: tail) := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputFrontier : callsFrontier rules rootOutput =
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) ++
        callsFrontier rules copiedScrutinee ++ callsFrontierMany rules copiedCases := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier, rootCandidatesEq]
    simpa [List.append_assoc] using ListSubbag.append
      (ListSubbag.refl (callsRootCandidates rules []
        (.atom head :: scrutinee :: firstCase :: secondCase :: tail)))
      (ListSubbag.append scrutineeFacts.2 casesSubbag)
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  have outputWithLiteralSuffix : ListSubbag (callsFrontier rules rootOutput)
      (dependencies ++ rootLiteralAtomTargets rules (evidence.holes.map Prod.fst)
        evidence.template) := ListSubbag.append_suffix outputSubbagTemplate
  rw [childrenEq]
  exact outputWithLiteralSuffix


theorem RootExpansionEvidence.match_case_rows_output_frontier_subbag_at_split_rankRelevantForRules
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (scrutinee : Tree) (firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeRank : CopyRankRelevantForRules (macroNames rules) evidence.origin
      evidence.holes rules scrutinee)
    (casesSafe : CaseRowsWithRankRelevantForRules (macroNames rules) evidence.origin
      evidence.holes rules (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed
      atom occurs holeMember
  have scrutineeNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) scrutinee := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  have casesNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      (.list (firstCase :: secondCase :: tail)) := by
    intro atom occurs holeMember
    cases occurs with
    | inList member nested =>
        exact noTemplateHoles atom (by
          rw [templateShape]
          exact .inList
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) nested) holeMember
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) copyFuel
      evidence.origin fresh final evidence.holes [] head scrutinee firstCase secondCase tail
      rootOutput matchForm notMacro notHole (by simpa [templateShape] using evidence.copied)
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  have scrutineeFacts := scrutineeRank generatedNamesAvoid copyFuel [] fresh
    copiedScrutinee afterScrutinee emptyBinderForm scrutineeNoHoles
    (by simpa [copyWithMacros] using scrutineeAccepted)
  obtain ⟨casesSubbag, casesLength⟩ :=
    copyCasesWithMacros_rankRelevantForRules_caseRows_frontier_subbag
      (macroNames rules) rules evidence.origin copyFuel evidence.holes [] afterScrutinee
      (firstCase :: secondCase :: tail) copiedCases final casesSafe casesNoHoles
      generatedNamesAvoid emptyBinderForm
      (by simpa [copyCasesWithMacros] using casesAccepted)
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  have rootCandidatesEq :
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) =
        callsRootCandidates rules [] (.atom head :: scrutinee :: firstCase :: secondCase :: tail) := by
    simp [callsRootCandidates, casesLength]
  have sourceFrontier : callsFrontier rules evidence.template =
      callsRootCandidates rules [] (.atom head :: scrutinee :: firstCase :: secondCase :: tail) ++
        callsFrontier rules scrutinee ++
          callsFrontierMany rules (firstCase :: secondCase :: tail) := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputFrontier : callsFrontier rules rootOutput =
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) ++
        callsFrontier rules copiedScrutinee ++ callsFrontierMany rules copiedCases := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier, rootCandidatesEq]
    simpa [List.append_assoc] using ListSubbag.append
      (ListSubbag.refl (callsRootCandidates rules []
        (.atom head :: scrutinee :: firstCase :: secondCase :: tail)))
      (ListSubbag.append scrutineeFacts.2 casesSubbag)
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  have outputWithLiteralSuffix : ListSubbag (callsFrontier rules rootOutput)
      (dependencies ++ rootLiteralAtomTargets rules (evidence.holes.map Prod.fst)
        evidence.template) := ListSubbag.append_suffix outputSubbagTemplate
  rw [childrenEq]
  exact outputWithLiteralSuffix

structure MatchDefaultCasesRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutineeItems : List Tree
  firstCase : Tree
  secondCase : Tree
  tail : List Tree
  templateShape : evidence.template =
    .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail)
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes (.list scrutineeItems)
  casesSafe : DefaultRowsWithCopyShapes (macroNames rules) evidence.origin evidence.holes
    (firstCase :: secondCase :: tail)
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def MatchDefaultCasesRootCopyFacts.of_counterNeutralRows
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes (.list scrutineeItems))
    (casesSafe : CounterNeutralDefaultCases (macroNames rules)
      (firstCase :: secondCase :: tail))
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchDefaultCasesRootCopyFacts evidence := by
  exact ⟨head, scrutineeItems, firstCase, secondCase, tail, templateShape,
    matchForm, notMacro, notHole, scrutineeShapeAll,
    casesSafe.toDefaultRowsWithCopyShapes, parsed⟩

def MatchDefaultCasesRootCopyFacts.of_ordinaryOrMacroChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes
      (.list scrutineeItems))
    (casesSafe : OrdinaryOrMacroDefaultRowsSafe (macroNames rules) evidence.holes
      (firstCase :: secondCase :: tail))
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchDefaultCasesRootCopyFacts evidence := by
  exact ⟨head, scrutineeItems, firstCase, secondCase, tail, templateShape,
    matchForm, notMacro, notHole,
    scrutineeSafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin),
    casesSafe.toDefaultRowsWithCopyShapes, parsed⟩

theorem CStep.frontier_block_of_match_default_cases_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchDefaultCasesRootCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_shape_copy_conditions graph
  intro rootInput rootOutput evidenceNonempty context selected beforeRows afterRows splitAndFirst
  let rootFacts := facts evidenceNonempty context selected beforeRows afterRows splitAndFirst
  have selectedCopied := selected.copied
  rw [rootFacts.templateShape] at selectedCopied
  have copiedShape := copyWithMacros_match_default_cases_shapePreserving
    (macroNames rules) target.fuel selected.origin source.fresh target.fresh selected.holes []
    rootFacts.head rootFacts.scrutineeItems rootFacts.firstCase rootFacts.secondCase
    rootFacts.tail rootOutput rootFacts.matchForm rootFacts.notMacro rootFacts.notHole
    rootFacts.scrutineeShapeAll rootFacts.casesSafe selectedCopied
  have copiedShape' : ShapePreservingTreeCopy selected.origin selected.holes []
      selected.template rootOutput := by
    rw [rootFacts.templateShape]
    exact copiedShape
  exact ⟨copiedShape', rootFacts.parsed⟩

theorem CStep.match_default_cases_rank_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchDefaultCasesRootCopyFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := step.frontier_block_of_match_default_cases_root_conditions graph facts
  have ranked := block.toRankFrontierBlock graph.ranksAccepted
  exact ranked.profile_decreases

structure MatchCaseRowsRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutinee : Tree
  firstCase : Tree
  secondCase : Tree
  tail : List Tree
  templateShape : evidence.template =
    .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail)
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes scrutinee
  casesSafe : CaseRowsWithCopyShapes (macroNames rules) evidence.origin evidence.holes
    (firstCase :: secondCase :: tail)
  generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def MatchCaseRowsRootCopyFacts.of_counterNeutralRows
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes scrutinee)
    (casesSafe : CounterNeutralCaseRows (macroNames rules)
      (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchCaseRowsRootCopyFacts evidence := by
  exact ⟨head, scrutinee, firstCase, secondCase, tail, templateShape, matchForm,
    notMacro, notHole, scrutineeShapeAll,
    casesSafe.toCaseRowsWithCopyShapes, generatedNamesAvoid, parsed⟩

/-- Assemble the match-row root certificate from neutral child syntax. This
    derives both recursive shape obligations (scrutinee and case bodies) by
    induction, leaving only the root dispatch, parsed-rule, and generated-name
    premises explicit. -/
def MatchCaseRowsRootCopyFacts.of_counterNeutralChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : CounterNeutralTree (macroNames rules) scrutinee)
    (casesSafe : CounterNeutralCaseRows (macroNames rules)
      (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchCaseRowsRootCopyFacts evidence := by
  refine ⟨head, scrutinee, firstCase, secondCase, tail, templateShape, matchForm,
    notMacro, notHole, ?_, casesSafe.toCaseRowsWithCopyShapes, generatedNamesAvoid,
    parsed⟩
  exact copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
    evidence.holes scrutinee scrutineeSafe

def MatchCaseRowsRootCopyFacts.of_ordinaryOrMacroChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes
      scrutinee)
    (casesSafe : OrdinaryOrMacroCaseRowsSafe (macroNames rules) evidence.holes
      (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchCaseRowsRootCopyFacts evidence := by
  exact ⟨head, scrutinee, firstCase, secondCase, tail, templateShape, matchForm,
    notMacro, notHole, scrutineeSafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin),
    casesSafe.toCaseRowsWithCopyShapes, generatedNamesAvoid, parsed⟩

structure MatchCaseRowsRootRankRelevantFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutinee : Tree
  firstCase : Tree
  secondCase : Tree
  tail : List Tree
  templateShape : evidence.template =
    .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail)
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeRank : CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
    evidence.holes scrutinee
  casesSafe : CaseRowsWithRankRelevantCopies (macroNames rules) evidence.origin
    evidence.holes (firstCase :: secondCase :: tail)
  generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)


def MatchCaseRowsRootRankRelevantFacts.of_counterNeutralChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : CounterNeutralTree (macroNames rules) scrutinee)
    (casesSafe : CounterNeutralCaseRows (macroNames rules)
      (firstCase :: secondCase :: tail))
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchCaseRowsRootRankRelevantFacts evidence := by
  refine ⟨head, scrutinee, firstCase, secondCase, tail, templateShape, matchForm,
    notMacro, notHole, ?_, casesSafe.toCaseRowsWithRankRelevantCopies,
    generatedNamesAvoid, parsed⟩
  exact copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels (macroNames rules)
    evidence.origin evidence.holes scrutinee
    (copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
      evidence.holes scrutinee scrutineeSafe)
/-- The rank-relevant match-row proof also supplies the common atom-root and
    frontier obligations expected by the arbitrary-CStep block interface. -/
theorem MatchCaseRowsRootRankRelevantFacts.toRootCopyReductionFacts
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchCaseRowsRootRankRelevantFacts evidence)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  have selectedCopied := evidence.copied
  rw [facts.templateShape] at selectedCopied
  obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
      _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) copyFuel
      evidence.origin fresh final evidence.holes [] facts.head facts.scrutinee
      facts.firstCase facts.secondCase facts.tail rootOutput facts.matchForm
      facts.notMacro facts.notHole selectedCopied
  constructor
  · intro outputHead outputEq
    have impossible : .list (.atom facts.head :: copiedScrutinee :: copiedCases) =
        Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  · exact evidence.match_case_rows_output_frontier_subbag_at_split_rankRelevant graph
      facts.head facts.scrutinee facts.firstCase facts.secondCase facts.tail
      facts.templateShape facts.matchForm facts.notMacro facts.notHole
      facts.scrutineeRank facts.casesSafe facts.generatedNamesAvoid
      beforeRows afterRows split facts.parsed

/-- Match-row rank facts specialized to the checked rule table. Unlike the
    all-fuels variant above, these facts can be built from the compositional
    `CopyRankRelevantForRules` invariant used by recursive syntax proofs. -/
structure MatchCaseRowsRootRankRelevantForRulesFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutinee : Tree
  firstCase : Tree
  secondCase : Tree
  tail : List Tree
  templateShape : evidence.template =
    .list (.atom head :: scrutinee :: firstCase :: secondCase :: tail)
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeRank : CopyRankRelevantForRules (macroNames rules) evidence.origin
    evidence.holes rules scrutinee
  casesSafe : CaseRowsWithRankRelevantForRules (macroNames rules) evidence.origin
    evidence.holes rules (firstCase :: secondCase :: tail)
  generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def MatchCaseRowsRootRankRelevantFacts.toRankRelevantForRulesFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchCaseRowsRootRankRelevantFacts evidence) :
    MatchCaseRowsRootRankRelevantForRulesFacts evidence :=
  ⟨facts.head, facts.scrutinee, facts.firstCase, facts.secondCase, facts.tail,
    facts.templateShape, facts.matchForm, facts.notMacro, facts.notHole,
    copyRankRelevantForRules_of_atAllFuels facts.scrutineeRank,
    facts.casesSafe.toCaseRowsWithRankRelevantForRules,
    facts.generatedNamesAvoid, facts.parsed⟩

/-- Convert the fixed-table match-row facts into the common root reduction
    obligations used to derive a ranked frontier block. -/
theorem MatchCaseRowsRootRankRelevantForRulesFacts.toRootCopyReductionFacts
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchCaseRowsRootRankRelevantForRulesFacts evidence)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  have selectedCopied := evidence.copied
  rw [facts.templateShape] at selectedCopied
  obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
      _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) copyFuel
      evidence.origin fresh final evidence.holes [] facts.head facts.scrutinee
      facts.firstCase facts.secondCase facts.tail rootOutput facts.matchForm
      facts.notMacro facts.notHole selectedCopied
  constructor
  · intro outputHead outputEq
    have impossible : .list (.atom facts.head :: copiedScrutinee :: copiedCases) =
        Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  · exact evidence.match_case_rows_output_frontier_subbag_at_split_rankRelevantForRules
      graph facts.head facts.scrutinee facts.firstCase facts.secondCase facts.tail
      facts.templateShape facts.matchForm facts.notMacro facts.notHole
      facts.scrutineeRank facts.casesSafe facts.generatedNamesAvoid
      beforeRows afterRows split facts.parsed

/-- Rank relevant scrutinee and case-row facts lift a match-root replacement
    through any runtime context to an arbitrary CStep frontier block. -/
theorem CStep.frontier_block_of_match_case_rows_rankRelevant_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchCaseRowsRootRankRelevantFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have selectedCopied := selected.copied
  rw [selectedFacts.templateShape] at selectedCopied
  obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
      _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) target.fuel
      selected.origin source.fresh target.fresh selected.holes [] selectedFacts.head
      selectedFacts.scrutinee selectedFacts.firstCase selectedFacts.secondCase
      selectedFacts.tail rootOutput selectedFacts.matchForm selectedFacts.notMacro
      selectedFacts.notHole selectedCopied
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    have impossible : .list (.atom selectedFacts.head :: copiedScrutinee :: copiedCases) =
        Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch selectedFacts.parsed atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  obtain ⟨split', firstMatch'⟩ := splitAndFirst
  let facts' := facts evidenceNonempty context selected' beforeRows' afterRows'
    ⟨split', firstMatch'⟩
  exact selected'.match_case_rows_output_frontier_subbag_at_split_rankRelevant graph
    facts'.head facts'.scrutinee facts'.firstCase facts'.secondCase facts'.tail
    facts'.templateShape facts'.matchForm facts'.notMacro facts'.notHole
    facts'.scrutineeRank facts'.casesSafe facts'.generatedNamesAvoid
    beforeRows' afterRows' split' facts'.parsed

theorem CStep.match_case_rows_rankRelevant_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchCaseRowsRootRankRelevantFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := step.frontier_block_of_match_case_rows_rankRelevant_root_conditions
    graph facts
  exact block.toRankFrontierBlock graph.ranksAccepted |>.profile_decreases

/-- A checked program whose selected rules all copy match scrutinees and
    binder-aware case rows with rank relevant recursive certificates cannot
    have an infinite runtime chain. -/
theorem CheckedMacroProgram.no_infinite_chain_of_match_case_rows_rankRelevant
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (facts : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      MatchCaseRowsRootRankRelevantFacts selected) :
    False := by
  exact CStep.no_infinite_chain_of_frontierExpansionBlock
    rules program.graph.edges program.graph.ranks program.graph.ranksAccepted chain steps
    (fun state => callsFrontier rules state.tree)
    (by
      intro source target step
      exact step.frontier_block_of_match_case_rows_rankRelevant_root_conditions
        program.graph (by
          intro rootInput rootOutput evidenceNonempty context selected
            beforeRows afterRows splitAndFirst
          exact facts step selected))

theorem CStep.frontier_block_of_match_case_rows_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchCaseRowsRootCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have selectedCopied := selected.copied
  rw [selectedFacts.templateShape] at selectedCopied
  obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
      _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) target.fuel
      selected.origin source.fresh target.fresh selected.holes [] selectedFacts.head
      selectedFacts.scrutinee selectedFacts.firstCase selectedFacts.secondCase
      selectedFacts.tail rootOutput selectedFacts.matchForm selectedFacts.notMacro
      selectedFacts.notHole selectedCopied
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    have impossible : .list (.atom selectedFacts.head :: copiedScrutinee :: copiedCases) =
        Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch selectedFacts.parsed atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  obtain ⟨split', firstMatch'⟩ := splitAndFirst
  let facts' := facts evidenceNonempty context selected' beforeRows' afterRows'
    ⟨split', firstMatch'⟩
  exact selected'.match_case_rows_output_frontier_subbag_at_split graph facts'.head
    facts'.scrutinee facts'.firstCase facts'.secondCase facts'.tail facts'.templateShape
    facts'.matchForm facts'.notMacro facts'.notHole facts'.scrutineeShapeAll facts'.casesSafe
    facts'.generatedNamesAvoid beforeRows' afterRows' split' facts'.parsed

theorem CStep.match_case_rows_rank_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchCaseRowsRootCopyFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := step.frontier_block_of_match_case_rows_root_conditions graph facts
  have ranked := block.toRankFrontierBlock graph.ranksAccepted
  exact ranked.profile_decreases

/-- A three-element match with exactly one safe case row. Binding rows may
    freshen names, so all generated signatures must remain statically empty. -/
structure MatchSingleCaseRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  scrutinee : Tree
  caseRow : Tree
  templateShape : evidence.template = .list [.atom head, scrutinee, caseRow]
  matchForm : head.name = "match"
  notMacro : (macroNames rules).contains head.name = false
  notHole : (lookup head.name evidence.holes).isNone = true
  scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes scrutinee
  caseSafe : CaseRowsWithCopyShapes (macroNames rules) evidence.origin evidence.holes
    [caseRow]
  generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def MatchSingleCaseRootCopyFacts.of_counterNeutralChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee caseRow : Tree)
    (templateShape : evidence.template = .list [.atom head, scrutinee, caseRow])
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : CounterNeutralTree (macroNames rules) scrutinee)
    (caseSafe : CounterNeutralCaseRows (macroNames rules) [caseRow])
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchSingleCaseRootCopyFacts evidence := by
  exact ⟨head, scrutinee, caseRow, templateShape, matchForm, notMacro, notHole,
    copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
      evidence.holes scrutinee scrutineeSafe,
    caseSafe.toCaseRowsWithCopyShapes, generatedNamesAvoid, parsed⟩

def MatchSingleCaseRootCopyFacts.of_ordinaryOrMacroChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee caseRow : Tree)
    (templateShape : evidence.template = .list [.atom head, scrutinee, caseRow])
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeSafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes
      scrutinee)
    (caseSafe : OrdinaryOrMacroCaseRowsSafe (macroNames rules) evidence.holes [caseRow])
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchSingleCaseRootCopyFacts evidence := by
  exact ⟨head, scrutinee, caseRow, templateShape, matchForm, notMacro, notHole,
    scrutineeSafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin),
    caseSafe.toCaseRowsWithCopyShapes, generatedNamesAvoid, parsed⟩

theorem RootExpansionEvidence.match_single_case_output_frontier_subbag_at_split
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (scrutinee caseRow : Tree)
    (templateShape : evidence.template = .list [.atom head, scrutinee, caseRow])
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : (lookup head.name evidence.holes).isNone = true)
    (scrutineeShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes scrutinee)
    (caseSafe : CaseRowsWithCopyShapes (macroNames rules) evidence.origin evidence.holes
      [caseRow])
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed
      atom occurs holeMember
  have scrutineeNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) scrutinee := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  have caseNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) (.list [caseRow]) := by
    intro atom occurs holeMember
    cases occurs with
    | @inList child items member nested =>
        have rowMember : child = caseRow := by simpa using member
        have templateMember : child ∈ [Tree.atom head, scrutinee, caseRow] := by
          simp [rowMember]
        exact noTemplateHoles atom (by
          rw [templateShape]
          exact .inList templateMember nested) holeMember
  obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
      scrutineeAccepted, casesAccepted, outputShape⟩ :=
    MacroTermination.copyWithMacros_match_tree_default_parts (macroNames rules) copyFuel
      evidence.origin fresh final evidence.holes [] head scrutinee caseRow rootOutput
      matchForm notMacro notHole (by simpa [templateShape] using evidence.copied)
  have scrutineeCopies := scrutineeShapeAll copyFuel [] fresh copiedScrutinee afterScrutinee
    (by simpa [copyWithMacros] using scrutineeAccepted)
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  obtain ⟨casesSubbag, casesLength⟩ :=
    copyCasesWithMacros_caseRows_frontier_subbag (macroNames rules) rules evidence.origin
      copyFuel evidence.holes [] afterScrutinee [caseRow] copiedCases final
      caseSafe
      caseNoHoles generatedNamesAvoid emptyBinderForm
      (by simpa [copyCasesWithMacros] using casesAccepted)
  have scrutineeSubbag : ListSubbag (callsFrontier rules copiedScrutinee)
      (callsFrontier rules scrutinee) := by
    obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
      scrutineeCopies.calls_subbag_of_noHoles scrutineeNoHoles
        (by
          intro sourceHead replacement found arity
          exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
            emptyBinderForm sourceHead replacement found arity)
        (2 * treeNodeCount copiedScrutinee)
        (callsFrontier rules copiedScrutinee) (callsFrontier_spec rules copiedScrutinee)
    have sourceEq := callsFrontier_eq_of_success rules scrutinee
      (2 * treeNodeCount copiedScrutinee) sourceTargets sourceAccepted
    rw [← sourceEq] at copiedSubbag
    exact copiedSubbag
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  have rootCandidatesEq :
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) =
        callsRootCandidates rules [] (.atom head :: scrutinee :: [caseRow]) := by
    simp [callsRootCandidates, casesLength]
  have sourceFrontier : callsFrontier rules evidence.template =
      callsRootCandidates rules [] (.atom head :: scrutinee :: [caseRow]) ++
        callsFrontier rules scrutinee ++ callsFrontierMany rules [caseRow] := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputFrontier : callsFrontier rules rootOutput =
      callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) ++
        callsFrontier rules copiedScrutinee ++ callsFrontierMany rules copiedCases := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsFrontierMany, headFrontier, List.append_assoc]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier, rootCandidatesEq]
    simpa [List.append_assoc] using ListSubbag.append
      (ListSubbag.refl (callsRootCandidates rules []
        (.atom head :: scrutinee :: [caseRow])))
      (ListSubbag.append scrutineeSubbag casesSubbag)
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  rw [childrenEq]
  exact ListSubbag.append_suffix outputSubbagTemplate

theorem CStep.match_single_case_rank_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      MatchSingleCaseRootCopyFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := step.frontier_block_of_liftable_root_conditions graph (by
    intro rootInput rootOutput evidenceNonempty context
    let rootEvidence := Classical.choice evidenceNonempty
    obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
      rootEvidence.first_match_prefix
    let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
      ⟨split, firstMatch⟩
    have selectedCopied := selected.copied
    rw [selectedFacts.templateShape] at selectedCopied
    obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
        _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
      MacroTermination.copyWithMacros_match_tree_default_parts (macroNames rules) target.fuel
        selected.origin source.fresh target.fresh selected.holes [] selectedFacts.head
        selectedFacts.scrutinee selectedFacts.caseRow rootOutput selectedFacts.matchForm
        selectedFacts.notMacro selectedFacts.notHole selectedCopied
    have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
        ∃ templateHead, selected.template = .atom templateHead := by
      intro outputHead outputEq
      have impossible : .list (.atom selectedFacts.head :: copiedScrutinee :: copiedCases) =
          Tree.atom outputHead := outputShape.symm.trans outputEq
      cases impossible
    have liftable : ExpansionContextFrontierLiftable rules graph context :=
      ExpansionContextFrontierLiftable.of_checked_context selected context
        beforeRows afterRows split firstMatch selectedFacts.parsed atomTemplate
    refine ⟨liftable, ?_⟩
    intro selected' beforeRows' afterRows' splitAndFirst
    obtain ⟨split', firstMatch'⟩ := splitAndFirst
    let facts' := facts evidenceNonempty context selected' beforeRows' afterRows'
      ⟨split', firstMatch'⟩
    exact selected'.match_single_case_output_frontier_subbag_at_split graph
      facts'.head facts'.scrutinee facts'.caseRow facts'.templateShape facts'.matchForm
      facts'.notMacro facts'.notHole facts'.scrutineeShapeAll facts'.caseSafe
      facts'.generatedNamesAvoid beforeRows' afterRows' split' facts'.parsed)
  have ranked := block.toRankFrontierBlock graph.ranksAccepted
  exact ranked.profile_decreases

/-- A let-template copy preserves the checked frontier up to calls erased by
    binder freshening. Initializers and the body follow the ordinary recursive
    copier; generated binder names must not introduce new static call rows. -/
theorem RootExpansionEvidence.let_output_frontier_subbag_at_split
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (originalNames : List String)
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsShapeAll : BindingRowsWithCopyShapes (macroNames rules) evidence.origin
      evidence.holes bindings)
    (bodyShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member parsed
      atom occurs holeMember
  have bindingsNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      (.list bindings) := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  have bodyNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) body := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  obtain ⟨copiedBindings, localNames, middle, copiedBody,
      bindingsAccepted, bodyAccepted, outputShape⟩ :=
    copyWithMacros_let_decomposition (macroNames rules) copyFuel evidence.origin
      evidence.holes [] fresh final head bindings body rootOutput originalNames
      letForm notMacro notHole bindingNamesMatch bindingsDistinct
      (by simpa [templateShape] using evidence.copied)
  have bindingCopies := copyBindingsWithMacros_shapePreserving_of_valueShapes
    (macroNames rules) evidence.origin copyFuel evidence.holes [] [] fresh
    bindings copiedBindings localNames middle bindingsShapeAll
    (by simpa [copyBindingsWithMacros] using bindingsAccepted)
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  have bindingsSubbag := bindingCopies.callsFrontierMany_subbag bindingsNoHoles
    generatedNamesAvoid emptyBinderForm
  have localNamesBinderForm := copyBindings_success_preserves_binderForm
    (macroNames rules) copyFuel
    evidence.origin evidence.holes [] [] fresh bindings copiedBindings localNames middle
    emptyBinderForm bindingsAccepted
  have bodyCopies := bodyShapeAll copyFuel localNames middle copiedBody final
    (by simpa [copyWithMacros] using bodyAccepted)
  have bodyCopySubbag : ListSubbag (callsFrontier rules copiedBody)
      (callsFrontier rules body) := by
    obtain ⟨sourceTargets, sourceAccepted, copiedSubbag⟩ :=
      bodyCopies.calls_subbag_of_noHoles bodyNoHoles
        (by
          intro sourceHead replacement found arity
          exact RenameValuesHaveBinderForm.noMacroCandidates generatedNamesAvoid
            localNamesBinderForm sourceHead replacement found arity)
        (2 * treeNodeCount copiedBody) (callsFrontier rules copiedBody)
        (callsFrontier_spec rules copiedBody)
    have sourceEq := callsFrontier_eq_of_success rules body
      (2 * treeNodeCount copiedBody) sourceTargets sourceAccepted
    rw [← sourceEq] at copiedSubbag
    exact copiedSubbag
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  have sourceBindingsFrontier : callsFrontier rules (.list bindings) =
      callsFrontierMany rules bindings := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    have rootEmpty : callsRootCandidates rules [] bindings = [] := by
      cases bindingsShapeAll <;> rfl
    rw [rootEmpty]
    simp
  have copiedBindingsFrontier : callsFrontier rules (.list copiedBindings) =
      callsFrontierMany rules copiedBindings := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    have rootEmpty : callsRootCandidates rules [] copiedBindings = [] := by
      cases bindingCopies <;> rfl
    rw [rootEmpty]
    simp
  have sourceFrontier : callsFrontier rules evidence.template =
      callsFrontierMany rules bindings ++ callsFrontier rules body := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, noLetCandidates, callsFrontierMany, headFrontier,
      sourceBindingsFrontier]
  have outputFrontier : callsFrontier rules rootOutput =
      callsFrontierMany rules copiedBindings ++ callsFrontier rules copiedBody := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, noLetCandidates, callsFrontierMany, headFrontier,
      copiedBindingsFrontier]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier]
    exact ListSubbag.append bindingsSubbag bodyCopySubbag
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  have outputWithLiteralSuffix : ListSubbag (callsFrontier rules rootOutput)
      (dependencies ++ rootLiteralAtomTargets rules (evidence.holes.map Prod.fst)
        evidence.template) := ListSubbag.append_suffix outputSubbagTemplate
  rw [childrenEq]
  exact outputWithLiteralSuffix

/-- Let-root frontier coverage using the weaker rank-relevant invariant for
    each initializer and the body. -/
theorem RootExpansionEvidence.let_output_frontier_subbag_at_split_rankRelevant
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (originalNames : List String)
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsRank : BindingRowsWithRankRelevantCopies (macroNames rules)
      evidence.origin evidence.holes bindings)
    (bodyRank : CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
      evidence.holes body)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
      evidence.rule (evidence.holes.map Prod.fst) evidence.template split parsed
  have noTemplateHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := by
    intro atom occurs holeMember
    exact graph.no_template_hole_occurrence evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template evidence.member
      parsed atom occurs holeMember
  have bindingsNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      (.list bindings) := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  have bodyNoHoles : NoHoleOccurrence (evidence.holes.map Prod.fst) body := by
    intro atom occurs holeMember
    apply noTemplateHoles atom (by
      rw [templateShape]
      exact .inList (by simp) occurs) holeMember
  obtain ⟨copiedBindings, localNames, middle, copiedBody,
      bindingsAccepted, bodyAccepted, outputShape⟩ :=
    copyWithMacros_let_decomposition (macroNames rules) copyFuel evidence.origin
      evidence.holes [] fresh final head bindings body rootOutput originalNames
      letForm notMacro notHole bindingNamesMatch bindingsDistinct
      (by simpa [templateShape] using evidence.copied)
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro key replacement found
    simp [lookup] at found
  obtain ⟨bindingsSubbag, _bindingLength, copiedBindingsShape⟩ :=
    copyBindingsWithMacros_rankRelevant_subbag (macroNames rules) evidence.origin rules
      generatedAvoid copyFuel evidence.holes [] [] fresh bindings copiedBindings
      localNames middle bindingsRank emptyBinderForm emptyBinderForm bindingsNoHoles
      (by simpa [copyBindingsWithMacros] using bindingsAccepted)
  have localNamesBinderForm := copyBindings_success_preserves_binderForm
    (macroNames rules) copyFuel evidence.origin evidence.holes [] [] fresh bindings
    copiedBindings localNames middle emptyBinderForm bindingsAccepted
  obtain ⟨_bodyAtomRoot, bodyCopySubbag⟩ := bodyRank generatedAvoid copyFuel
    localNames middle copiedBody final localNamesBinderForm bodyNoHoles
    (by simpa [copyWithMacros] using bodyAccepted)
  have headFrontier : callsFrontier rules (.atom head) = [] := by
    apply callsFrontier_eq_of_success rules (.atom head) 1 []
    simp [calls, callOperations]
  have sourceBindingsFrontier : callsFrontier rules (.list bindings) =
      callsFrontierMany rules bindings := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    have rootEmpty : callsRootCandidates rules [] bindings = [] := by
      cases bindingsRank <;> rfl
    rw [rootEmpty]
    simp
  have copiedBindingsFrontier : callsFrontier rules (.list copiedBindings) =
      callsFrontierMany rules copiedBindings := by
    rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
    have rootEmpty : callsRootCandidates rules [] copiedBindings = [] := by
      cases copiedBindingsShape <;> rfl
    rw [rootEmpty]
    simp
  have sourceFrontier : callsFrontier rules evidence.template =
      callsFrontierMany rules bindings ++ callsFrontier rules body := by
    rw [templateShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, noLetCandidates, callsFrontierMany, headFrontier,
      sourceBindingsFrontier]
  have outputFrontier : callsFrontier rules rootOutput =
      callsFrontierMany rules copiedBindings ++ callsFrontier rules copiedBody := by
    rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
    simp [callsRootCandidates, noLetCandidates, callsFrontierMany, headFrontier,
      copiedBindingsFrontier]
  have outputSubbagTemplate : ListSubbag (callsFrontier rules rootOutput)
      (callsFrontier rules evidence.template) := by
    rw [outputFrontier, sourceFrontier]
    exact ListSubbag.append bindingsSubbag bodyCopySubbag
  have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
    (evidence.holes.map Prod.fst) evidence.template noTemplateHoles
  have templateAccepted : calls graph.graphFuel rules [] evidence.template =
      some dependencies := by
    calc
      calls graph.graphFuel rules [] evidence.template =
          calls graph.graphFuel rules (evidence.holes.map Prod.fst) evidence.template :=
        templateCallsNoHoles.symm
      _ = some dependencies := dependencyCheck
  have templateFrontierEq := callsFrontier_eq_of_success rules evidence.template
    graph.graphFuel dependencies templateAccepted
  rw [templateFrontierEq] at outputSubbagTemplate
  rw [childrenEq]
  exact ListSubbag.append_suffix outputSubbagTemplate

structure LetRootCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  bindings : List Tree
  body : Tree
  originalNames : List String
  templateShape : evidence.template =
    .list [.atom head, .list bindings, body]
  letForm : head.name = "let"
  notMacro : (macroNames rules).contains head.name = false
  notHole : lookup head.name evidence.holes = none
  noLetCandidates : targetsOfSignature head.name 2 0 rules = []
  bindingNamesMatch : bindingNames bindings = some originalNames
  bindingsDistinct : Lexical.distinctNames originalNames = true
  bindingsShapeAll : BindingRowsWithCopyShapes (macroNames rules) evidence.origin
    evidence.holes bindings
  bodyShapeAll : CopyShapeAtAllFuels (macroNames rules) evidence.origin
    evidence.holes body
  generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def LetRootCopyFacts.of_counterNeutralChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (bindings : List Tree) (body : Tree) (originalNames : List String)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsSafe : CounterNeutralBindings (macroNames rules) bindings)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LetRootCopyFacts evidence := by
  exact ⟨head, bindings, body, originalNames, templateShape, letForm, notMacro,
    notHole, noLetCandidates, bindingNamesMatch, bindingsDistinct,
    bindingsSafe.toBindingRowsWithCopyShapes,
    copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
      evidence.holes body bodySafe,
    generatedNamesAvoid, parsed⟩

def LetRootCopyFacts.of_ordinaryOrMacroChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (bindings : List Tree) (body : Tree) (originalNames : List String)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsSafe : OrdinaryOrMacroBindingRowsSafe (macroNames rules)
      evidence.holes bindings)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LetRootCopyFacts evidence := by
  exact ⟨head, bindings, body, originalNames, templateShape, letForm, notMacro,
    notHole, noLetCandidates, bindingNamesMatch, bindingsDistinct,
    bindingsSafe.toBindingRowsWithCopyShapes,
    bodySafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin),
    generatedNamesAvoid, parsed⟩

structure LetRootRankRelevantFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final) where
  head : Atom
  bindings : List Tree
  body : Tree
  originalNames : List String
  templateShape : evidence.template = .list [.atom head, .list bindings, body]
  letForm : head.name = "let"
  notMacro : (macroNames rules).contains head.name = false
  notHole : lookup head.name evidence.holes = none
  noLetCandidates : targetsOfSignature head.name 2 0 rules = []
  bindingNamesMatch : bindingNames bindings = some originalNames
  bindingsDistinct : Lexical.distinctNames originalNames = true
  bindingsRank : BindingRowsWithRankRelevantCopies (macroNames rules)
    evidence.origin evidence.holes bindings
  bodyRank : CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
    evidence.holes body
  parsed : parameters evidence.rule =
    some (evidence.holes.map Prod.fst, evidence.template)

def LetRootRankRelevantFacts.of_counterNeutralChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (bindings : List Tree) (body : Tree) (originalNames : List String)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsSafe : CounterNeutralBindings (macroNames rules) bindings)
    (bodySafe : CounterNeutralTree (macroNames rules) body)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LetRootRankRelevantFacts evidence := by
  exact ⟨head, bindings, body, originalNames, templateShape, letForm, notMacro,
    notHole, noLetCandidates, bindingNamesMatch, bindingsDistinct,
    bindingsSafe.toBindingRowsWithRankRelevantCopies,
    copyRankRelevantAtAllFuels_of_copyShapeAtAllFuels (macroNames rules)
      evidence.origin evidence.holes body
      (copyShapeAtAllFuels_of_counterNeutral (macroNames rules) evidence.origin
        evidence.holes body bodySafe),
    parsed⟩

/-- Convert the let-specific copy proof to the common root-reduction
    interface consumed by the arbitrary-CStep block theorem. -/
theorem LetRootRankRelevantFacts.toRootCopyReductionFacts
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : LetRootRankRelevantFacts evidence)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  have selectedCopied := evidence.copied
  rw [facts.templateShape] at selectedCopied
  obtain ⟨copiedBindings, _localNames, _middle, copiedBody,
      _bindingsAccepted, _bodyAccepted, outputShape⟩ :=
    copyWithMacros_let_decomposition (macroNames rules) copyFuel evidence.origin
      evidence.holes [] fresh final facts.head facts.bindings facts.body rootOutput
      facts.originalNames facts.letForm facts.notMacro facts.notHole
      facts.bindingNamesMatch facts.bindingsDistinct selectedCopied
  constructor
  · intro outputHead outputEq
    have impossible :
        .list [.atom facts.head, .list copiedBindings, copiedBody] =
          Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  · exact evidence.let_output_frontier_subbag_at_split_rankRelevant graph generatedAvoid
      facts.head facts.bindings facts.body facts.templateShape facts.letForm facts.notMacro
      facts.notHole facts.noLetCandidates facts.originalNames facts.bindingNamesMatch
      facts.bindingsDistinct facts.bindingsRank facts.bodyRank beforeRows afterRows split
      facts.parsed

/-- Compose initializer-row and body certificates into the full, fuel-uniform
    rank-relevant certificate for a let expression. -/
theorem copyWithMacros_let_rankRelevant_of_components
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules) (holes : Holes)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (originalNames : List String)
    (letForm : head.name = "let")
    (notMacro : macros.contains head.name = false)
    (notHole : lookup head.name holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsRank : BindingRowsWithRankRelevantCopies macros copyOrigin holes bindings)
    (bodyRank : CopyRankRelevantAtAllFuels macros copyOrigin holes body) :
    ∀ fuel (renames : Renames) (fresh : Nat) (copied : Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (holes.map Prod.fst) (.list [.atom head, .list bindings, body]) →
      copyWithMacros macros fuel copyOrigin holes renames fresh
        (.list [.atom head, .list bindings, body]) = some (copied, final) →
      (∀ outputHead, copied = .atom outputHead →
        ∃ sourceHead : Atom,
          Tree.list [.atom head, .list bindings, body] = .atom sourceHead) ∧
      ListSubbag (callsFrontier rules copied)
        (callsFrontier rules (.list [.atom head, .list bindings, body])) := by
  intro fuel renames fresh copied final binderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      obtain ⟨copiedBindings, localNames, middle, copiedBody,
          bindingsAccepted, bodyAccepted, outputShape⟩ :=
        copyWithMacros_let_decomposition macros fuel copyOrigin holes renames fresh final
          head bindings body copied originalNames letForm notMacro notHole
          bindingNamesMatch bindingsDistinct accepted
      have bindingsNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list bindings) := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      obtain ⟨bindingsSubbag, _bindingsLength, copiedBindingsShape⟩ :=
        copyBindingsWithMacros_rankRelevant_subbag macros copyOrigin rules generatedAvoid
          fuel holes renames renames fresh bindings copiedBindings localNames middle
          bindingsRank binderForm binderForm bindingsNoHoles
          (by simpa [copyBindingsWithMacros] using bindingsAccepted)
      have localNamesBinderForm := copyBindings_success_preserves_binderForm
        macros fuel copyOrigin holes renames renames fresh bindings copiedBindings
        localNames middle binderForm bindingsAccepted
      obtain ⟨_bodyAtomRoot, bodySubbag⟩ := bodyRank generatedAvoid fuel
        localNames middle copiedBody final localNamesBinderForm bodyNoHoles
        (by simpa [copyWithMacros] using bodyAccepted)
      have headFrontier : callsFrontier rules (.atom head) = [] := by
        apply callsFrontier_eq_of_success rules (.atom head) 1 []
        simp [calls, callOperations]
      have noLetLiteral : targetsOfSignature "let" 2 0 rules = [] := by
        simpa [letForm] using noLetCandidates
      have sourceBindingsFrontier : callsFrontier rules (.list bindings) =
          callsFrontierMany rules bindings := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        have rootEmpty : callsRootCandidates rules [] bindings = [] := by
          cases bindingsRank <;> rfl
        rw [rootEmpty]
        simp
      have copiedBindingsFrontier : callsFrontier rules (.list copiedBindings) =
          callsFrontierMany rules copiedBindings := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        have rootEmpty : callsRootCandidates rules [] copiedBindings = [] := by
          cases copiedBindingsShape <;> rfl
        rw [rootEmpty]
        simp
      have sourceFrontier :
          callsFrontier rules (.list [.atom head, .list bindings, body]) =
            callsFrontierMany rules bindings ++ callsFrontier rules body := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsRootCandidates, noLetLiteral, letForm,
          callsFrontierMany, headFrontier, sourceBindingsFrontier]
      have outputFrontier : callsFrontier rules copied =
          callsFrontierMany rules copiedBindings ++ callsFrontier rules copiedBody := by
        rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsRootCandidates, noLetLiteral, letForm,
          callsFrontierMany, headFrontier, copiedBindingsFrontier]
      constructor
      · intro outputHead outputEq
        have impossible := outputShape.symm.trans outputEq
        cases impossible
      · rw [outputFrontier, sourceFrontier]
        exact ListSubbag.append bindingsSubbag bodySubbag

/-- The let rank proof composes rule-specialized child certificates. This is
    the recursive form needed when a let initializer or body contains a
    parameterized lambda whose dispatch facts refer to this checked rule table. -/
theorem copyWithMacros_let_rankRelevantForRules_of_components
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules) (holes : Holes)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (originalNames : List String)
    (letForm : head.name = "let")
    (notMacro : macros.contains head.name = false)
    (notHole : lookup head.name holes = none)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsRank : BindingRowsWithRankRelevantForRules macros copyOrigin holes rules bindings)
    (bodyRank : CopyRankRelevantForRules macros copyOrigin holes rules body) :
    CopyRankRelevantForRules macros copyOrigin holes rules
      (.list [.atom head, .list bindings, body]) := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      obtain ⟨copiedBindings, localNames, middle, copiedBody,
          bindingsAccepted, bodyAccepted, outputShape⟩ :=
        copyWithMacros_let_decomposition macros fuel copyOrigin holes renames fresh final
          head bindings body copied originalNames letForm notMacro notHole
          bindingNamesMatch bindingsDistinct accepted
      have bindingsNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list bindings) := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      have bodyNoHoles : NoHoleOccurrence (holes.map Prod.fst) body := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      obtain ⟨bindingsSubbag, _bindingsLength, copiedBindingsShape⟩ :=
        copyBindingsWithMacros_rankRelevantForRules_subbag macros copyOrigin rules generatedAvoid
          fuel holes renames renames fresh bindings copiedBindings localNames middle
          bindingsRank binderForm binderForm bindingsNoHoles
          (by simpa [copyBindingsWithMacros] using bindingsAccepted)
      have localNamesBinderForm := copyBindings_success_preserves_binderForm
        macros fuel copyOrigin holes renames renames fresh bindings copiedBindings
        localNames middle binderForm bindingsAccepted
      obtain ⟨_bodyAtomRoot, bodySubbag⟩ := bodyRank generatedAvoid fuel
        localNames middle copiedBody final localNamesBinderForm bodyNoHoles
        (by simpa [copyWithMacros] using bodyAccepted)
      have headFrontier : callsFrontier rules (.atom head) = [] := by
        apply callsFrontier_eq_of_success rules (.atom head) 1 []
        simp [calls, callOperations]
      have noLetLiteral : targetsOfSignature "let" 2 0 rules = [] := by
        simpa [letForm] using noLetCandidates
      have sourceBindingsFrontier : callsFrontier rules (.list bindings) =
          callsFrontierMany rules bindings := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        have rootEmpty : callsRootCandidates rules [] bindings = [] := by
          cases bindingsRank <;> rfl
        rw [rootEmpty]
        simp
      have copiedBindingsFrontier : callsFrontier rules (.list copiedBindings) =
          callsFrontierMany rules copiedBindings := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        have rootEmpty : callsRootCandidates rules [] copiedBindings = [] := by
          cases copiedBindingsShape <;> rfl
        rw [rootEmpty]
        simp
      have sourceFrontier :
          callsFrontier rules (.list [.atom head, .list bindings, body]) =
            callsFrontierMany rules bindings ++ callsFrontier rules body := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsRootCandidates, noLetLiteral, letForm,
          callsFrontierMany, headFrontier, sourceBindingsFrontier]
      have outputFrontier : callsFrontier rules copied =
          callsFrontierMany rules copiedBindings ++ callsFrontier rules copiedBody := by
        rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsRootCandidates, noLetLiteral, letForm,
          callsFrontierMany, headFrontier, copiedBindingsFrontier]
      constructor
      · intro outputHead outputEq
        have impossible := outputShape.symm.trans outputEq
        cases impossible
      · rw [outputFrontier, sourceFrontier]
        exact ListSubbag.append bindingsSubbag bodySubbag

theorem copyWithMacros_match_rankRelevantForRules_of_components
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (holes : Holes)
    (head : Atom) (scrutinee firstCase secondCase : Tree) (tail : List Tree)
    (matchForm : head.name = "match")
    (notMacro : macros.contains head.name = false)
    (notHole : lookup head.name holes = none)
    (scrutineeRank : CopyRankRelevantForRules macros copyOrigin holes rules scrutinee)
    (casesSafe : CaseRowsWithRankRelevantForRules
      macros copyOrigin holes rules (firstCase :: secondCase :: tail)) :
    CopyRankRelevantForRules macros copyOrigin holes rules
      (.list (.atom head :: scrutinee :: firstCase :: secondCase :: tail)) := by
  intro generatedAvoid' fuel renames fresh copied final renamesBinderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
          scrutineeAccepted, casesAccepted, outputShape⟩ :=
        MacroTermination.copyWithMacros_match_tree_cases_parts macros fuel copyOrigin
          fresh final holes renames head scrutinee firstCase secondCase tail copied
          matchForm notMacro (by simpa [notHole]) accepted
      have scrutineeNoHoles : NoHoleOccurrence (holes.map Prod.fst) scrutinee := by
        intro atom occurs holeMember
        exact noHoles atom (.inList (by simp) occurs) holeMember
      have casesNoHoles : NoHoleOccurrence (holes.map Prod.fst)
          (.list (firstCase :: secondCase :: tail)) := by
        intro atom occurs holeMember
        cases occurs with
        | inList member nested =>
            exact noHoles atom
              (.inList (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)) nested)
              holeMember
      have scrutineeFacts := scrutineeRank generatedAvoid' fuel renames fresh
        copiedScrutinee afterScrutinee renamesBinderForm scrutineeNoHoles
        (by simpa [copyWithMacros] using scrutineeAccepted)
      obtain ⟨casesSubbag, casesLength⟩ :=
        copyCasesWithMacros_rankRelevantForRules_caseRows_frontier_subbag
          macros rules copyOrigin fuel holes renames afterScrutinee
          (firstCase :: secondCase :: tail) copiedCases final casesSafe
          casesNoHoles generatedAvoid' renamesBinderForm
          (by simpa [copyCasesWithMacros] using casesAccepted)
      have headFrontier : callsFrontier rules (.atom head) = [] := by
        apply callsFrontier_eq_of_success rules (.atom head) 1 []
        simp [calls, callOperations]
      have rootCandidatesEq :
          callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) =
            callsRootCandidates rules []
              (.atom head :: scrutinee :: firstCase :: secondCase :: tail) := by
        simp [callsRootCandidates, casesLength]
      have sourceFrontier :
          callsFrontier rules (.list
            (.atom head :: scrutinee :: firstCase :: secondCase :: tail)) =
          callsRootCandidates rules []
              (.atom head :: scrutinee :: firstCase :: secondCase :: tail) ++
            callsFrontier rules scrutinee ++
              callsFrontierMany rules (firstCase :: secondCase :: tail) := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsFrontierMany, headFrontier, List.append_assoc]
      have outputFrontier : callsFrontier rules copied =
          callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) ++
            callsFrontier rules copiedScrutinee ++ callsFrontierMany rules copiedCases := by
        rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsFrontierMany, headFrontier, List.append_assoc]
      refine ⟨?_, ?_⟩
      · intro outputHead outputEq
        have impossible := outputShape.symm.trans outputEq
        cases impossible
      · rw [outputFrontier, sourceFrontier, rootCandidatesEq]
        simpa [List.append_assoc] using ListSubbag.append
          (ListSubbag.refl (callsRootCandidates rules []
            (.atom head :: scrutinee :: firstCase :: secondCase :: tail)))
          (ListSubbag.append scrutineeFacts.2 casesSubbag)

/-- A one-row match uses the same rank argument as a multi-row match, with
    the copier's single-case decomposition. -/
theorem copyWithMacros_match_single_rankRelevantForRules_of_components
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (holes : Holes) (head : Atom) (scrutinee caseRow : Tree)
    (matchForm : head.name = "match")
    (notMacro : macros.contains head.name = false)
    (notHole : lookup head.name holes = none)
    (scrutineeRank : CopyRankRelevantForRules macros copyOrigin holes rules scrutinee)
    (caseSafe : CaseRowsWithRankRelevantForRules macros copyOrigin holes rules [caseRow]) :
    CopyRankRelevantForRules macros copyOrigin holes rules
      (.list [.atom head, scrutinee, caseRow]) := by
  intro generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations] at accepted
  | succ fuel =>
      obtain ⟨copiedScrutinee, afterScrutinee, copiedCases,
          scrutineeAccepted, casesAccepted, outputShape⟩ :=
        MacroTermination.copyWithMacros_match_tree_default_parts macros fuel copyOrigin
          fresh final holes renames head scrutinee caseRow copied matchForm notMacro
          (by simpa [notHole]) accepted
      have scrutineeNoHoles : NoHoleOccurrence (holes.map Prod.fst) scrutinee := by
        intro atom occurs
        exact noHoles atom (.inList (by simp) occurs)
      have casesNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list [caseRow]) := by
        intro atom occurs
        cases occurs with
        | inList member nested =>
            exact noHoles atom (.inList (by simp [member]) nested)
      have scrutineeFacts := scrutineeRank generatedAvoid fuel renames fresh
        copiedScrutinee afterScrutinee binderForm scrutineeNoHoles
        (by simpa [copyWithMacros] using scrutineeAccepted)
      obtain ⟨casesSubbag, casesLength⟩ :=
        copyCasesWithMacros_rankRelevantForRules_caseRows_frontier_subbag
          macros rules copyOrigin fuel holes renames afterScrutinee [caseRow] copiedCases
          final caseSafe casesNoHoles generatedAvoid binderForm
          (by simpa [copyCasesWithMacros] using casesAccepted)
      have headFrontier : callsFrontier rules (.atom head) = [] := by
        apply callsFrontier_eq_of_success rules (.atom head) 1 []
        simp [calls, callOperations]
      have rootCandidatesEq :
          callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) =
            callsRootCandidates rules [] (.atom head :: scrutinee :: [caseRow]) := by
        simp [callsRootCandidates, casesLength]
      have sourceFrontier : callsFrontier rules (.list [.atom head, scrutinee, caseRow]) =
          callsRootCandidates rules [] (.atom head :: scrutinee :: [caseRow]) ++
            callsFrontier rules scrutinee ++ callsFrontierMany rules [caseRow] := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsFrontierMany, headFrontier, List.append_assoc]
      have outputFrontier : callsFrontier rules copied =
          callsRootCandidates rules [] (.atom head :: copiedScrutinee :: copiedCases) ++
            callsFrontier rules copiedScrutinee ++ callsFrontierMany rules copiedCases := by
        rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsFrontierMany, headFrontier, List.append_assoc]
      refine ⟨?_, ?_⟩
      · intro outputHead outputEq
        have impossible := outputShape.symm.trans outputEq
        cases impossible
      · rw [outputFrontier, sourceFrontier, rootCandidatesEq]
        simpa [List.append_assoc] using ListSubbag.append
          (ListSubbag.refl (callsRootCandidates rules []
            (.atom head :: scrutinee :: [caseRow])))
          (ListSubbag.append scrutineeFacts.2 casesSubbag)

theorem copyWithMacros_macroCall_rankRelevantForRules_of_components
    (macros : List String) (copyOrigin : Nat) (rules : List (Nat × Tree))
    (holes : Holes) (head : Atom) (arguments : List Tree)
    (knownMacro : macros.contains head.name = true)
    (headNotHole : lookup head.name holes = none)
    (childrenRank : ∀ argument, argument ∈ arguments →
      CopyRankRelevantForRules macros copyOrigin holes rules argument) :
    CopyRankRelevantForRules macros copyOrigin holes rules
      (.list (.atom head :: arguments)) := by
  intro generatedAvoid fuel renames fresh copied final renamesBinderForm noHoles accepted
  cases fuel with
  | zero => simp [copyWithMacros, operations, knownMacro, headNotHole] at accepted
  | succ fuel =>
      obtain ⟨copiedArguments, argumentsAccepted, outputShape⟩ :=
        copyWithMacros_root_macro_call_parts macros fuel copyOrigin holes renames fresh final
          head arguments copied knownMacro (by simp [headNotHole]) accepted
      have argumentsNoHoles : NoHoleOccurrence (holes.map Prod.fst) (.list arguments) := by
        intro atom occurs holeMember
        cases occurs with
        | inList member nested =>
            exact noHoles atom (.inList (List.mem_cons_of_mem _ member) nested) holeMember
      have argumentsRankFacts := copyManyWithMacros_rankRelevantForRules_of_pointwise
        macros copyOrigin holes rules arguments childrenRank
      have argumentsSubbag := argumentsRankFacts generatedAvoid fuel renames fresh
        copiedArguments final renamesBinderForm argumentsNoHoles
        (by simpa [copyManyWithMacros] using argumentsAccepted)
      have argumentsLength := copyManyWithMacros_preserves_length macros fuel copyOrigin
        holes renames fresh arguments copiedArguments final argumentsAccepted
      have headNotHoleKeys : head.name ∉ holes.map Prod.fst := by
        intro member
        have found := lookup_isSome_of_mem_keys head.name holes member
        simp [headNotHole] at found
      have headFrontier : callsFrontier rules (.atom head) = [] := by
        apply callsFrontier_eq_of_success rules (.atom head) 1 []
        simp [calls, callOperations, headNotHoleKeys]
      have copiedHeadFrontier :
          callsFrontier rules (.atom {head with origin := some copyOrigin}) = [] := by
        apply callsFrontier_eq_of_success rules
          (.atom {head with origin := some copyOrigin}) 1 []
        simp [calls, callOperations, headNotHoleKeys]
      have rootCandidatesEq :
          callsRootCandidates rules []
              (.atom {head with origin := some copyOrigin} :: copiedArguments) =
            callsRootCandidates rules [] (.atom head :: arguments) := by
        simp [callsRootCandidates, headNotHoleKeys, argumentsLength]
      have sourceFrontier :
          callsFrontier rules (.list (.atom head :: arguments)) =
            callsRootCandidates rules [] (.atom head :: arguments) ++
              callsFrontierMany rules arguments := by
        rw [callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsFrontierMany, headFrontier]
      have outputFrontier : callsFrontier rules copied =
          callsRootCandidates rules []
              (.atom {head with origin := some copyOrigin} :: copiedArguments) ++
            callsFrontierMany rules copiedArguments := by
        rw [outputShape, callsFrontier_list_eq_rootCandidates_append_frontierMany]
        simp [callsFrontierMany, copiedHeadFrontier]
      refine ⟨?_, ?_⟩
      · intro outputHead outputEq
        have impossible := outputShape.symm.trans outputEq
        cases impossible
      · rw [outputFrontier, sourceFrontier, rootCandidatesEq]
        exact ListSubbag.append (ListSubbag.refl
          (callsRootCandidates rules [] (.atom head :: arguments))) argumentsSubbag

mutual
theorem OrdinaryOrLambdaRankSafeTree.toCopyRankRelevantForRules
    {rules : List (Nat × Tree)} (copyOrigin : Nat) {holes : Holes} {tree : Tree}
    (safe : OrdinaryOrLambdaRankSafeTree rules holes tree) :
    CopyRankRelevantForRules (macroNames rules) copyOrigin holes rules tree := by
  exact OrdinaryOrLambdaRankSafeTree.rec
    (motive_1 := fun tree _safe =>
      CopyRankRelevantForRules (macroNames rules) copyOrigin holes rules tree)
    (motive_2 := fun rows _safe =>
      CaseRowsWithRankRelevantForRules (macroNames rules) copyOrigin holes rules rows)
    (by
      intro tree shapeSafe generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
      exact (copyRankRelevantForRules_of_copyShapeAtAllFuels (macroNames rules) copyOrigin
        holes rules (tree := tree)
        (shapeSafe.toCopyShapesAtAllFuels (copyOrigin := copyOrigin)))
        generatedAvoid fuel renames fresh copied final binderForm noHoles accepted)
    (by
      intro head parameters result body originalNames templateForm notMacro notHole
        noLambdaCandidates parameterNamesMatch parametersDistinct bodySafe bodyRank generatedAvoid
      exact copyWithMacros_lambda_rankRelevant_of_components (macroNames rules) copyOrigin rules
        generatedAvoid holes head parameters result body originalNames templateForm notMacro
        notHole noLambdaCandidates parameterNamesMatch parametersDistinct bodyRank)
    (by
      intro head bindings body originalNames letForm notMacro notHole noLetCandidates
        bindingNamesMatch bindingsDistinct bindingsRank bodySafe bodyRank generatedAvoid
      exact (copyWithMacros_let_rankRelevantForRules_of_components (macroNames rules)
        copyOrigin rules generatedAvoid holes head bindings body originalNames letForm notMacro
        notHole noLetCandidates bindingNamesMatch bindingsDistinct (bindingsRank copyOrigin)
        bodyRank) generatedAvoid)
    (by
      intro head scrutinee firstCase secondCase tail matchForm notMacro notHole
        scrutineeSafe casesSafe scrutineeRank casesRank generatedAvoid
      exact (copyWithMacros_match_rankRelevantForRules_of_components (macroNames rules)
        copyOrigin rules holes head scrutinee firstCase secondCase tail
        matchForm notMacro notHole scrutineeRank casesRank) generatedAvoid)
    (by
      intro head scrutinee caseRow matchForm notMacro notHole scrutineeSafe caseSafe
        scrutineeRank casesRank generatedAvoid
      exact (copyWithMacros_match_single_rankRelevantForRules_of_components
        (macroNames rules) copyOrigin rules holes head scrutinee caseRow matchForm
        notMacro notHole scrutineeRank casesRank) generatedAvoid)
    (by
      intro head arguments knownMacro headNotHole children childrenIH generatedAvoid
      exact (copyWithMacros_macroCall_rankRelevantForRules_of_components
        (macroNames rules) copyOrigin rules holes head arguments knownMacro headNotHole
        childrenIH) generatedAvoid)
    (by
      intro items headSafe children childrenIH generatedAvoid fuel renames fresh copied final
        binderForm noHoles accepted
      have rootCandidatesSubbag : CopyRootCandidatesSubbagForRules
          (macroNames rules) copyOrigin holes rules items :=
        rootCandidates_subbag_of_rankSafeChildren (macroNames rules) copyOrigin holes rules
          items headSafe childrenIH (fun name notMacro arity =>
            targetsOfSignature_eq_nil_of_not_mem_macroNames rules name arity 0
              (by simpa [macroNames] using notMacro))
      exact copyWithMacros_ordinaryList_rankRelevant_of_components (macroNames rules)
        copyOrigin holes rules items headSafe rootCandidatesSubbag childrenIH generatedAvoid fuel
        renames fresh copied final binderForm noHoles accepted)
    (by
      intro items usesCopyMany rootCandidatesSubbag children childrenIH generatedAvoid
      exact copyWithMacros_fallbackList_rankRelevant_of_components
        (macroNames rules) copyOrigin holes rules items usesCopyMany
        (rootCandidatesSubbag copyOrigin)
        childrenIH generatedAvoid)
    (by exact (show CaseRowsWithRankRelevantForRules
      (macroNames rules) copyOrigin holes rules [] from .nil))
    (by
      intro body tail bodySafe tailSafe bodyRank tailRank
      exact .default body tail bodyRank tailRank)
    (by
      intro constructor parameters body originalNames tail namesMatch namesDistinct
        bodySafe tailSafe bodyRank tailRank
      exact .pattern constructor parameters body originalNames tail namesMatch namesDistinct
        bodyRank tailRank)
    safe

theorem OrdinaryOrLambdaRankSafeCaseRows.toCaseRowsWithRankRelevantForRules
    {rules : List (Nat × Tree)} (copyOrigin : Nat) {holes : Holes}
    {rows : List Tree} (safe : OrdinaryOrLambdaRankSafeCaseRows rules holes rows) :
    CaseRowsWithRankRelevantForRules (macroNames rules) copyOrigin holes rules rows := by
  exact OrdinaryOrLambdaRankSafeCaseRows.rec
    (motive_1 := fun tree _safe =>
      CopyRankRelevantForRules (macroNames rules) copyOrigin holes rules tree)
    (motive_2 := fun rows _safe =>
      CaseRowsWithRankRelevantForRules (macroNames rules) copyOrigin holes rules rows)
    (by
      intro tree shapeSafe generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
      exact (copyRankRelevantForRules_of_copyShapeAtAllFuels (macroNames rules) copyOrigin
        holes rules (tree := tree)
        (shapeSafe.toCopyShapesAtAllFuels (copyOrigin := copyOrigin)))
        generatedAvoid fuel renames fresh copied final binderForm noHoles accepted)
    (by
      intro head parameters result body originalNames templateForm notMacro notHole
        noLambdaCandidates parameterNamesMatch parametersDistinct bodySafe bodyRank generatedAvoid
      exact copyWithMacros_lambda_rankRelevant_of_components (macroNames rules) copyOrigin rules
        generatedAvoid holes head parameters result body originalNames templateForm notMacro
        notHole noLambdaCandidates parameterNamesMatch parametersDistinct bodyRank)
    (by
      intro head bindings body originalNames letForm notMacro notHole noLetCandidates
        bindingNamesMatch bindingsDistinct bindingsRank bodySafe bodyRank generatedAvoid
      exact (copyWithMacros_let_rankRelevantForRules_of_components (macroNames rules)
        copyOrigin rules generatedAvoid holes head bindings body originalNames letForm notMacro
        notHole noLetCandidates bindingNamesMatch bindingsDistinct (bindingsRank copyOrigin)
        bodyRank) generatedAvoid)
    (by
      intro head scrutinee firstCase secondCase tail matchForm notMacro notHole
        scrutineeSafe casesSafe scrutineeRank casesRank generatedAvoid
      exact (copyWithMacros_match_rankRelevantForRules_of_components (macroNames rules)
        copyOrigin rules holes head scrutinee firstCase secondCase tail
        matchForm notMacro notHole scrutineeRank casesRank) generatedAvoid)
    (by
      intro head scrutinee caseRow matchForm notMacro notHole scrutineeSafe caseSafe
        scrutineeRank casesRank generatedAvoid
      exact (copyWithMacros_match_single_rankRelevantForRules_of_components
        (macroNames rules) copyOrigin rules holes head scrutinee caseRow matchForm
        notMacro notHole scrutineeRank casesRank) generatedAvoid)
    (by
      intro head arguments knownMacro headNotHole children childrenIH generatedAvoid
      exact (copyWithMacros_macroCall_rankRelevantForRules_of_components
        (macroNames rules) copyOrigin rules holes head arguments knownMacro headNotHole
        childrenIH) generatedAvoid)
    (by
      intro items headSafe children childrenIH generatedAvoid fuel renames fresh copied final
        binderForm noHoles accepted
      have rootCandidatesSubbag : CopyRootCandidatesSubbagForRules
          (macroNames rules) copyOrigin holes rules items :=
        rootCandidates_subbag_of_rankSafeChildren (macroNames rules) copyOrigin holes rules
          items headSafe childrenIH (fun name notMacro arity =>
            targetsOfSignature_eq_nil_of_not_mem_macroNames rules name arity 0
              (by simpa [macroNames] using notMacro))
      exact copyWithMacros_ordinaryList_rankRelevant_of_components (macroNames rules)
        copyOrigin holes rules items headSafe rootCandidatesSubbag childrenIH generatedAvoid fuel
        renames fresh copied final binderForm noHoles accepted)
    (by
      intro items usesCopyMany rootCandidatesSubbag children childrenIH generatedAvoid
      exact copyWithMacros_fallbackList_rankRelevant_of_components
        (macroNames rules) copyOrigin holes rules items usesCopyMany
        (rootCandidatesSubbag copyOrigin)
        childrenIH generatedAvoid)
    (by exact (show CaseRowsWithRankRelevantForRules
      (macroNames rules) copyOrigin holes rules [] from .nil))
    (by
      intro body tail bodySafe tailSafe bodyRank tailRank
      exact .default body tail bodyRank tailRank)
    (by
      intro constructor parameters body originalNames tail namesMatch namesDistinct
        bodySafe tailSafe bodyRank tailRank
      exact .pattern constructor parameters body originalNames tail namesMatch namesDistinct
        bodyRank tailRank)
    safe
end

theorem OrdinaryOrLambdaRankSafeTree.fallbackList
    {rules : List (Nat × Tree)} {holes : Holes} (items : List Tree)
    (dispatchSafe : CopyManyFallbackConditions (macroNames rules) holes items)
    (children : ∀ child, child ∈ items → OrdinaryOrLambdaRankSafeTree rules holes child) :
    OrdinaryOrLambdaRankSafeTree rules holes (.list items) := by
  have usesCopyMany := copyListUsesCopyMany_of_dispatchSafe
    (macroNames rules) holes items dispatchSafe
  have macroDispatchFalse : CopyRootMacroDispatchFalse (macroNames rules) holes items := by
    simpa [CopyManyFallbackConditions, CopyRootMacroDispatchFalse] using dispatchSafe.1
  have rootCandidatesSubbag : ∀ copyOrigin,
      CopyRootCandidatesSubbagForRules (macroNames rules) copyOrigin holes rules items := by
    intro copyOrigin
    exact rootCandidates_subbag_of_copyManyChildren (macroNames rules) copyOrigin holes
      rules items usesCopyMany macroDispatchFalse
      (fun child member => (children child member).toCopyRankRelevantForRules copyOrigin)
      (fun name notMacro arity =>
        targetsOfSignature_eq_nil_of_not_mem_macroNames rules name arity 0 (by
          simpa [macroNames] using notMacro))
  exact .fallbackListRank items usesCopyMany rootCandidatesSubbag children

theorem OrdinaryOrLambdaRankSafeTree.bindingRowsRankRelevantForRules
    {rules : List (Nat × Tree)} {holes : Holes} {bindings : List Tree}
    (safe : ∀ row, row ∈ bindings →
      ∃ (name : Atom) (annotation value : Tree),
        row = .list [.list [.atom name, annotation], value] ∧
          OrdinaryOrLambdaRankSafeTree rules holes value) :
    ∀ copyOrigin,
      BindingRowsWithRankRelevantForRules (macroNames rules) copyOrigin holes rules bindings := by
  intro copyOrigin
  induction bindings with
  | nil => exact .nil
  | cons row tail ih =>
      obtain ⟨name, annotation, value, rowShape, valueSafe⟩ := safe row (by simp)
      subst row
      refine .cons name annotation value tail
        (valueSafe.toCopyRankRelevantForRules copyOrigin) ?_
      apply ih
      intro nextRow member
      exact safe nextRow (List.mem_cons_of_mem _ member)

private theorem bindingRows_member_atom_name_of_parser {rows : List Tree}
    (shape : BindingRows rows) {names : List String}
    (parsed : bindingNames rows = some names) {row : Tree} (member : row ∈ rows) :
    ∃ name : Atom, ∃ annotation value : Tree,
      row = .list [.list [.atom name, annotation], value] := by
  induction shape generalizing names row with
  | nil => simp at member
  | @cons nameTree annotation value tail tailShape ih =>
      cases nameTree with
      | atom name =>
          cases tailParsed : bindingNames tail with
          | none => simp [bindingNames, tailParsed] at parsed
          | some tailNames =>
              simp only [List.mem_cons] at member
              rcases member with same | inTail
              · subst row
                exact ⟨name, annotation, value, rfl⟩
              · exact ih tailParsed inTail
      | list fields => simp [bindingNames] at parsed

private theorem OrdinaryOrLambdaRankSafeTree.bindingRowValueSafe
    {rules : List (Nat × Tree)} {holes : Holes}
    (name : Atom) (annotation value : Tree)
    (safe : OrdinaryOrLambdaRankSafeTree rules holes
      (.list [.list [.atom name, annotation], value])) :
    OrdinaryOrLambdaRankSafeTree rules holes value := by
  cases safe with
  | positional copySafe =>
      cases copySafe with
      | ordinaryList items headSafe children =>
          exact .positional (children value (by simp))
  | ordinaryListRank items headSafe children => exact children value (by simp)
  | fallbackListRank items usesCopyMany candidates children => exact children value (by simp)

/-- A rank-safe tree of parsed let rows provides rank safety for every
    initializer, and therefore for the full rank-relevant binding package. -/
theorem OrdinaryOrLambdaRankSafeTree.bindingValuesSafe
    {rules : List (Nat × Tree)} {holes : Holes} {bindings : List Tree}
    (safe : OrdinaryOrLambdaRankSafeTree rules holes (.list bindings))
    {names : List String} (parsed : bindingNames bindings = some names) :
    ∀ row, row ∈ bindings →
      ∃ (name : Atom) (annotation value : Tree),
        row = .list [.list [.atom name, annotation], value] ∧
          OrdinaryOrLambdaRankSafeTree rules holes value := by
  have rowsShape : BindingRows bindings := bindingNames_success_rows bindings names parsed
  intro row member
  obtain ⟨name, annotation, value, rowShape⟩ :=
    bindingRows_member_atom_name_of_parser rowsShape parsed member
  have rowSafe : OrdinaryOrLambdaRankSafeTree rules holes row := by
    cases safe with
    | positional copySafe =>
        cases copySafe with
        | ordinaryList items headSafe children => exact .positional (children row member)
        | _ => simp [bindingNames] at parsed
    | ordinaryListRank items headSafe children => exact children row member
    | fallbackListRank items usesCopyMany candidates children => exact children row member
    | _ => simp [bindingNames] at parsed
  have valueSafe : OrdinaryOrLambdaRankSafeTree rules holes value := by
    have rowSafe' : OrdinaryOrLambdaRankSafeTree rules holes
        (.list [.list [.atom name, annotation], value]) := by
      rw [← rowShape]
      exact rowSafe
    exact OrdinaryOrLambdaRankSafeTree.bindingRowValueSafe name annotation value rowSafe'
  exact ⟨name, annotation, value, rowShape, valueSafe⟩

/-- The concrete let-root obligations packaged for a checked expansion yield
    the reusable rank-relevant certificate for that selected template. -/
theorem LetRootRankRelevantFacts.toTemplateRankRelevant
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final}
    (facts : LetRootRankRelevantFacts evidence)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules) :
    ∀ fuel (renames : Renames) (fresh : Nat) (copied : Tree) (final : Nat),
      RenameValuesHaveBinderForm renames →
      NoHoleOccurrence (evidence.holes.map Prod.fst) evidence.template →
      copyWithMacros (macroNames rules) fuel evidence.origin evidence.holes renames fresh
        evidence.template = some (copied, final) →
      (∀ outputHead, copied = .atom outputHead →
        ∃ sourceHead : Atom, evidence.template = .atom sourceHead) ∧
      ListSubbag (callsFrontier rules copied) (callsFrontier rules evidence.template) := by
  rw [facts.templateShape]
  exact copyWithMacros_let_rankRelevant_of_components (macroNames rules) evidence.origin
    rules generatedAvoid evidence.holes facts.head facts.bindings facts.body facts.originalNames
    facts.letForm facts.notMacro facts.notHole facts.noLetCandidates
    facts.bindingNamesMatch facts.bindingsDistinct facts.bindingsRank facts.bodyRank

/-- The general CStep context traversal can use rank-relevant facts directly
    for let roots, without first proving positional shape preservation. -/
theorem CStep.frontier_block_of_let_root_rankRelevant_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      LetRootRankRelevantFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have selectedCopied := selected.copied
  rw [selectedFacts.templateShape] at selectedCopied
  obtain ⟨copiedBindings, _localNames, _middle, copiedBody,
      _bindingsAccepted, _bodyAccepted, outputShape⟩ :=
    copyWithMacros_let_decomposition (macroNames rules) target.fuel selected.origin
      selected.holes [] source.fresh target.fresh selectedFacts.head
      selectedFacts.bindings selectedFacts.body rootOutput selectedFacts.originalNames
      selectedFacts.letForm selectedFacts.notMacro selectedFacts.notHole
      selectedFacts.bindingNamesMatch selectedFacts.bindingsDistinct selectedCopied
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    have impossible :
        .list [.atom selectedFacts.head, .list copiedBindings, copiedBody] =
          Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch selectedFacts.parsed atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  obtain ⟨split', firstMatch'⟩ := splitAndFirst
  let facts' := facts evidenceNonempty context selected' beforeRows' afterRows'
    ⟨split', firstMatch'⟩
  exact selected'.let_output_frontier_subbag_at_split_rankRelevant graph
    generatedAvoid facts'.head facts'.bindings facts'.body
    facts'.templateShape facts'.letForm facts'.notMacro facts'.notHole
    facts'.noLetCandidates facts'.originalNames facts'.bindingNamesMatch
    facts'.bindingsDistinct facts'.bindingsRank facts'.bodyRank beforeRows' afterRows'
    split' facts'.parsed

/-- Rank decrease for a let-root step follows from the directly stated
    rank-relevant certificates of its initializer rows and body. -/
theorem CStep.let_root_rankRelevant_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      LetRootRankRelevantFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  exact (step.frontier_block_of_let_root_rankRelevant_conditions graph generatedAvoid
    facts).toRankFrontierBlock graph.ranksAccepted |>.profile_decreases

/-- A checked program cannot have an infinite execution when every selected
    root expansion is covered by let rank-relevant copy facts. -/
theorem CheckedMacroProgram.no_infinite_chain_of_let_root_rankRelevant
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (facts : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      LetRootRankRelevantFacts selected) :
    False := by
  exact CStep.no_infinite_chain_of_frontierExpansionBlock
    rules program.graph.edges program.graph.ranks program.graph.ranksAccepted
    chain steps (fun state => callsFrontier rules state.tree)
    (by
      intro source target step
      exact step.frontier_block_of_let_root_rankRelevant_conditions program.graph
        program.generatedBinderNamesAvoidRules (facts step))

/-- Connect the checked let copier case to the actual CStep block theorem.
    The context traversal is derived from the selected rule; the let-specific
    facts discharge only the root copy and generated-name frontier obligations. -/
theorem CStep.frontier_block_of_let_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      LetRootCopyFacts selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  let selectedFacts := facts evidenceNonempty context selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have selectedCopied := selected.copied
  rw [selectedFacts.templateShape] at selectedCopied
  obtain ⟨copiedBindings, _localNames, _middle, copiedBody,
      _bindingsAccepted, _bodyAccepted, outputShape⟩ :=
    copyWithMacros_let_decomposition (macroNames rules) target.fuel selected.origin
      selected.holes [] source.fresh target.fresh selectedFacts.head
      selectedFacts.bindings selectedFacts.body rootOutput selectedFacts.originalNames
      selectedFacts.letForm selectedFacts.notMacro selectedFacts.notHole
      selectedFacts.bindingNamesMatch selectedFacts.bindingsDistinct selectedCopied
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    have impossible :
        .list [.atom selectedFacts.head, .list copiedBindings, copiedBody] =
          Tree.atom outputHead := outputShape.symm.trans outputEq
    cases impossible
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch selectedFacts.parsed atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  obtain ⟨split', firstMatch'⟩ := splitAndFirst
  let facts' := facts evidenceNonempty context selected' beforeRows' afterRows'
    ⟨split', firstMatch'⟩
  exact selected'.let_output_frontier_subbag_at_split graph facts'.head
    facts'.bindings facts'.body facts'.templateShape facts'.letForm facts'.notMacro
    facts'.notHole facts'.noLetCandidates facts'.originalNames facts'.bindingNamesMatch
    facts'.bindingsDistinct facts'.bindingsShapeAll facts'.bodyShapeAll facts'.generatedNamesAvoid
    beforeRows' afterRows' split' facts'.parsed

/-- Rank the block obtained for a let-root step and expose the lexicographic
    descent used by the termination proof. -/
theorem CStep.let_root_rank_profile_decreases
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree)
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      LetRootCopyFacts selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  exact (step.frontier_block_of_let_root_conditions graph facts).toRankFrontierBlock
    graph.ranksAccepted |>.profile_decreases

theorem CStep.rank_profile_decreases_of_liftable_root_conditions
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (conditions : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierLiftable rules graph context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
          (∀ prior, prior ∈ beforeRows →
            (matchRule prior.2 rootInput).isNone = true)) →
        ListSubbag (callsFrontier rules rootOutput)
          (staticChildren graph.edges beforeRows.length)) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := @CStep.frontier_block_of_liftable_root_conditions
    rules source target step graph
      (fun {rootInput rootOutput} evidenceNonempty context =>
        conditions (rootInput := rootInput) (rootOutput := rootOutput)
          evidenceNonempty context)
  have ranked := block.toRankFrontierBlock graph.ranksAccepted
  exact ranked.profile_decreases

/-- Every step in an infinite execution would induce a checked block
    replacement if each selected expansion satisfies the local liftability
    and frontier-coverage conditions. The checked rank graph then rules out
    that execution. -/
theorem CStep.no_infinite_chain_of_liftable_root_conditions
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (conditions : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierLiftable rules graph context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
          (∀ prior, prior ∈ beforeRows →
            (matchRule prior.2 rootInput).isNone = true)) →
        ListSubbag (callsFrontier rules rootOutput)
          (staticChildren graph.edges beforeRows.length)) :
    False := by
  exact CStep.no_infinite_chain_of_frontierExpansionBlock
    rules graph.edges graph.ranks graph.ranksAccepted chain steps
    (fun state => callsFrontier rules state.tree)
    (by
      intro source target step
      exact step.frontier_block_of_liftable_root_conditions graph
        (conditions step))

/-- The checked-program form of the termination result. Source validation and
    the rank-checked graph stay attached to the same ordered rule table; each
    execution step needs only its local context-lifting and output-coverage
    evidence. -/
theorem CheckedMacroProgram.no_infinite_chain_of_liftable_root_conditions
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (conditions : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierLiftable rules program.graph context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
          (∀ prior, prior ∈ beforeRows →
            (matchRule prior.2 rootInput).isNone = true)) →
        ListSubbag (callsFrontier rules rootOutput)
          (staticChildren program.graph.edges beforeRows.length)) :
    False := by
  exact CStep.no_infinite_chain_of_liftable_root_conditions program.graph
    chain steps conditions

/-- A root-copy proof needs only the parsed rule, the atom-output shape fact,
    and coverage of the copied root frontier. The checked expansion context's
    liftability is derived from those facts instead of being supplied by the
    caller. -/
private def rootFormalName : Tree → Option String
  | .atom atom => some atom.name
  | _ => none

private theorem holeEntries_extract_formal_names :
    ∀ (formals arguments : List Tree) (holes : Holes),
      holeEntries formals arguments = some holes →
      ∃ names, formals.mapM rootFormalName = some names ∧
        holes.map Prod.fst = names := by
  intro formals
  induction formals with
  | nil =>
      intro arguments holes matched
      cases arguments with
      | nil =>
          simp [holeEntries] at matched
          subst holes
          exact ⟨[], by simp, by simp⟩
      | cons argument tail => simp [holeEntries] at matched
  | cons formal tail ih =>
      cases formal with
      | list items =>
          intro arguments holes matched
          simp [holeEntries] at matched
      | atom atom =>
          intro arguments holes matched
          cases arguments with
          | nil => simp [holeEntries] at matched
          | cons argument arguments =>
              cases tailMatched : holeEntries tail arguments with
              | none => simp [holeEntries, tailMatched] at matched
              | some tailHoles =>
                  have holesEq : (atom.name, argument) :: tailHoles = holes := by
                    simpa [holeEntries, tailMatched] using matched
                  subst holes
                  obtain ⟨names, parsed, namesEq⟩ := ih arguments tailHoles tailMatched
                  refine ⟨atom.name :: names, ?_, ?_⟩
                  · simpa [List.mapM_cons, rootFormalName, parsed]
                  · simp [namesEq]

private theorem matchRule_parameters_from_success
    (rule input : Tree) (holes : Holes) (template : Tree)
    (matched : matchRule rule input = some (holes, template)) :
    ∃ names, parameters rule = some (names, template) ∧
      holes.map Prod.fst = names := by
  unfold matchRule at matched
  split at matched
  all_goals try split at matched
  case h_1.inl =>
    rename_i _ _ pattern formals _ _ ruleTemplate called arguments _
    rcases Option.map_eq_some'.mp matched with
      ⟨generatedHoles, holesAccepted, pairAccepted⟩
    have holesEq : generatedHoles = holes := congrArg Prod.fst pairAccepted
    have templateEq : ruleTemplate = template := by
      simpa using congrArg Prod.snd pairAccepted
    subst holes
    subst template
    obtain ⟨names, namesParsed, namesEq⟩ :=
      holeEntries_extract_formal_names formals arguments generatedHoles holesAccepted
    refine ⟨names, ?_, namesEq⟩
    simpa [MacroTermination.parameters, rootFormalName] using namesParsed
  all_goals simp_all

theorem RootExpansionEvidence.parameters_from_match
    {rules : List (Nat × Tree)} {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template) := by
  obtain ⟨names, parsed, namesEq⟩ := matchRule_parameters_from_success
    evidence.rule input evidence.holes evidence.template evidence.matched
  rw [← namesEq] at parsed
  exact parsed

/-- Once an expansion selects a row in a checked rank graph, its matched
    formal names cannot occur in the selected template. This packages the
    graph's self-edge rejection as the invariant needed by the general
    shape-preserving copy argument. -/
theorem RootExpansionEvidence.template_no_formal_holes
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    NoHoleOccurrence (evidence.holes.map Prod.fst) evidence.template := by
  intro atom occurs holeMember
  exact graph.no_template_hole_occurrence evidence.origin evidence.rule
    (evidence.holes.map Prod.fst) evidence.template evidence.member
    evidence.parameters_from_match atom occurs holeMember

/-- A checked template's literal list head cannot be substituted from the
    captured arguments. -/
theorem RootExpansionEvidence.template_literal_head_notHole
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    {head : Atom} {tail : List Tree}
    (templateShape : evidence.template = .list (.atom head :: tail)) :
    lookup head.name evidence.holes = none := by
  have noHoles := evidence.template_no_formal_holes graph
  rw [templateShape] at noHoles
  cases found : lookup head.name evidence.holes with
  | none => rfl
  | some argument =>
      have member : head.name ∈ evidence.holes.map Prod.fst :=
        lookup_some_implies_mem_keys head.name evidence.holes argument found
      have absent := noHoles head (.inList (by simp) (.here head))
      exact False.elim (absent member)

/-- Under the checked-graph no-hole invariant, a list that missed the outer
    literal-macro gate cannot have a macro name as its literal head. This
    turns the dispatch boolean into the `notMacro` premise used by the
    lambda, let, and match proof routes. -/
theorem RootExpansionEvidence.notMacro_of_dispatchGateFalse
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final)
    {head : Atom} {tail : List Tree}
    (templateShape : evidence.template = .list (.atom head :: tail))
    (gateFalse :
      ((macroNames rules).contains head.name &&
        (lookup head.name evidence.holes).isNone) = false) :
    (macroNames rules).contains head.name = false := by
  have notHole := evidence.template_literal_head_notHole graph templateShape
  simpa [notHole] using gateFalse

/-- If a checked expansion actually copied a literal lambda template, the
    lambda dispatch could only have succeeded after its parameter list parsed
    and its names passed the distinctness check. -/
theorem RootExpansionEvidence.lambda_parameters_valid_of_copied
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (parameters : List Tree) (result body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, result, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none) :
    ∃ originalNames, parameterNames parameters = some originalNames ∧
      Lexical.distinctNames originalNames = true := by
  have notMacro' : (macroNames rules).contains "lambda" = false := by
    simpa [lambdaForm] using notMacro
  have notHole' : lookup "lambda" evidence.holes = none := by
    simpa [lambdaForm] using notHole
  have accepted := evidence.copied
  rw [templateShape] at accepted
  cases copyFuel with
  | zero =>
      simp [copyWithMacros, operations, named, lambdaForm, notMacro', notHole'] at accepted
  | succ fuel =>
      cases parsed : parameterNames parameters with
      | none =>
          simp [copyWithMacros, operations, named, lambdaForm, notMacro', notHole', parsed]
            at accepted
      | some originalNames =>
          cases distinct : Lexical.distinctNames originalNames with
          | false =>
              simp [copyWithMacros, operations, named, lambdaForm, notMacro', notHole',
                parsed, distinct] at accepted
          | true => exact ⟨originalNames, by simpa [parsed], distinct⟩

/-- The analogous successful-copy fact for let bindings. -/
theorem RootExpansionEvidence.let_bindings_valid_of_copied
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none) :
    ∃ originalNames, bindingNames bindings = some originalNames ∧
      Lexical.distinctNames originalNames = true := by
  have notMacro' : (macroNames rules).contains "let" = false := by
    simpa [letForm] using notMacro
  have notHole' : lookup "let" evidence.holes = none := by
    simpa [letForm] using notHole
  have accepted := evidence.copied
  rw [templateShape] at accepted
  cases copyFuel with
  | zero =>
      simp [copyWithMacros, operations, named, letForm, notMacro', notHole'] at accepted
  | succ fuel =>
      cases parsed : bindingNames bindings with
      | none =>
          simp [copyWithMacros, operations, named, letForm, notMacro', notHole', parsed]
            at accepted
      | some originalNames =>
          cases distinct : Lexical.distinctNames originalNames with
          | false =>
              simp [copyWithMacros, operations, named, letForm, notMacro', notHole',
                parsed, distinct] at accepted
          | true => exact ⟨originalNames, by simpa [parsed], distinct⟩

def MatchDefaultRootCopyFacts.of_ordinaryOrMacroChildren_of_checkedHead
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutinee body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, scrutinee, .list [.list [], body]])
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (scrutineeSafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes scrutinee)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchDefaultRootCopyFacts evidence := by
  have notHole := evidence.template_literal_head_notHole graph templateShape
  exact MatchDefaultRootCopyFacts.of_ordinaryOrMacroChildren evidence head scrutinee body
    templateShape matchForm notMacro (by simpa [Option.isNone, notHole])
    scrutineeSafe bodySafe parsed

def MatchDefaultCasesRootCopyFacts.of_ordinaryOrMacroChildren_of_checkedHead
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (scrutineeItems : List Tree)
    (firstCase secondCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: .list scrutineeItems :: firstCase :: secondCase :: tail))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (scrutineeSafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes
      (.list scrutineeItems))
    (casesSafe : OrdinaryOrMacroDefaultRowsSafe (macroNames rules) evidence.holes
      (firstCase :: secondCase :: tail))
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    MatchDefaultCasesRootCopyFacts evidence := by
  have notHole := evidence.template_literal_head_notHole graph templateShape
  exact MatchDefaultCasesRootCopyFacts.of_ordinaryOrMacroChildren evidence head
    scrutineeItems firstCase secondCase tail templateShape matchForm notMacro
    (by simpa [Option.isNone, notHole]) scrutineeSafe casesSafe parsed

def LetRootCopyFacts.of_ordinaryOrMacroChildren_of_checkedHead
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (bindings : List Tree) (body : Tree) (originalNames : List String)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (notMacro : (macroNames rules).contains head.name = false)
    (noLetCandidates : targetsOfSignature head.name 2 0 rules = [])
    (bindingNamesMatch : bindingNames bindings = some originalNames)
    (bindingsDistinct : Lexical.distinctNames originalNames = true)
    (bindingsSafe : OrdinaryOrMacroBindingRowsSafe (macroNames rules) evidence.holes bindings)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LetRootCopyFacts evidence := by
  have notHole := evidence.template_literal_head_notHole graph templateShape
  exact LetRootCopyFacts.of_ordinaryOrMacroChildren evidence head bindings body originalNames
    templateShape letForm notMacro notHole noLetCandidates bindingNamesMatch bindingsDistinct
    bindingsSafe bodySafe generatedNamesAvoid parsed

/-- A checked template cannot use a formal parameter name as its literal
    list head. This convenience builder derives the lambda head's hole
    exclusion from the checked expansion evidence instead of asking the
    caller to restate it. -/
def LambdaRootCopyFacts.of_ordinaryOrMacroBody_of_checkedHead
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (originalNames : List String)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (generatedNamesAvoid : GeneratedBinderNamesAvoidRules rules)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LambdaRootCopyFacts evidence := by
  have noHole := evidence.template_literal_head_notHole graph templateShape
  exact LambdaRootCopyFacts.of_ordinaryOrMacroBody evidence head parameters resultExpr body
    originalNames templateShape lambdaForm notMacro (by simpa [Option.isNone, noHole])
    noLambdaCandidates parameterNamesMatch parametersDistinct bodySafe generatedNamesAvoid parsed

def LambdaRootRankRelevantFacts.of_ordinaryOrMacroBody_of_checkedHead
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (originalNames : List String)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LambdaRootRankRelevantFacts evidence := by
  have noHole := evidence.template_literal_head_notHole graph templateShape
  exact ⟨head, parameters, resultExpr, body, originalNames, templateShape, lambdaForm,
    notMacro, (by simpa [Option.isNone, noHole]), noLambdaCandidates, parameterNamesMatch,
    parametersDistinct,
    copyRankRelevantForRules_of_copyShapeAtAllFuels (macroNames rules) evidence.origin
      evidence.holes rules body
      (bodySafe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin)),
    parsed⟩

def LambdaRootRankRelevantFacts.of_ordinaryOrLambdaRankSafeBody_of_checkedHead
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {input output : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh input output final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (originalNames : List String)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : OrdinaryOrLambdaRankSafeTree rules evidence.holes body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    LambdaRootRankRelevantFacts evidence := by
  have noHole := evidence.template_literal_head_notHole graph templateShape
  exact ⟨head, parameters, resultExpr, body, originalNames, templateShape, lambdaForm,
    notMacro, (by simpa [Option.isNone, noHole]), noLambdaCandidates, parameterNamesMatch,
    parametersDistinct, bodySafe.toCopyRankRelevantForRules evidence.origin, parsed⟩

theorem CStep.frontier_block_of_root_copy_reduction_facts
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      (∀ outputHead, rootOutput = .atom outputHead →
        ∃ templateHead, selected.template = .atom templateHead) ∧
      ListSubbag (callsFrontier rules rootOutput)
        (staticChildren graph.edges beforeRows.length)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    evidence.first_match_prefix
  obtain ⟨atomTemplate, _outputCovered⟩ :=
    facts evidenceNonempty selected beforeRows afterRows
      ⟨split, firstMatch⟩
  have parsed := selected.parameters_from_match
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch parsed atomTemplate
  refine ⟨liftable, ?_⟩
  intro selected' beforeRows' afterRows' splitAndFirst
  exact (facts evidenceNonempty selected' beforeRows' afterRows' splitAndFirst).2

/-- The general root-copy reduction facts give the rank decrease for one
    arbitrary `CStep`, after the context and selected-rule prefix have been
    recovered from the step itself. -/
theorem CStep.rank_profile_decreases_of_root_copy_reduction_facts
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (facts : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      (∀ outputHead, rootOutput = .atom outputHead →
        ∃ templateHead, selected.template = .atom templateHead) ∧
      ListSubbag (callsFrontier rules rootOutput)
        (staticChildren graph.edges beforeRows.length)) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  have block := step.frontier_block_of_root_copy_reduction_facts graph facts
  exact block.toRankFrontierBlock graph.ranksAccepted |>.profile_decreases

/-- Lift per-root copy-reduction evidence across every step of an execution.
    An accepted rank graph then excludes every infinite `CStep` chain. -/
theorem CheckedMacroProgram.no_infinite_chain_of_root_copy_reduction_facts
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (facts : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      (∀ outputHead, rootOutput = .atom outputHead →
        ∃ templateHead, selected.template = .atom templateHead) ∧
      ListSubbag (callsFrontier rules rootOutput)
        (staticChildren program.graph.edges beforeRows.length)) :
    False := by
  exact CStep.no_infinite_chain_of_frontierExpansionBlock
    rules program.graph.edges program.graph.ranks program.graph.ranksAccepted
    chain steps (fun state => callsFrontier rules state.tree)
    (by
      intro source target step
      exact step.frontier_block_of_root_copy_reduction_facts program.graph
        (facts step))

/-- Erasing origins preserves the outer constructor of a tree. -/
private theorem source_is_atom_of_erased_atom {tree : Tree} {head : Atom}
    (same : eraseOrigins tree = .atom head) : ∃ source, tree = .atom source := by
  cases tree with
  | atom source => exact ⟨source, rfl⟩
  | list items => simp [eraseOrigins] at same

/-- The shape invariant implies the two rank relevant copy facts, while
    keeping the binder form assumption explicit for future binder aware
    certificates. -/
theorem ShapePreservingTreeCopy.toCopyRankRelevantAtAllFuels
    {macros : List String} {copyOrigin : Nat} {holes : Holes} {tree : Tree}
    (copyShapes : CopyShapeAtAllFuels macros copyOrigin holes tree) :
    CopyRankRelevantAtAllFuels macros copyOrigin holes tree := by
  intro rules generatedAvoid fuel renames fresh copied final binderForm noHoles accepted
  have shape := copyShapes fuel renames fresh copied final accepted
  constructor
  · intro outputHead outputEq
    exact shape.source_atom_of_atom_output outputEq
  · have noRenamedMacroCandidates : ∀ (sourceHead replacement : Atom),
        lookup sourceHead.name renames = some replacement → ∀ arity,
        targetsOfSignature replacement.name arity 0 rules = [] := by
      intro sourceHead replacement found arity
      exact RenameValuesHaveBinderForm.noMacroCandidates generatedAvoid
        binderForm sourceHead replacement found arity
    obtain ⟨sourceTargets, sourceAccepted, subbag⟩ :=
      shape.calls_subbag_of_noHoles noHoles noRenamedMacroCandidates
        (2 * treeNodeCount copied) (callsFrontier rules copied)
        (callsFrontier_spec rules copied)
    have sourceFrontierEq := callsFrontier_eq_of_success rules tree
      (2 * treeNodeCount copied) sourceTargets sourceAccepted
    rw [← sourceFrontierEq] at subbag
    exact subbag

/-- A positional copy certificate for the selected root derives the two
    obligations needed by the arbitrary-step rank bridge: atom roots retain
    their syntax, and copied calls stay within the checked static children. -/
theorem RootExpansionEvidence.root_copy_reduction_facts_of_shapePreserving
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (shape : ShapePreservingTreeCopy evidence.origin evidence.holes []
      evidence.template rootOutput) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  constructor
  · intro outputHead outputEq
    have noHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
        evidence.template := by
      intro atom occurs holeMember
      exact graph.no_template_hole_occurrence evidence.origin evidence.rule
        (evidence.holes.map Prod.fst) evidence.template evidence.member
        evidence.parameters_from_match atom occurs holeMember
    have erased := shape.eraseOrigins_eq_of_noHoles noHoles
    have outputErased : eraseOrigins rootOutput =
        .atom (eraseOriginAtom outputHead) := by rw [outputEq]; simp [eraseOrigins]
    have templateErasedAtom := erased.trans outputErased
    obtain ⟨templateHead, templateEq⟩ :=
      source_is_atom_of_erased_atom templateErasedAtom
    exact ⟨templateHead, templateEq⟩
  · exact evidence.shapePreserving_output_frontier_subbag_at_split graph
      shape evidence.parameters_from_match beforeRows afterRows split

/-- The rank relevant copy interface is sufficient at the selected root:
    its frontier bound is transported through the checked rule's static
    children, with absent formal holes discharged by graph validation. -/
theorem RootExpansionEvidence.root_copy_reduction_facts_of_rankRelevant
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (rankRelevant : CopyRankRelevantAtAllFuels (macroNames rules)
      evidence.origin evidence.holes evidence.template) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  have noHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := evidence.template_no_formal_holes graph
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro sourceHead replacement found
    simp [lookup] at found
  obtain ⟨rootShape, outputSubbagTemplate⟩ := rankRelevant generatedAvoid
    (copyFuel + 1) [] fresh rootOutput final emptyBinderForm noHoles evidence.copied
  constructor
  · exact rootShape
  · obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
      graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
        evidence.rule (evidence.holes.map Prod.fst) evidence.template split
        evidence.parameters_from_match
    have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
      (evidence.holes.map Prod.fst) evidence.template noHoles
    have templateAccepted : calls graph.graphFuel rules [] evidence.template =
        some dependencies := by
      calc
        calls graph.graphFuel rules [] evidence.template =
            calls graph.graphFuel rules (evidence.holes.map Prod.fst)
              evidence.template := templateCallsNoHoles.symm
        _ = some dependencies := dependencyCheck
    have templateDependenciesEq := callsFrontier_eq_of_success rules
      evidence.template graph.graphFuel dependencies templateAccepted
    rw [templateDependenciesEq] at outputSubbagTemplate
    rw [childrenEq]
    exact ListSubbag.append_suffix outputSubbagTemplate

/-- The rank route specialized to the actual checked rule table. This lets
    syntax-directed proofs use rule-specific dispatch facts without widening
    them to unrelated rule tables. -/
theorem RootExpansionEvidence.root_copy_reduction_facts_of_rankRelevantForRules
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (rankRelevant : CopyRankRelevantForRules (macroNames rules)
      evidence.origin evidence.holes rules evidence.template) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  have noHoles : NoHoleOccurrence (evidence.holes.map Prod.fst)
      evidence.template := evidence.template_no_formal_holes graph
  have emptyBinderForm : RenameValuesHaveBinderForm [] := by
    intro sourceHead replacement found
    simp [lookup] at found
  obtain ⟨rootShape, outputSubbagTemplate⟩ := rankRelevant generatedAvoid
    (copyFuel + 1) [] fresh rootOutput final emptyBinderForm noHoles evidence.copied
  constructor
  · exact rootShape
  · obtain ⟨dependencies, dependencyCheck, childrenEq⟩ :=
      graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin
        evidence.rule (evidence.holes.map Prod.fst) evidence.template split
        evidence.parameters_from_match
    have templateCallsNoHoles := (calls_ignore_absent_holes graph.graphFuel).1 rules
      (evidence.holes.map Prod.fst) evidence.template noHoles
    have templateAccepted : calls graph.graphFuel rules [] evidence.template =
        some dependencies := by
      calc
        calls graph.graphFuel rules [] evidence.template =
            calls graph.graphFuel rules (evidence.holes.map Prod.fst)
              evidence.template := templateCallsNoHoles.symm
        _ = some dependencies := dependencyCheck
    have templateDependenciesEq := callsFrontier_eq_of_success rules
      evidence.template graph.graphFuel dependencies templateAccepted
    rw [templateDependenciesEq] at outputSubbagTemplate
    rw [childrenEq]
    exact ListSubbag.append_suffix outputSubbagTemplate

/-- Supported proof routes for one selected expansion. Generic rank-relevant
    and positional certificates coexist with the direct let and match-row
    proofs, so a CStep does not need one uniform copy argument for every root. -/
inductive RootCopyBlockRoute {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final) : Prop where
  | rankRelevant :
      CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
        evidence.holes evidence.template →
      RootCopyBlockRoute evidence
  | rankRelevantForRules :
      CopyRankRelevantForRules (macroNames rules) evidence.origin
        evidence.holes rules evidence.template →
      RootCopyBlockRoute evidence
  | shapePreserving :
      ShapePreservingTreeCopy evidence.origin evidence.holes []
        evidence.template rootOutput →
      RootCopyBlockRoute evidence
  | letRoot : LetRootRankRelevantFacts evidence → RootCopyBlockRoute evidence
  | letShape : LetRootCopyFacts evidence → RootCopyBlockRoute evidence
  | matchCaseRows : MatchCaseRowsRootRankRelevantFacts evidence →
      RootCopyBlockRoute evidence
  | matchCaseRowsForRules : MatchCaseRowsRootRankRelevantForRulesFacts evidence →
      RootCopyBlockRoute evidence
  | matchCaseRowsShape : MatchCaseRowsRootCopyFacts evidence → RootCopyBlockRoute evidence
  | lambda : LambdaRootCopyFacts evidence → RootCopyBlockRoute evidence
  | lambdaRankRelevant : LambdaRootRankRelevantFacts evidence → RootCopyBlockRoute evidence
  | emptyMatch : EmptyMatchRootCopyFacts evidence → RootCopyBlockRoute evidence
  | macroCall : MacroCallRootCopyFacts evidence → RootCopyBlockRoute evidence
  | macroCallShape : MacroCallRootShapeCopyFacts evidence → RootCopyBlockRoute evidence
  | defaultMatch : MatchDefaultRootCopyFacts evidence → RootCopyBlockRoute evidence
  | singleCaseMatch : MatchSingleCaseRootCopyFacts evidence → RootCopyBlockRoute evidence
  | defaultMatchCases : MatchDefaultCasesRootCopyFacts evidence →
      RootCopyBlockRoute evidence

/-- The positional proof route includes ordinary copies and syntax-specific
    copies whose copied output is known to preserve the template's positions. -/
def RootPositionalCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final) : Prop :=
  ShapePreservingTreeCopy evidence.origin evidence.holes []
      evidence.template rootOutput ∨
    Nonempty (EmptyMatchRootCopyFacts evidence) ∨
    Nonempty (MacroCallRootCopyFacts evidence) ∨
    Nonempty (MacroCallRootShapeCopyFacts evidence) ∨
    Nonempty (MatchDefaultRootCopyFacts evidence) ∨
    Nonempty (MatchDefaultCasesRootCopyFacts evidence)

/-- Binder copies need their dedicated freshness and scope facts; let may use
    either the generic rank-relevant proof or its positional proof. -/
def RootBinderCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final) : Prop :=
  Nonempty (LambdaRootRankRelevantFacts evidence) ∨
    Nonempty (LambdaRootCopyFacts evidence) ∨
    Nonempty (LetRootRankRelevantFacts evidence) ∨
    Nonempty (LetRootCopyFacts evidence)

/-- Pattern-row matches use the row-aware route, which tracks bound names
    across each case body. -/
def RootMatchRowsCopyFacts {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final) : Prop :=
  Nonempty (MatchCaseRowsRootRankRelevantFacts evidence) ∨
    Nonempty (MatchCaseRowsRootRankRelevantForRulesFacts evidence) ∨
    Nonempty (MatchCaseRowsRootCopyFacts evidence) ∨
    Nonempty (MatchSingleCaseRootCopyFacts evidence)

/-- Syntax-directed certificate with four proof families: generic rank,
    positional copy, binder-aware copy, and match-row-aware copy. The fields
    are the explicit local safety premises for the selected root. -/
inductive RootCopyDispatchCertificate {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final) : Prop where
  | genericRank :
      CopyRankRelevantForRules (macroNames rules) evidence.origin
        evidence.holes rules evidence.template →
      RootCopyDispatchCertificate evidence
  | positional (facts : RootPositionalCopyFacts evidence) :
      RootCopyDispatchCertificate evidence
  | binderAware (facts : RootBinderCopyFacts evidence) :
      RootCopyDispatchCertificate evidence
  | matchRows (facts : RootMatchRowsCopyFacts evidence) :
      RootCopyDispatchCertificate evidence

/-- Trees whose recursive copier uses only ordinary list and literal macro
    branches directly yield the positional dispatch certificate. This makes
    the nested macro route usable without a per-argument callback. -/
theorem RootCopyDispatchCertificate.of_ordinaryOrMacroSafe
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (safe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes
      evidence.template) :
    RootCopyDispatchCertificate evidence := by
  apply RootCopyDispatchCertificate.positional
  apply Or.inl
  exact safe.toCopyShapesAtAllFuels (copyOrigin := evidence.origin)
    (copyFuel + 1) [] fresh rootOutput final evidence.copied

/-- A recursive ordinary-list proof with parameterized lambdas uses the same
    generic-rank dispatch family, specialized to this checked rule table. -/
theorem RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (safe : OrdinaryOrLambdaRankSafeTree rules evidence.holes evidence.template) :
    RootCopyDispatchCertificate evidence :=
  .genericRank (safe.toCopyRankRelevantForRules evidence.origin)

/-- A literal macro-call root uses the generic-rank route when each recursively
    copied argument has a rank-safe certificate. -/
def RootCopyDispatchCertificate.of_macroCallRecursiveChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (arguments : List Tree)
    (templateShape : evidence.template = .list (.atom head :: arguments))
    (knownMacro : (macroNames rules).contains head.name = true)
    (headNotHole : lookup head.name evidence.holes = none)
    (children : ∀ argument, argument ∈ arguments →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes argument) :
    RootCopyDispatchCertificate evidence := by
  apply RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
  rw [templateShape]
  exact .macroCall head arguments knownMacro headNotHole children

/-- Direct fallback-list route for a selected root. The syntax condition
    verifies that the copier takes `copyMany`; recursive children provide the
    rank evidence used by the generic-rank dispatch family. -/
def RootCopyDispatchCertificate.of_fallbackList
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (items : List Tree)
    (templateShape : evidence.template = .list items)
    (dispatchSafe : CopyManyFallbackConditions (macroNames rules) evidence.holes items)
    (children : ∀ child, child ∈ items →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes child) :
    RootCopyDispatchCertificate evidence := by
  apply RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
  rw [templateShape]
  exact OrdinaryOrLambdaRankSafeTree.fallbackList items dispatchSafe children

/-- Classify every literal `match` root by its row count. A zero-row match
    falls through to the generic list copier; one or more rows use the
    corresponding rank-safe match constructor. -/
def RootCopyDispatchCertificate.of_matchRecursiveChildren
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (scrutinee : Tree) (rows : List Tree)
    (templateShape : evidence.template = .list (.atom head :: scrutinee :: rows))
    (matchForm : head.name = "match")
    (notMacro : (macroNames rules).contains head.name = false)
    (notHole : lookup head.name evidence.holes = none)
    (scrutineeSafe : OrdinaryOrLambdaRankSafeTree rules evidence.holes scrutinee)
    (rowsSafe : OrdinaryOrLambdaRankSafeCaseRows rules evidence.holes rows) :
    RootCopyDispatchCertificate evidence := by
  apply RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
  rw [templateShape]
  cases rows with
  | nil =>
      have dispatchSafe :
          CopyManyFallbackConditions (macroNames rules) evidence.holes
            [.atom head, scrutinee] := by
        constructor
        · simp [CopyManyFallbackConditions, notMacro]
        · simp [CopyManyFallbackConditions]
      exact OrdinaryOrLambdaRankSafeTree.fallbackList [.atom head, scrutinee]
        dispatchSafe (by
          intro child member
          rcases List.mem_cons.mp member with headMember | tailMember
          · cases headMember
            exact .positional (.atom head)
          · have childEq : child = scrutinee := by simpa using tailMember
            subst child
            exact scrutineeSafe)
  | cons first tail =>
      cases tail with
      | nil =>
          exact OrdinaryOrLambdaRankSafeTree.matchSingleRow head scrutinee first
            matchForm notMacro notHole scrutineeSafe (by simpa using rowsSafe)
      | cons second rest =>
          exact .matchRows head scrutinee first second rest matchForm notMacro notHole
            scrutineeSafe rowsSafe

/-- On a checked match-shaped root, the exhaustive dispatch classification
    selects either the literal-macro route or the built-in match-row route. -/
def RootCopyDispatchCertificate.of_checkedMatchDispatchCase
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (scrutinee firstCase : Tree) (tail : List Tree)
    (templateShape : evidence.template =
      .list (.atom head :: scrutinee :: firstCase :: tail))
    (matchForm : head.name = "match")
    (dispatch : CopyListDispatchCase (macroNames rules) evidence.holes
      (.atom head :: scrutinee :: firstCase :: tail))
    (macroChildrenSafe : ∀ child, child ∈ (scrutinee :: firstCase :: tail) →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes child)
    (scrutineeSafe : OrdinaryOrLambdaRankSafeTree rules evidence.holes scrutinee)
    (rowsSafe : OrdinaryOrLambdaRankSafeCaseRows rules evidence.holes
      (firstCase :: tail)) :
    RootCopyDispatchCertificate evidence := by
  cases dispatch with
  | macroCall =>
      rename_i macroGate
      have headNotHole := evidence.template_literal_head_notHole graph templateShape
      have knownMacro : (macroNames rules).contains head.name = true := by
        simpa [headNotHole] using macroGate
      exact RootCopyDispatchCertificate.of_macroCallRecursiveChildren evidence head
        (scrutinee :: firstCase :: tail) templateShape knownMacro headNotHole
        macroChildrenSafe
  | lambdaForm =>
      rename_i parameters body macroGateFalse namedLambda
      have isLambda : head.name = "lambda" := by
        simpa [named] using namedLambda
      rw [matchForm] at isLambda
      exact False.elim ((by decide : ("match" : String) ≠ "lambda") isLambda)
  | letForm =>
      rename_i bindings macroGateFalse namedLet
      have isLet : head.name = "let" := by
        simpa [named] using namedLet
      rw [matchForm] at isLet
      exact False.elim ((by decide : ("match" : String) ≠ "let") isLet)
  | matchRoot =>
      rename_i macroGateFalse namedMatch
      have notMacro := evidence.notMacro_of_dispatchGateFalse graph templateShape
        macroGateFalse
      have notHole := evidence.template_literal_head_notHole graph templateShape
      exact RootCopyDispatchCertificate.of_matchRecursiveChildren evidence head
        scrutinee (firstCase :: tail) templateShape matchForm notMacro notHole
        scrutineeSafe rowsSafe
  | fallback =>
      rename_i conditions
      have matchFalse := CopyManyFallbackConditions.match_false_of_three_or_more
        (macroNames rules) evidence.holes (.atom head) scrutinee firstCase tail conditions
      have matchTrue : named (.atom head) "match" = true := by
        simpa [named] using matchForm
      simp [matchTrue] at matchFalse

/-- A checked lambda-shaped root follows either the outer macro priority or
    the binder-aware lambda route. Parameter parsing and distinctness remain
    explicit premises until they are extracted from copy success. -/
def RootCopyDispatchCertificate.of_checkedLambdaDispatchCase
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (dispatch : CopyListDispatchCase (macroNames rules) evidence.holes
      [.atom head, .list parameters, resultExpr, body])
    (macroChildrenSafe : ∀ child,
      child ∈ ([.list parameters, resultExpr, body] : List Tree) →
        OrdinaryOrLambdaRankSafeTree rules evidence.holes child)
    (bodySafe : OrdinaryOrLambdaRankSafeTree rules evidence.holes body) :
    RootCopyDispatchCertificate evidence := by
  cases dispatch with
  | macroCall =>
      rename_i macroGate
      have headNotHole := evidence.template_literal_head_notHole graph templateShape
      have knownMacro : (macroNames rules).contains head.name = true := by
        simpa [headNotHole] using macroGate
      exact RootCopyDispatchCertificate.of_macroCallRecursiveChildren evidence head
        ([.list parameters, resultExpr, body] : List Tree) templateShape knownMacro
        headNotHole macroChildrenSafe
  | lambdaForm =>
      rename_i macroGateFalse namedLambda
      have notMacro := evidence.notMacro_of_dispatchGateFalse graph templateShape
        macroGateFalse
      have noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [] :=
        targetsOfSignature_eq_nil_of_not_mem_macroNames rules head.name 3 0 (by
          exact (contains_eq_false_iff_not_mem head.name (macroNames rules)).mp notMacro)
      have notHole := evidence.template_literal_head_notHole graph templateShape
      obtain ⟨originalNames, parameterNamesMatch, parametersDistinct⟩ :=
        evidence.lambda_parameters_valid_of_copied head parameters resultExpr body
          templateShape lambdaForm notMacro notHole
      exact .binderAware (Or.inl ⟨
        LambdaRootRankRelevantFacts.of_ordinaryOrLambdaRankSafeBody_of_checkedHead
          graph evidence head parameters resultExpr body originalNames templateShape
          lambdaForm notMacro noLambdaCandidates parameterNamesMatch parametersDistinct
          bodySafe evidence.parameters_from_match⟩)
  | matchRoot =>
      rename_i macroGateFalse namedMatch
      have isMatch : head.name = "match" := by
        simpa [named] using namedMatch
      rw [lambdaForm] at isMatch
      exact False.elim ((by decide : ("lambda" : String) ≠ "match") isMatch)
  | fallback =>
      rename_i conditions
      have lambdaFalse : named (.atom head) "lambda" = false := by
        simp [CopyManyFallbackConditions] at conditions
        exact conditions.2.1
      have lambdaTrue : named (.atom head) "lambda" = true := by
        simpa [named] using lambdaForm
      simp [lambdaTrue] at lambdaFalse

/-- A checked let-shaped root follows the literal-macro priority or the
    binder-aware let route.  The binding parser, binding-row safety, body
    safety, and generated-name exclusion are kept as explicit premises. -/
def RootCopyDispatchCertificate.of_checkedLetDispatchCase
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (bindings : List Tree) (body : Tree)
    (templateShape : evidence.template = .list [.atom head, .list bindings, body])
    (letForm : head.name = "let")
    (bodySafe : OrdinaryOrLambdaRankSafeTree rules evidence.holes body)
    (dispatch : CopyListDispatchCase (macroNames rules) evidence.holes
      [.atom head, .list bindings, body])
    (macroChildrenSafe : ∀ child,
      child ∈ ([.list bindings, body] : List Tree) →
        OrdinaryOrLambdaRankSafeTree rules evidence.holes child) :
    RootCopyDispatchCertificate evidence := by
  cases dispatch with
  | macroCall =>
      rename_i macroGate
      have headNotHole := evidence.template_literal_head_notHole graph templateShape
      have knownMacro : (macroNames rules).contains head.name = true := by
        simpa [headNotHole] using macroGate
      exact RootCopyDispatchCertificate.of_macroCallRecursiveChildren evidence head
        ([.list bindings, body] : List Tree) templateShape knownMacro headNotHole
        macroChildrenSafe
  | letForm =>
      rename_i macroGateFalse namedLet
      have notMacro := evidence.notMacro_of_dispatchGateFalse graph templateShape
        macroGateFalse
      have noLetCandidates : targetsOfSignature head.name 2 0 rules = [] :=
        targetsOfSignature_eq_nil_of_not_mem_macroNames rules head.name 2 0
          ((contains_eq_false_iff_not_mem head.name (macroNames rules)).mp notMacro)
      have notHole := evidence.template_literal_head_notHole graph templateShape
      obtain ⟨originalNames, bindingNamesMatch, bindingsDistinct⟩ :=
        evidence.let_bindings_valid_of_copied head bindings body templateShape
          letForm notMacro notHole
      have bindingsTreeSafe := macroChildrenSafe (.list bindings) (by simp)
      have bindingValuesSafe := bindingsTreeSafe.bindingValuesSafe bindingNamesMatch
      have bindingsRank := OrdinaryOrLambdaRankSafeTree.bindingRowsRankRelevantForRules
        bindingValuesSafe
      have safeTree : OrdinaryOrLambdaRankSafeTree rules evidence.holes
          evidence.template := by
        rw [templateShape]
        exact .letRoot head bindings body originalNames letForm notMacro notHole
          noLetCandidates bindingNamesMatch bindingsDistinct bindingsRank bodySafe
      exact RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe safeTree
  | matchRoot =>
      rename_i macroGateFalse namedMatch
      have isMatch : head.name = "match" := by
        simpa [named] using namedMatch
      rw [letForm] at isMatch
      exact False.elim ((by decide : ("let" : String) ≠ "match") isMatch)
  | fallback =>
      rename_i conditions
      have letFalse : named (.atom head) "let" = false := by
        simp [CopyManyFallbackConditions] at conditions
        exact conditions.2.1
      have letTrue : named (.atom head) "let" = true := by
        simpa [named] using letForm
      simp [letTrue] at letFalse

/-- The exhaustive fallback classification follows the generic rank route.
    The other four classifications are ruled out by the same priority
    conditions recorded in `CopyManyFallbackConditions`. -/
def RootCopyDispatchCertificate.of_checkedFallbackDispatchCase
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (items : List Tree)
    (templateShape : evidence.template = .list items)
    (dispatch : CopyListDispatchCase (macroNames rules) evidence.holes items)
    (fallbackConditions : CopyManyFallbackConditions (macroNames rules)
      evidence.holes items)
    (childrenSafe : ∀ child, child ∈ items →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes child) :
    RootCopyDispatchCertificate evidence := by
  cases dispatch with
  | macroCall =>
      rename_i head arguments macroGate
      have impossible := fallbackConditions.1
      simp [macroGate] at impossible
  | lambdaForm =>
      rename_i head parameters result body macroGateFalse namedLambda
      have lambdaFalse : named (.atom head) "lambda" = false := by
        simp [CopyManyFallbackConditions] at fallbackConditions
        exact fallbackConditions.2.1
      simp [lambdaFalse] at namedLambda
  | letForm =>
      rename_i head bindings body macroGateFalse namedLet
      have letFalse : named (.atom head) "let" = false := by
        simp [CopyManyFallbackConditions] at fallbackConditions
        exact fallbackConditions.2.1
      simp [letFalse] at namedLet
  | matchRoot =>
      rename_i head scrutinee firstCase tail macroGateFalse namedMatch
      have matchFalse := CopyManyFallbackConditions.match_false_of_three_or_more
        (macroNames rules) evidence.holes (.atom head) scrutinee firstCase tail
        fallbackConditions
      simp [matchFalse] at namedMatch
  | fallback =>
      exact RootCopyDispatchCertificate.of_fallbackList evidence items
        templateShape fallbackConditions childrenSafe

/-- Combine the exhaustive copier classification with its five route
    constructors.  The syntax-specific premises supply only binder parsing,
    row safety, and recursive-child safety; dispatch priority itself is
    derived from the checked template and the classifier. -/
def RootCopyDispatchCertificate.of_checkedListDispatchCase
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (items : List Tree)
    (templateShape : evidence.template = .list items)
    (dispatch : CopyListDispatchCase (macroNames rules) evidence.holes items)
    (childrenSafe : ∀ child, child ∈ items →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes child) :
    RootCopyDispatchCertificate evidence := by
  cases dispatch with
  | macroCall =>
      rename_i head arguments macroGate
      have headNotHole := evidence.template_literal_head_notHole graph templateShape
      have knownMacro : (macroNames rules).contains head.name = true := by
        simpa [headNotHole] using macroGate
      exact RootCopyDispatchCertificate.of_macroCallRecursiveChildren evidence head
        arguments templateShape knownMacro headNotHole (by
          intro child member
          exact childrenSafe child (List.mem_cons_of_mem (.atom head) member))
  | lambdaForm =>
      rename_i head parameters result body macroGateFalse namedLambda
      have shape : evidence.template =
          .list [.atom head, .list parameters, result, body] := by
        simpa using templateShape
      have isLambda : head.name = "lambda" := by
        simpa [named] using namedLambda
      have bodySafe := childrenSafe body (by simp)
      exact RootCopyDispatchCertificate.of_checkedLambdaDispatchCase graph evidence
        head parameters result body shape isLambda
        (.lambdaForm head parameters result body macroGateFalse namedLambda)
        (by
          intro child member
          exact childrenSafe child (by
            simpa [List.mem_cons, or_assoc] using Or.inr member))
        bodySafe
  | letForm =>
      rename_i head bindings body macroGateFalse namedLet
      have shape : evidence.template =
          .list [.atom head, .list bindings, body] := by
        simpa using templateShape
      have isLet : head.name = "let" := by
        simpa [named] using namedLet
      have bodySafe := childrenSafe body (by simp)
      exact RootCopyDispatchCertificate.of_checkedLetDispatchCase graph evidence
        head bindings body shape isLet bodySafe
        (.letForm head bindings body macroGateFalse namedLet)
        (by
          intro child member
          exact childrenSafe child (by
            simpa [List.mem_cons, or_assoc] using Or.inr member))
  | matchRoot =>
      rename_i head scrutinee firstCase tail macroGateFalse namedMatch
      have shape : evidence.template =
          .list (.atom head :: scrutinee :: firstCase :: tail) := by
        simpa using templateShape
      have isMatch : head.name = "match" := by
        simpa [named] using namedMatch
      have notMacro := evidence.notMacro_of_dispatchGateFalse graph shape macroGateFalse
      have notHole := evidence.template_literal_head_notHole graph shape
      have rowsSyntax := evidence.match_case_rows_valid_of_copied graph head scrutinee
        firstCase tail shape isMatch notMacro notHole
      have rowsSafe := caseRows_toOrdinaryOrLambdaRankSafeCaseRows rowsSyntax (by
        intro pattern body rowMember
        have rowInItems : .list [.list pattern, body] ∈
            (.atom head :: scrutinee :: firstCase :: tail) :=
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ rowMember)
        exact (childrenSafe (.list [.list pattern, body]) rowInItems).caseRowBody)
      have scrutineeSafe := childrenSafe scrutinee (by simp)
      exact RootCopyDispatchCertificate.of_checkedMatchDispatchCase graph evidence
        head scrutinee firstCase tail shape isMatch
        (.matchRoot head scrutinee firstCase tail macroGateFalse namedMatch)
        (by
          intro child member
          exact childrenSafe child (by
            simpa [List.mem_cons, List.mem_cons, or_assoc] using Or.inr member))
        scrutineeSafe rowsSafe
  | fallback =>
      rename_i conditions
      exact RootCopyDispatchCertificate.of_checkedFallbackDispatchCase evidence
        items templateShape (.fallback items conditions) conditions childrenSafe

/-- Safety evidence required by the exhaustive root-template dispatcher.
    Its fields describe recursive children and the binder or row invariants
    used by the built-in syntax forms. -/
structure CheckedRootSyntaxSafety {rules : List (Nat × Tree)}
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final) where
  childrenSafe : ∀ child, child ∈ (match evidence.template with
    | .atom _ => []
    | .list items => items) →
    OrdinaryOrLambdaRankSafeTree rules evidence.holes child

/-- Program-level certificate for the recursive syntax invariant of every
    rule template. It quantifies over actual argument environments with the
    same formal names, so a runtime step does not need a separate root-safety
    proof. -/
structure RootSyntaxCheckedMacroProgram (rules : List (Nat × Tree))
    extends CheckedMacroProgram rules where
  ruleTemplatesSafe : ∀ (owner : Nat) (rule : Tree) (formalNames : List String)
      (template : Tree),
    (owner, rule) ∈ rules →
    MacroTermination.parameters rule = some (formalNames, template) →
    ∀ (holes : Holes), holes.map Prod.fst = formalNames →
      OrdinaryOrLambdaRankSafeTree rules holes template

theorem RootExpansionEvidence.rankSafe_of_rootSyntaxCheckedProgram
    {rules : List (Nat × Tree)} (program : RootSyntaxCheckedMacroProgram rules)
    {fuel fresh final : Nat} {input output : Tree}
    (evidence : RootExpansionEvidence rules fuel fresh input output final) :
    OrdinaryOrLambdaRankSafeTree rules evidence.holes evidence.template := by
  exact program.ruleTemplatesSafe evidence.origin evidence.rule
    (evidence.holes.map Prod.fst) evidence.template evidence.member
    evidence.parameters_from_match evidence.holes rfl

/-- Every selected template is either an atom, which takes the positional
    route, or a list whose concrete copier branch is classified exhaustively
    and connected to one of the four root-certificate families. -/
def RootCopyDispatchCertificate.of_checkedRootSyntax
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (template : Tree) (templateEq : evidence.template = template)
    (childrenSafe : ∀ child, child ∈ (match template with
      | .atom _ => []
      | .list items => items) →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes child) :
    RootCopyDispatchCertificate evidence := by
  cases template with
  | atom value =>
      apply RootCopyDispatchCertificate.of_ordinaryOrMacroSafe
      simpa [templateEq] using
        (OrdinaryOrMacroCopySafeTree.atom (macros := macroNames rules)
          (holes := evidence.holes) value)
  | list items =>
      apply RootCopyDispatchCertificate.of_checkedListDispatchCase graph evidence items
        (by simpa using templateEq) (copyListDispatchCase_total (macroNames rules)
          evidence.holes items)
      · intro child member
        exact childrenSafe child (by simpa using member)

/-- Turn one of the four syntax-aware safety certificates into the common
    root-copy route consumed by the arbitrary-step rank theorem. -/
theorem RootCopyDispatchCertificate.toRootCopyBlockRoute
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (certificate : RootCopyDispatchCertificate evidence) :
    RootCopyBlockRoute evidence := by
  cases certificate with
  | genericRank facts => exact .rankRelevantForRules facts
  | positional facts =>
      rcases facts with shape | emptyMatch | macroCall | macroCallShape |
        defaultMatch | defaultMatchCases
      · exact .shapePreserving shape
      · exact .emptyMatch (Classical.choice emptyMatch)
      · exact .macroCall (Classical.choice macroCall)
      · exact .macroCallShape (Classical.choice macroCallShape)
      · exact .defaultMatch (Classical.choice defaultMatch)
      · exact .defaultMatchCases (Classical.choice defaultMatchCases)
  | binderAware facts =>
      rcases facts with lambdaRank | lambda | letRank | letShape
      · exact .lambdaRankRelevant (Classical.choice lambdaRank)
      · exact .lambda (Classical.choice lambda)
      · exact .letRoot (Classical.choice letRank)
      · exact .letShape (Classical.choice letShape)
  | matchRows facts =>
      rcases facts with caseRowsRank | caseRowsForRules | caseRowsShape | singleCase
      · exact .matchCaseRowsForRules
          (Classical.choice caseRowsRank).toRankRelevantForRulesFacts
      · exact .matchCaseRowsForRules (Classical.choice caseRowsForRules)
      · exact .matchCaseRowsShape (Classical.choice caseRowsShape)
      · exact .singleCaseMatch (Classical.choice singleCase)

/-- Every concrete root-copy route belongs to one of the four dispatch
    certificate families. This reverse direction makes the family
    classification independent of which syntax-specific proof built the
    route. -/
theorem RootCopyDispatchCertificate.ofRootCopyBlockRoute
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (route : RootCopyBlockRoute evidence) :
    RootCopyDispatchCertificate evidence := by
  cases route with
  | rankRelevant facts =>
      exact RootCopyDispatchCertificate.genericRank
        (copyRankRelevantForRules_of_atAllFuels facts)
  | rankRelevantForRules facts => exact .genericRank facts
  | shapePreserving facts => exact .positional (Or.inl facts)
  | letRoot facts => exact .binderAware (Or.inr (Or.inr (Or.inl ⟨facts⟩)))
  | letShape facts => exact .binderAware (Or.inr (Or.inr (Or.inr ⟨facts⟩)))
  | matchCaseRows facts => exact .matchRows (Or.inl ⟨facts⟩)
  | matchCaseRowsForRules facts => exact .matchRows (Or.inr (Or.inl ⟨facts⟩))
  | matchCaseRowsShape facts => exact .matchRows (Or.inr (Or.inr (Or.inl ⟨facts⟩)))
  | lambda facts => exact .binderAware (Or.inr (Or.inl ⟨facts⟩))
  | lambdaRankRelevant facts => exact .binderAware (Or.inl ⟨facts⟩)
  | emptyMatch facts => exact .positional (Or.inr (Or.inl ⟨facts⟩))
  | macroCall facts => exact .positional (Or.inr (Or.inr (Or.inl ⟨facts⟩)))
  | macroCallShape facts =>
      exact .positional (Or.inr (Or.inr (Or.inr (Or.inl ⟨facts⟩))))
  | defaultMatch facts =>
      exact .positional (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨facts⟩)))))
  | singleCaseMatch facts => exact .matchRows (Or.inr (Or.inr (Or.inr ⟨facts⟩)))
  | defaultMatchCases facts =>
      exact .positional (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨facts⟩)))))

def RootCopyDispatchCertificate.of_matchCaseRowsRankFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchCaseRowsRootRankRelevantFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .matchRows (Or.inr (Or.inl ⟨facts.toRankRelevantForRulesFacts⟩))

def RootCopyDispatchCertificate.of_matchCaseRowsRankRelevantForRulesFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchCaseRowsRootRankRelevantForRulesFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .matchRows (Or.inr (Or.inl ⟨facts⟩))

def RootCopyDispatchCertificate.of_matchCaseRowsShapeFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchCaseRowsRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .matchRows (Or.inr (Or.inr (Or.inl ⟨facts⟩)))

def RootCopyDispatchCertificate.of_lambdaFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : LambdaRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .binderAware (Or.inr (Or.inl ⟨facts⟩))

def RootCopyDispatchCertificate.of_lambdaRankRelevantFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : LambdaRootRankRelevantFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .binderAware (Or.inl ⟨facts⟩)

def RootCopyDispatchCertificate.of_lambdaRankRelevantBodySafe
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : OrdinaryOrMacroCopySafeTree (macroNames rules) evidence.holes body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    RootCopyDispatchCertificate evidence :=
  RootCopyDispatchCertificate.of_lambdaRankRelevantFacts
    (LambdaRootRankRelevantFacts.of_ordinaryOrMacroBody_of_checkedHead graph evidence head
      parameters resultExpr body originalNames templateShape lambdaForm notMacro
      noLambdaCandidates parameterNamesMatch parametersDistinct bodySafe parsed)

def RootCopyDispatchCertificate.of_lambdaRankRelevantRecursiveBodySafe
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    (graph : CheckedMacroGraph rules)
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (head : Atom) (parameters : List Tree) (resultExpr body : Tree)
    (originalNames : List String)
    (templateShape : evidence.template =
      .list [.atom head, .list parameters, resultExpr, body])
    (lambdaForm : head.name = "lambda")
    (notMacro : (macroNames rules).contains head.name = false)
    (noLambdaCandidates : targetsOfSignature head.name 3 0 rules = [])
    (parameterNamesMatch : parameterNames parameters = some originalNames)
    (parametersDistinct : Lexical.distinctNames originalNames = true)
    (bodySafe : OrdinaryOrLambdaRankSafeTree rules evidence.holes body)
    (parsed : MacroTermination.parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    RootCopyDispatchCertificate evidence :=
  RootCopyDispatchCertificate.of_lambdaRankRelevantFacts
    (LambdaRootRankRelevantFacts.of_ordinaryOrLambdaRankSafeBody_of_checkedHead graph evidence
      head parameters resultExpr body originalNames templateShape lambdaForm notMacro
      noLambdaCandidates parameterNamesMatch parametersDistinct bodySafe parsed)

def RootCopyDispatchCertificate.of_letRankFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : LetRootRankRelevantFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .binderAware (Or.inr (Or.inr (Or.inl ⟨facts⟩)))

def RootCopyDispatchCertificate.of_letShapeFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : LetRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .binderAware (Or.inr (Or.inr (Or.inr ⟨facts⟩)))

def RootCopyDispatchCertificate.of_emptyMatchFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : EmptyMatchRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .positional (Or.inr (Or.inl ⟨facts⟩))

def RootCopyDispatchCertificate.of_macroCallFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MacroCallRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .positional (Or.inr (Or.inr (Or.inl ⟨facts⟩)))

def RootCopyDispatchCertificate.of_macroCallShapeFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MacroCallRootShapeCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .positional (Or.inr (Or.inr (Or.inr (Or.inl ⟨facts⟩))))

def RootCopyDispatchCertificate.of_defaultMatchFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchDefaultRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .positional (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨facts⟩)))))

def RootCopyDispatchCertificate.of_defaultMatchCasesFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchDefaultCasesRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .positional (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨facts⟩)))))

def RootCopyDispatchCertificate.of_matchSingleCaseFacts
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (facts : MatchSingleCaseRootCopyFacts evidence) :
    RootCopyDispatchCertificate evidence :=
  .matchRows (Or.inr (Or.inr (Or.inr ⟨facts⟩)))

/-- The ordinary recursive-copy branch of the dispatcher is covered by the
    counter-neutrality condition itself. In particular, once the selected
    template is known to be neutral at every list head, the copier cannot
    enter the macro, lambda, let, or match special branches, and its successful
    result supplies the positional route without asking the caller to choose a
    route separately. -/
theorem RootCopyBlockRoute.of_counterNeutralTemplate
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (neutral : CounterNeutralTree (macroNames rules) evidence.template) :
    RootCopyBlockRoute evidence := by
  apply RootCopyBlockRoute.shapePreserving
  exact (copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) evidence.template neutral (copyFuel + 1) evidence.origin fresh
    evidence.holes [] rootOutput final evidence.copied).toShapePreserving

theorem RootCopyDispatchCertificate.of_counterNeutralTemplate
    {rules : List (Nat × Tree)} {copyFuel fresh final : Nat}
    {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (neutral : CounterNeutralTree (macroNames rules) evidence.template) :
    RootCopyDispatchCertificate evidence := by
  apply RootCopyDispatchCertificate.positional
  exact Or.inl ((copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) evidence.template neutral (copyFuel + 1) evidence.origin fresh
    evidence.holes [] rootOutput final evidence.copied).toShapePreserving)

/-- Every supported route produces the common checked root-reduction facts. -/
theorem RootCopyBlockRoute.toRootCopyReductionFacts
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    {evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final}
    (route : RootCopyBlockRoute evidence)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows) :
    (∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, evidence.template = .atom templateHead) ∧
    ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
  cases route with
  | rankRelevant rankFacts =>
      exact evidence.root_copy_reduction_facts_of_rankRelevant graph generatedAvoid
        beforeRows afterRows split rankFacts
  | rankRelevantForRules rankFacts =>
      exact evidence.root_copy_reduction_facts_of_rankRelevantForRules graph generatedAvoid
        beforeRows afterRows split rankFacts
  | shapePreserving shape =>
      exact evidence.root_copy_reduction_facts_of_shapePreserving graph
        beforeRows afterRows split shape
  | letRoot letFacts =>
      exact letFacts.toRootCopyReductionFacts graph generatedAvoid beforeRows afterRows split
  | letShape facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      obtain ⟨copiedBindings, _localNames, _middle, copiedBody,
          _bindingsAccepted, _bodyAccepted, outputShape⟩ :=
        copyWithMacros_let_decomposition (macroNames rules) copyFuel evidence.origin
          evidence.holes [] fresh final facts.head facts.bindings facts.body rootOutput
          facts.originalNames facts.letForm facts.notMacro facts.notHole
          facts.bindingNamesMatch facts.bindingsDistinct accepted
      constructor
      · intro outputHead outputEq
        have impossible : Tree.list
            [.atom facts.head, .list copiedBindings, copiedBody] = Tree.atom outputHead :=
          outputShape.symm.trans outputEq
        cases impossible
      · exact evidence.let_output_frontier_subbag_at_split graph facts.head facts.bindings
          facts.body facts.templateShape facts.letForm facts.notMacro facts.notHole
          facts.noLetCandidates facts.originalNames facts.bindingNamesMatch
          facts.bindingsDistinct facts.bindingsShapeAll facts.bodyShapeAll
          facts.generatedNamesAvoid beforeRows afterRows split facts.parsed
  | matchCaseRows matchFacts =>
      exact matchFacts.toRootCopyReductionFacts graph beforeRows afterRows split
  | matchCaseRowsForRules matchFacts =>
      exact matchFacts.toRootCopyReductionFacts graph beforeRows afterRows split
  | matchCaseRowsShape facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
          _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
        MacroTermination.copyWithMacros_match_tree_cases_parts (macroNames rules) copyFuel
          evidence.origin fresh final evidence.holes [] facts.head facts.scrutinee
          facts.firstCase facts.secondCase facts.tail rootOutput facts.matchForm
          facts.notMacro facts.notHole accepted
      constructor
      · intro outputHead outputEq
        have impossible :
            Tree.list (.atom facts.head :: copiedScrutinee :: copiedCases) =
              Tree.atom outputHead := outputShape.symm.trans outputEq
        cases impossible
      · exact evidence.match_case_rows_output_frontier_subbag_at_split graph facts.head
          facts.scrutinee facts.firstCase facts.secondCase facts.tail facts.templateShape
          facts.matchForm facts.notMacro facts.notHole facts.scrutineeShapeAll facts.casesSafe
          facts.generatedNamesAvoid beforeRows afterRows split facts.parsed
  | lambda facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      obtain ⟨copiedParameters, _names, _next, copiedBody, _parameterShape,
          _parameterCopies, _namesBinderForm, _bodyShape, outputShape⟩ :=
        copyWithMacros_lambda_parameter_body_shapes_of_copyShape
          (macroNames rules) copyFuel evidence.origin fresh evidence.holes facts.head
          facts.parameters facts.resultExpr facts.lambdaBody rootOutput final
          facts.originalNames facts.lambdaForm facts.notMacro facts.notHole
          facts.parameterNamesMatch facts.parametersDistinct facts.bodyShapeAll accepted
      constructor
      · intro outputHead outputEq
        have impossible : Tree.list
            [.atom facts.head, .list copiedParameters, facts.resultExpr, copiedBody] =
            Tree.atom outputHead := outputShape.symm.trans outputEq
        cases impossible
      · exact evidence.lambda_output_frontier_subbag_at_split graph facts.head
          facts.parameters facts.resultExpr facts.lambdaBody facts.templateShape facts.lambdaForm
          facts.notMacro facts.notHole facts.noLambdaCandidates facts.originalNames
          facts.parameterNamesMatch facts.parametersDistinct facts.bodyShapeAll
          generatedAvoid beforeRows afterRows split facts.parsed
  | lambdaRankRelevant facts =>
      exact facts.toRootCopyReductionFacts graph generatedAvoid beforeRows afterRows split
  | emptyMatch facts =>
      have wholeShape := evidence.empty_match_shapePreserving_copy facts.head
        facts.scrutinee facts.templateShape facts.matchForm facts.notMacro facts.notHole
        facts.scrutineeSafe
      exact evidence.root_copy_reduction_facts_of_shapePreserving graph
        beforeRows afterRows split wholeShape
  | macroCall facts =>
      have argumentsShape := CounterNeutralTrees.toCopyShapesAtAllFuels facts.argumentsSafe
        (copyOrigin := evidence.origin) (holes := evidence.holes)
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      have copiedShape := copyWithMacros_root_macro_call_shapePreserving_of_argumentShapes
        (macroNames rules) copyFuel evidence.origin fresh evidence.holes [] facts.head
        facts.arguments rootOutput final facts.knownMacro facts.headNotHole argumentsShape
        accepted
      have wholeShape : ShapePreservingTreeCopy evidence.origin evidence.holes []
          evidence.template rootOutput := by
        rw [facts.templateShape]
        exact copiedShape
      exact evidence.root_copy_reduction_facts_of_shapePreserving graph
        beforeRows afterRows split wholeShape
  | macroCallShape facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      have copiedShape := copyWithMacros_root_macro_call_shapePreserving_of_argumentShapes
        (macroNames rules) copyFuel evidence.origin fresh evidence.holes [] facts.head
        facts.arguments rootOutput final facts.knownMacro facts.headNotHole
        facts.argumentsShape accepted
      have wholeShape : ShapePreservingTreeCopy evidence.origin evidence.holes []
          evidence.template rootOutput := by
        rw [facts.templateShape]
        exact copiedShape
      exact evidence.root_copy_reduction_facts_of_shapePreserving graph
        beforeRows afterRows split wholeShape
  | defaultMatch facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      have copiedShape := copyWithMacros_default_match_shapePreserving
        (macroNames rules) copyFuel evidence.origin fresh final evidence.holes [] facts.head
        facts.scrutinee facts.matchBody rootOutput facts.matchForm facts.notMacro facts.notHole
        facts.scrutineeShapeAll facts.bodyShapeAll accepted
      have wholeShape : ShapePreservingTreeCopy evidence.origin evidence.holes []
          evidence.template rootOutput := by
        rw [facts.templateShape]
        exact copiedShape
      exact evidence.root_copy_reduction_facts_of_shapePreserving graph
        beforeRows afterRows split wholeShape
  | singleCaseMatch facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      obtain ⟨copiedScrutinee, _afterScrutinee, copiedCases,
          _scrutineeAccepted, _casesAccepted, outputShape⟩ :=
        MacroTermination.copyWithMacros_match_tree_default_parts (macroNames rules) copyFuel
          evidence.origin fresh final evidence.holes [] facts.head facts.scrutinee
          facts.caseRow rootOutput facts.matchForm facts.notMacro facts.notHole accepted
      constructor
      · intro outputHead outputEq
        have impossible : Tree.list (.atom facts.head :: copiedScrutinee :: copiedCases) =
            Tree.atom outputHead := outputShape.symm.trans outputEq
        cases impossible
      · exact evidence.match_single_case_output_frontier_subbag_at_split graph facts.head
          facts.scrutinee facts.caseRow facts.templateShape facts.matchForm facts.notMacro
          facts.notHole facts.scrutineeShapeAll facts.caseSafe facts.generatedNamesAvoid
          beforeRows afterRows split facts.parsed
  | defaultMatchCases facts =>
      have accepted := evidence.copied
      rw [facts.templateShape] at accepted
      have copiedShape := copyWithMacros_match_default_cases_shapePreserving
        (macroNames rules) copyFuel evidence.origin fresh final evidence.holes [] facts.head
        facts.scrutineeItems facts.firstCase facts.secondCase facts.tail rootOutput
        facts.matchForm facts.notMacro facts.notHole facts.scrutineeShapeAll facts.casesSafe
        accepted
      exact evidence.root_copy_reduction_facts_of_shapePreserving graph
        beforeRows afterRows split (by
          rw [facts.templateShape]
          exact copiedShape)

/-- Arbitrary runtime `CStep`s induce ranked frontier blocks when each
    selected root supplies one of the supported, explicitly stated copy
    certificates. -/
theorem CStep.frontier_block_of_root_copy_routes
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (routes : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      RootCopyBlockRoute selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_root_copy_reduction_facts graph
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  obtain ⟨split, firstMatch⟩ := splitAndFirst
  have route := routes evidenceNonempty selected beforeRows afterRows ⟨split, firstMatch⟩
  exact RootCopyBlockRoute.toRootCopyReductionFacts graph generatedAvoid route
    beforeRows afterRows split

/-- A `CStep` obtains the same frontier block when each selected template has
    one of the four syntax-aware certificates, without callers constructing
    the lower-level route constructors themselves. -/
theorem CStep.frontier_block_of_dispatch_copy_certificates
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (certificates : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      RootCopyDispatchCertificate selected) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_root_copy_routes graph generatedAvoid
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  exact RootCopyDispatchCertificate.toRootCopyBlockRoute
    (certificates evidenceNonempty selected beforeRows afterRows splitAndFirst)

/-- Any successful root copy whose direct children satisfy the recursive
    syntax-safety predicate is assigned one of the four block-route families.
    Atom roots and all list-copy branches are covered by the dispatcher. -/
theorem RootExpansionEvidence.copy_route_of_checked_syntax
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    (childrenSafe : ∀ child, child ∈ (match evidence.template with
      | .atom _ => []
      | .list items => items) →
      OrdinaryOrLambdaRankSafeTree rules evidence.holes child) :
    RootCopyBlockRoute evidence := by
  exact (RootCopyDispatchCertificate.of_checkedRootSyntax graph evidence
    evidence.template rfl childrenSafe).toRootCopyBlockRoute

/-- A runtime step has a ranked frontier block when every selected rule
    expansion carries the local syntax-safety fields consumed by the
    exhaustive root dispatcher. -/
theorem CStep.frontier_block_of_checked_root_syntax
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (program : CheckedMacroProgram rules)
    (syntaxSafety : ∀ {rootInput rootOutput : Tree}
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      CheckedRootSyntaxSafety selected) :
    FrontierExpansionBlock program.graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_root_copy_routes program.graph
    program.generatedBinderNamesAvoidRules
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  exact selected.copy_route_of_checked_syntax program.graph
    (syntaxSafety selected).childrenSafe

/-- When recursive syntax safety is certified once for every rule template,
    every selected root of an arbitrary runtime step receives a four-family
    dispatch certificate automatically. -/
theorem CStep.frontier_block_of_root_syntax_checked_program
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target)
    (program : RootSyntaxCheckedMacroProgram rules) :
    FrontierExpansionBlock program.toCheckedMacroProgram.graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  have generatedAvoid : GeneratedBinderNamesAvoidRules rules :=
    generatedBinderNamesAvoidRules_of_sourceRulesValid rules program.sourceRulesValid
  apply step.frontier_block_of_dispatch_copy_certificates program.graph generatedAvoid
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  exact RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
    (selected.rankSafe_of_rootSyntaxCheckedProgram program)

/-- Ordinary recursive-copy syntax with nested literal macro calls is a
    directly usable sufficient condition for every selected root of a CStep. -/
theorem CStep.frontier_block_of_ordinaryOrMacro_copy_safe_templates
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (safe : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      OrdinaryOrMacroCopySafeTree (macroNames rules) selected.holes selected.template) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_dispatch_copy_certificates graph generatedAvoid
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  exact RootCopyDispatchCertificate.of_ordinaryOrMacroSafe
    (safe evidenceNonempty selected beforeRows afterRows splitAndFirst)

/-- Recursive rank-safe templates, including parameterized lambdas, lets, and
    rank-safe match rows, directly supply the generic-rank dispatch family. -/
theorem CStep.frontier_block_of_ordinaryOrLambda_rank_safe_templates
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (safe : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      OrdinaryOrLambdaRankSafeTree rules selected.holes selected.template) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_dispatch_copy_certificates graph generatedAvoid
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  exact RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
    (safe evidenceNonempty selected beforeRows afterRows splitAndFirst)

theorem CStep.rank_profile_decreases_of_ordinaryOrLambda_rank_safe_templates
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (safe : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      OrdinaryOrLambdaRankSafeTree rules selected.holes selected.template) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  exact (step.frontier_block_of_ordinaryOrLambda_rank_safe_templates
    graph generatedAvoid safe).toRankFrontierBlock graph.ranksAccepted |>.profile_decreases

/-- The root-route bridge gives strict rank descent for every step of the
    actual C expansion relation. -/
theorem CStep.rank_profile_decreases_of_root_copy_routes
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (routes : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      RootCopyBlockRoute selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  exact (step.frontier_block_of_root_copy_routes graph generatedAvoid routes)
    |>.toRankFrontierBlock graph.ranksAccepted |>.profile_decreases

/-- Rank descent can be invoked directly with the four-family dispatcher
    certificates and their syntax-specific safety premises. -/
theorem CStep.rank_profile_decreases_of_dispatch_certificates
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (certificates : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      RootCopyDispatchCertificate selected) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  exact step.rank_profile_decreases_of_root_copy_routes graph generatedAvoid
    (fun evidenceNonempty selected beforeRows afterRows splitAndFirst =>
      RootCopyDispatchCertificate.toRootCopyBlockRoute
        (certificates evidenceNonempty selected beforeRows afterRows splitAndFirst))

/-- A checked program has no infinite runtime chain when every selected root
    can be discharged by one of the supported copy-proof routes. -/
theorem CheckedMacroProgram.no_infinite_chain_of_root_copy_routes
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (routes : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      RootCopyBlockRoute selected) :
    False := by
  exact CStep.no_infinite_chain_of_frontierExpansionBlock
    rules program.graph.edges program.graph.ranks program.graph.ranksAccepted
    chain steps (fun state => callsFrontier rules state.tree)
    (by
      intro source target step
      exact step.frontier_block_of_root_copy_routes program.graph
        program.generatedBinderNamesAvoidRules (routes step))

/-- The four-family dispatcher certificate is sufficient to connect the
    actual-step rank argument to the checked-program no-infinite-chain result.
    All remaining assumptions are visible in the certificate callback. -/
theorem CheckedMacroProgram.no_infinite_chain_of_dispatch_certificates
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (certificates : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      RootCopyDispatchCertificate selected) :
    False := by
  exact program.no_infinite_chain_of_root_copy_routes chain steps
    (fun {source target} step {rootInput rootOutput} evidenceNonempty selected beforeRows afterRows
        splitAndFirst =>
      RootCopyDispatchCertificate.toRootCopyBlockRoute
        (certificates step evidenceNonempty selected beforeRows afterRows splitAndFirst))

/-- A source-validated, rank-checked program has no infinite runtime chain
    when each selected root's recursive children satisfy the explicit syntax
    safety invariant consumed by the exhaustive root dispatcher. -/
theorem CheckedMacroProgram.no_infinite_chain_of_checked_root_syntax
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (syntaxSafety : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      CheckedRootSyntaxSafety selected) :
    False := by
  apply program.no_infinite_chain_of_dispatch_certificates chain steps
  intro source target step rootInput rootOutput evidenceNonempty selected beforeRows afterRows
    splitAndFirst
  exact RootCopyDispatchCertificate.of_checkedRootSyntax program.graph selected
    selected.template rfl (syntaxSafety step selected).childrenSafe

/-- The program-level rule-template certificate supplies the root dispatcher
    premise for every step in an execution chain, yielding termination without
    a per-step certificate callback. -/
theorem RootSyntaxCheckedMacroProgram.no_infinite_chain
    {rules : List (Nat × Tree)} (program : RootSyntaxCheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1))) :
    False := by
  apply program.toCheckedMacroProgram.no_infinite_chain_of_dispatch_certificates chain steps
  intro source target step rootInput rootOutput evidenceNonempty selected beforeRows afterRows
    splitAndFirst
  exact RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
    (selected.rankSafe_of_rootSyntaxCheckedProgram program)

/-- Rank-safe recursive templates, including rank-safe pattern-match rows,
    provide a direct end-to-end termination argument for checked programs. -/
theorem CheckedMacroProgram.no_infinite_chain_of_ordinaryOrLambda_rank_safe_templates
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (safe : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      OrdinaryOrLambdaRankSafeTree rules selected.holes selected.template) :
    False := by
  apply program.no_infinite_chain_of_dispatch_certificates chain steps
  intro source target step rootInput rootOutput evidenceNonempty selected beforeRows afterRows
    splitAndFirst
  exact RootCopyDispatchCertificate.of_ordinaryOrLambdaRankSafe
    (safe step evidenceNonempty selected beforeRows afterRows splitAndFirst)

/-- The copy-shape invariant gives an explicit strict rank-profile decrease
    for every arbitrary runtime `CStep`. -/
theorem CStep.rank_profile_decreases_of_root_copy_shape
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (copyShape : ∀ {rootInput rootOutput : Tree}
      (evidence : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      ShapePreservingTreeCopy evidence.origin evidence.holes []
        evidence.template rootOutput) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  apply step.rank_profile_decreases_of_root_copy_reduction_facts graph
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  obtain ⟨split, _firstMatch⟩ := splitAndFirst
  exact selected.root_copy_reduction_facts_of_shapePreserving graph
    beforeRows afterRows split (copyShape selected)

/-- The binder aware rank relevant certificate is enough to prove rank
    decrease for an arbitrary runtime step, without requiring positional
    shape preservation as an intermediate result. -/
theorem CStep.rank_profile_decreases_of_root_copy_rankRelevant
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (generatedAvoid : GeneratedBinderNamesAvoidRules rules)
    (copyFacts : ∀ {rootInput rootOutput : Tree}
      (evidence : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
        evidence.holes evidence.template) :
    RankLex
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules target.tree))
      (rankProfile (rankListBound graph.ranks) graph.ranks
        (callsFrontier rules source.tree)) := by
  apply step.rank_profile_decreases_of_root_copy_reduction_facts graph
  intro rootInput rootOutput evidenceNonempty selected beforeRows afterRows splitAndFirst
  obtain ⟨split, _firstMatch⟩ := splitAndFirst
  exact selected.root_copy_reduction_facts_of_rankRelevant graph generatedAvoid
    beforeRows afterRows split (copyFacts selected)

/-- A per-root copy-shape invariant instantiates the arbitrary `CStep` rank
    theorem and rules out infinite executions of a checked program. -/
theorem CheckedMacroProgram.no_infinite_chain_of_root_copy_shapes
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (copyShape : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidence : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      ShapePreservingTreeCopy evidence.origin evidence.holes []
        evidence.template rootOutput) :
    False := by
  exact program.no_infinite_chain_of_root_copy_reduction_facts chain steps
    (by
      intro source target step rootInput rootOutput evidenceNonempty selected
        beforeRows afterRows splitAndFirst
      obtain ⟨split, _firstMatch⟩ := splitAndFirst
      exact selected.root_copy_reduction_facts_of_shapePreserving program.graph
        beforeRows afterRows split (copyShape step selected))

/-- A checked program has no infinite runtime chain once every selected
    template supplies the binder aware rank relevant copy certificate. -/
theorem CheckedMacroProgram.no_infinite_chain_of_root_copy_rankRelevant
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (copyFacts : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidence : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh),
      CopyRankRelevantAtAllFuels (macroNames rules) evidence.origin
        evidence.holes evidence.template) :
    False := by
  exact program.no_infinite_chain_of_root_copy_reduction_facts chain steps
    (by
      intro source target step rootInput rootOutput evidenceNonempty selected
        beforeRows afterRows splitAndFirst
      obtain ⟨split, _firstMatch⟩ := splitAndFirst
      exact selected.root_copy_reduction_facts_of_rankRelevant program.graph
        program.generatedBinderNamesAvoidRules beforeRows afterRows split
        (copyFacts step selected))

theorem CStep.counterNeutral_liftable_frontier_block
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (conditions : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (context : ExpansionContext rootInput rootOutput source.tree target.tree),
      ExpansionContextFrontierLiftable rules graph context ∧
      ∀ (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows afterRows : List (Nat × Tree)),
        rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows →
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true) →
        CounterNeutralTree (macroNames rules) selected.template ∧
        parameters selected.rule =
          some (selected.holes.map Prod.fst, selected.template)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  have sourceFuelEq : source.fuel = target.fuel + 1 := by
    rcases step with ⟨expanded, finalFresh, fuelEq, _progressed, _targetEq⟩
    exact fuelEq
  obtain ⟨rootInput, rootOutput, evidenceNonemptyAtSource, context⟩ :=
    CStep.expansionContext rules step
  have evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
      source.fresh rootInput rootOutput target.fresh) := by
    rcases evidenceNonemptyAtSource with ⟨sourceEvidence⟩
    exact ⟨sourceFuelEq ▸ sourceEvidence⟩
  let evidence := Classical.choice evidenceNonempty
  obtain ⟨liftable, safetyForPrefix⟩ := conditions evidenceNonempty context
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    evidence.first_match_prefix
  obtain ⟨templateSafe, parsed⟩ :=
    safetyForPrefix selected beforeRows afterRows split firstMatch
  obtain ⟨dependencies, dependencyAccepted, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows selected.origin
      selected.rule (selected.holes.map Prod.fst) selected.template split parsed
  have outputEq := selected.checked_counterNeutral_output_frontier_eq_dependencies
    graph templateSafe parsed dependencyAccepted
  have outputCovered : ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
    rw [outputEq, childrenEq]
    exact ListSubbag.append_right dependencies
      (rootLiteralAtomTargets rules (selected.holes.map Prod.fst) selected.template)
  have rootBlock := selected.root_frontier_block_of_output_subbag graph beforeRows
    afterRows split firstMatch outputCovered
  exact liftable.frontierExpansionBlock_lift rootBlock

/-- For counter-neutral selected templates, the checked copy itself supplies
    both obligations that were previously passed to the general step bridge:
    shape preservation makes the surrounding context liftable, and checked
    static-call extraction bounds the copied root frontier by the selected
    rule's ranked children. -/
theorem CStep.frontier_block_of_neutral_root_templates
    {rules : List (Nat × Tree)} {source target : ExpansionState}
    (step : CStep rules source target) (graph : CheckedMacroGraph rules)
    (templateSafe : ∀ {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      CounterNeutralTree (macroNames rules) selected.template) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules source.tree) (callsFrontier rules target.tree) := by
  apply step.frontier_block_of_liftable_root_conditions graph
  intro rootInput rootOutput evidenceNonempty context
  let rootEvidence := Classical.choice evidenceNonempty
  obtain ⟨beforeRows, afterRows, selected, split, firstMatch⟩ :=
    rootEvidence.first_match_prefix
  have selectedSafe := templateSafe evidenceNonempty selected beforeRows afterRows
    ⟨split, firstMatch⟩
  have parsed := selected.parameters_from_match
  have copies := copyWithMacros_counterNeutralTree_copies_any_fuel
    (macroNames rules) selected.template selectedSafe (target.fuel + 1)
    selected.origin source.fresh selected.holes [] rootOutput target.fresh
    (by simpa [copyWithMacros] using selected.copied)
  have shapeCopies := copies.toShapePreserving
  have atomTemplate : ∀ outputHead, rootOutput = .atom outputHead →
      ∃ templateHead, selected.template = .atom templateHead := by
    intro outputHead outputEq
    exact shapeCopies.source_atom_of_atom_output outputEq
  have liftable : ExpansionContextFrontierLiftable rules graph context :=
    ExpansionContextFrontierLiftable.of_checked_context selected context
      beforeRows afterRows split firstMatch parsed atomTemplate
  have ⟨dependencies, dependencyAccepted, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows selected.origin
      selected.rule (selected.holes.map Prod.fst) selected.template split parsed
  have outputEq := selected.checked_counterNeutral_output_frontier_eq_dependencies
    graph selectedSafe parsed dependencyAccepted
  have outputCoveredForPrefix :
      ∀ (selected' : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
        (beforeRows' afterRows' : List (Nat × Tree)),
        (rules = beforeRows' ++ (selected'.origin, selected'.rule) :: afterRows' ∧
          (∀ prior, prior ∈ beforeRows' →
            (matchRule prior.2 rootInput).isNone = true)) →
        ListSubbag (callsFrontier rules rootOutput)
          (staticChildren graph.edges beforeRows'.length) := by
    intro selected' beforeRows' afterRows' splitAndFirst
    obtain ⟨split', firstMatch'⟩ := splitAndFirst
    have selectedSafe' := templateSafe evidenceNonempty selected' beforeRows' afterRows'
      ⟨split', firstMatch'⟩
    have parsed' := selected'.parameters_from_match
    obtain ⟨dependencies', dependencyAccepted', childrenEq'⟩ :=
      graph.rule_staticChildren_at_split beforeRows' afterRows' selected'.origin
        selected'.rule (selected'.holes.map Prod.fst) selected'.template split' parsed'
    have outputEq' := selected'.checked_counterNeutral_output_frontier_eq_dependencies
      graph selectedSafe' parsed' dependencyAccepted'
    rw [outputEq', childrenEq']
    exact ListSubbag.append_right dependencies'
      (rootLiteralAtomTargets rules (selected'.holes.map Prod.fst) selected'.template)
  exact ⟨liftable, outputCoveredForPrefix⟩

/-- A rank-checked program has no infinite C-step chain once every selected
    rule template is shown counter-neutral. The remaining source-validation
    task is isolated to that local template-safety premise. -/
theorem CheckedMacroProgram.no_infinite_chain_of_neutral_root_templates
    {rules : List (Nat × Tree)} (program : CheckedMacroProgram rules)
    (chain : Nat → ExpansionState)
    (steps : ∀ index, CStep rules (chain index) (chain (index + 1)))
    (templateSafe : ∀ {source target : ExpansionState}
      (step : CStep rules source target)
      {rootInput rootOutput : Tree}
      (evidenceNonempty : Nonempty (RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh))
      (selected : RootExpansionEvidence rules (target.fuel + 1)
        source.fresh rootInput rootOutput target.fresh)
      (beforeRows afterRows : List (Nat × Tree)),
      (rules = beforeRows ++ (selected.origin, selected.rule) :: afterRows ∧
        (∀ prior, prior ∈ beforeRows →
          (matchRule prior.2 rootInput).isNone = true)) →
      CounterNeutralTree (macroNames rules) selected.template) :
    False := by
  exact CStep.no_infinite_chain_of_frontierExpansionBlock
    rules program.graph.edges program.graph.ranks program.graph.ranksAccepted
    chain steps (fun state => callsFrontier rules state.tree)
    (by
      intro source target step
      exact step.frontier_block_of_neutral_root_templates program.graph
        (templateSafe step))

theorem RootExpansionEvidence.counterNeutral_context_frontier_block
    {rules : List (Nat × Tree)} (graph : CheckedMacroGraph rules)
    {copyFuel fresh final : Nat} {rootInput rootOutput : Tree}
    (evidence : RootExpansionEvidence rules (copyFuel + 1) fresh
      rootInput rootOutput final)
    {sourceTree targetTree : Tree}
    (context : ExpansionContext rootInput rootOutput sourceTree targetTree)
    (stable : ExpansionContextFrontierStable rules context)
    (beforeRows afterRows : List (Nat × Tree))
    (split : rules = beforeRows ++ (evidence.origin, evidence.rule) :: afterRows)
    (firstMatch : ∀ prior, prior ∈ beforeRows →
      (matchRule prior.2 rootInput).isNone = true)
    (templateSafe : CounterNeutralTree (macroNames rules) evidence.template)
    (parsed : parameters evidence.rule =
      some (evidence.holes.map Prod.fst, evidence.template)) :
    FrontierExpansionBlock graph.edges
      (callsFrontier rules sourceTree) (callsFrontier rules targetTree) := by
  obtain ⟨dependencies, dependencyAccepted, childrenEq⟩ :=
    graph.rule_staticChildren_at_split beforeRows afterRows evidence.origin evidence.rule
      (evidence.holes.map Prod.fst) evidence.template split parsed
  have outputEq := evidence.checked_counterNeutral_output_frontier_eq_dependencies
    graph templateSafe parsed dependencyAccepted
  have outputCovered : ListSubbag (callsFrontier rules rootOutput)
      (staticChildren graph.edges beforeRows.length) := by
    rw [outputEq, childrenEq]
    exact ListSubbag.append_right dependencies
      (rootLiteralAtomTargets rules (evidence.holes.map Prod.fst) evidence.template)
  exact evidence.context_frontier_block_of_output_subbag graph context stable
    beforeRows afterRows split firstMatch outputCovered

/-- Lift a focused block through one list node when the node's own call
    candidates stay unchanged. This covers the direct selected-child case;
    recursive contexts can compose it with `FrontierExpansionBlock.with_context`. -/
theorem list_item_frontierExpansionBlock_of_stable_rootCandidates
    {edges : List Edge} (rules : List (Nat × Tree))
    (before after : List Tree) (input output : Tree)
    (rootCandidatesStable :
      callsRootCandidates rules [] (before ++ input :: after) =
        callsRootCandidates rules [] (before ++ output :: after))
    (innerBlock : FrontierExpansionBlock edges
      (callsFrontier rules input) (callsFrontier rules output)) :
    FrontierExpansionBlock edges
      (callsFrontier rules (.list (before ++ input :: after)))
      (callsFrontier rules (.list (before ++ output :: after))) := by
  let sourceItems := before ++ input :: after
  let targetItems := before ++ output :: after
  let scanFuel := 2 * (treeListNodeCount sourceItems + treeListNodeCount targetItems) + 1
  have sourceEnough : 2 * treeListNodeCount sourceItems < scanFuel := by
    dsimp [scanFuel]
    omega
  have targetEnough : 2 * treeListNodeCount targetItems < scanFuel := by
    dsimp [scanFuel]
    omega
  obtain ⟨sourcePre, sourceFocus, sourceSuffix, sourcePreAccepted,
      sourceFocusAccepted, sourceSuffixAccepted, sourceWholeAccepted⟩ :=
    callsMany_three_segment scanFuel rules [] before input after (by
      simpa [sourceItems] using sourceEnough)
  obtain ⟨targetPre, targetFocus, targetSuffix, targetPreAccepted,
      targetFocusAccepted, targetSuffixAccepted, targetWholeAccepted⟩ :=
    callsMany_three_segment scanFuel rules [] before output after (by
      simpa [targetItems] using targetEnough)
  have preEq : sourcePre = targetPre :=
    (calls_targets_unique scanFuel).2 scanFuel rules [] before sourcePre targetPre
      sourcePreAccepted targetPreAccepted
  have suffixEq : sourceSuffix = targetSuffix :=
    (calls_targets_unique scanFuel).2 scanFuel rules [] after sourceSuffix targetSuffix
      sourceSuffixAccepted targetSuffixAccepted
  subst targetPre
  subst targetSuffix
  have inputMember : input ∈ sourceItems := by
    change input ∈ before ++ input :: after
    exact List.mem_append_of_mem_right before (by simp)
  have outputMember : output ∈ targetItems := by
    change output ∈ before ++ output :: after
    exact List.mem_append_of_mem_right before (by simp)
  have sourceFocusCanonical :
      sourceFocus = callsFrontier rules input :=
    Option.some.inj (sourceFocusAccepted.symm.trans
      (callsMany_singleton_eq_callsFrontier scanFuel rules input (by
        have bound := treeNodeCount_le_treeListNodeCount_of_mem inputMember
        dsimp [scanFuel]
        omega)))
  have targetFocusCanonical :
      targetFocus = callsFrontier rules output :=
    Option.some.inj (targetFocusAccepted.symm.trans
      (callsMany_singleton_eq_callsFrontier scanFuel rules output (by
        have bound := treeNodeCount_le_treeListNodeCount_of_mem outputMember
        dsimp [scanFuel]
        omega)))
  have sourceNestedAccepted : callsMany scanFuel rules [] sourceItems =
      some (sourcePre ++ callsFrontier rules input ++ sourceSuffix) := by
    simpa [sourceFocusCanonical] using sourceWholeAccepted
  have targetNestedAccepted : callsMany scanFuel rules [] targetItems =
      some (sourcePre ++ callsFrontier rules output ++ sourceSuffix) := by
    simpa [targetFocusCanonical] using targetWholeAccepted
  have sourceCanonical := callsFrontier_list_of_callsMany scanFuel rules sourceItems
    (sourcePre ++ callsFrontier rules input ++ sourceSuffix) sourceNestedAccepted
  have targetCanonical := callsFrontier_list_of_callsMany scanFuel rules targetItems
    (sourcePre ++ callsFrontier rules output ++ sourceSuffix) targetNestedAccepted
  rw [sourceCanonical, targetCanonical, ← rootCandidatesStable]
  simpa [List.append_assoc] using
    (innerBlock.with_context sourcePre sourceSuffix).with_context
      (callsRootCandidates rules [] sourceItems) []

/- The list context changes one selected segment, while preserveHead keeps
   the candidate calls contributed by that head as a common prefix. -/
theorem ExpansionListContext.callsMany_decomposition
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (fuel : Nat) (rules : List (Nat × Tree)) (holes : List String)
    (inputEnough : 2 * treeListNodeCount inputs < fuel)
    (outputEnough : 2 * treeListNodeCount outputs < fuel) :
    ∃ pre suffix inputFocus outputFocus,
      callsMany fuel rules holes inputs = some (pre ++ inputFocus ++ suffix) ∧
      callsMany fuel rules holes outputs = some (pre ++ outputFocus ++ suffix) := by
  refine ExpansionListContext.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ inputs outputs _ => ∀ fuel rules holes,
      2 * treeListNodeCount inputs < fuel →
      2 * treeListNodeCount outputs < fuel →
      ∃ pre suffix inputFocus outputFocus,
        callsMany fuel rules holes inputs = some (pre ++ inputFocus ++ suffix) ∧
        callsMany fuel rules holes outputs = some (pre ++ outputFocus ++ suffix))
    ?_ ?_ ?_ ?_ context fuel rules holes inputEnough outputEnough
  · intro _ _
    exact True.intro
  · intro _ _ _ _ _ _
    exact True.intro
  · intro before after _ _ input output _ _
    intro fuel rules holes inputEnough outputEnough
    obtain ⟨preIn, focusIn, suffixIn, beforeAcceptedIn, _, suffixAcceptedIn,
        inputAccepted⟩ :=
      callsMany_three_segment fuel rules holes before input after inputEnough
    obtain ⟨preOut, focusOut, suffixOut, beforeAcceptedOut, _, suffixAcceptedOut,
        outputAccepted⟩ :=
      callsMany_three_segment fuel rules holes before output after outputEnough
    have preEq : preIn = preOut := by
      exact (calls_targets_unique fuel).2 fuel rules holes before
        preIn preOut beforeAcceptedIn beforeAcceptedOut
    have suffixEq : suffixIn = suffixOut := by
      exact (calls_targets_unique fuel).2 fuel rules holes after
        suffixIn suffixOut suffixAcceptedIn suffixAcceptedOut
    subst preOut
    subst suffixOut
    exact ⟨preIn, suffixIn, focusIn, focusOut, inputAccepted, outputAccepted⟩
  · intro head rootInput rootOutput inputs outputs _rest restIH
    intro fuel rules holes inputEnough outputEnough
    have inputTailEnough : 2 * treeListNodeCount inputs < fuel := by
      have tailSmaller := treeListNodeCount_cons_tail_decreases head inputs
      change 2 * treeListNodeCount (head :: inputs) < fuel at inputEnough
      omega
    have outputTailEnough : 2 * treeListNodeCount outputs < fuel := by
      have tailSmaller := treeListNodeCount_cons_tail_decreases head outputs
      change 2 * treeListNodeCount (head :: outputs) < fuel at outputEnough
      omega
    obtain ⟨pre, suffix, inputFocus, outputFocus, inputTailAccepted,
        outputTailAccepted⟩ := restIH fuel rules holes inputTailEnough outputTailEnough
    obtain ⟨headIn, tailIn, headAcceptedIn, tailAcceptedIn, inputWholeAccepted⟩ :=
      callsMany_append_sufficient fuel rules holes [head] inputs inputEnough
    obtain ⟨headOut, tailOut, headAcceptedOut, tailAcceptedOut, outputWholeAccepted⟩ :=
      callsMany_append_sufficient fuel rules holes [head] outputs outputEnough
    have headEq : headIn = headOut := by
      exact (calls_targets_unique fuel).2 fuel rules holes [head]
        headIn headOut headAcceptedIn headAcceptedOut
    have tailInEq : tailIn = pre ++ inputFocus ++ suffix :=
      Option.some.inj (tailAcceptedIn.symm.trans inputTailAccepted)
    have tailOutEq : tailOut = pre ++ outputFocus ++ suffix :=
      Option.some.inj (tailAcceptedOut.symm.trans outputTailAccepted)
    subst headOut
    subst tailIn
    subst tailOut
    have inputWholeAccepted' : callsMany fuel rules holes (head :: inputs) =
        some (headIn ++ pre ++ inputFocus ++ suffix) := by
      simpa [List.append_assoc] using inputWholeAccepted
    have outputWholeAccepted' : callsMany fuel rules holes (head :: outputs) =
        some (headIn ++ pre ++ outputFocus ++ suffix) := by
      simpa [List.append_assoc] using outputWholeAccepted
    exact ⟨headIn ++ pre, suffix, inputFocus, outputFocus,
      inputWholeAccepted', outputWholeAccepted'⟩

/- A static call rooted at the context's selected subtree contributes its
   complete candidate block inside the changed segment. This preserves the
   occurrence boundary needed to replace that block in a frontier proof. -/
theorem ExpansionListContext.staticCall_block_in_changed_segment
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (fuel : Nat) (rules : List (Nat × Tree)) (holes : List String)
    (target : Nat) (staticCall : StaticCall rules holes rootInput target)
    (inputEnough : 2 * treeListNodeCount inputs < fuel)
    (outputEnough : 2 * treeListNodeCount outputs < fuel) :
    ∃ pre suffix inputFocus outputFocus block blockBefore blockAfter,
      callsMany fuel rules holes inputs = some (pre ++ inputFocus ++ suffix) ∧
      callsMany fuel rules holes outputs = some (pre ++ outputFocus ++ suffix) ∧
      inputFocus = blockBefore ++ block ++ blockAfter ∧ target ∈ block := by
  refine ExpansionListContext.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun rootInput _ inputs outputs _ => ∀ fuel rules holes target,
      StaticCall rules holes rootInput target →
      2 * treeListNodeCount inputs < fuel →
      2 * treeListNodeCount outputs < fuel →
      ∃ pre suffix inputFocus outputFocus block blockBefore blockAfter,
        callsMany fuel rules holes inputs = some (pre ++ inputFocus ++ suffix) ∧
        callsMany fuel rules holes outputs = some (pre ++ outputFocus ++ suffix) ∧
        inputFocus = blockBefore ++ block ++ blockAfter ∧ target ∈ block)
    ?_ ?_ ?_ ?_ context fuel rules holes target staticCall inputEnough outputEnough
  · intro _ _
    exact True.intro
  · intro _ _ _ _ _ _
    exact True.intro
  · intro before after rootInput rootOutput input output inner _
    intro fuel rules holes target staticCall inputEnough outputEnough
    obtain ⟨preIn, focusIn, suffixIn, beforeAcceptedIn, _focusAcceptedIn,
        suffixAcceptedIn, inputAccepted⟩ :=
      callsMany_three_segment fuel rules holes before input after inputEnough
    obtain ⟨preOut, focusOut, suffixOut, beforeAcceptedOut, _focusAcceptedOut,
        suffixAcceptedOut, outputAccepted⟩ :=
      callsMany_three_segment fuel rules holes before output after outputEnough
    have preEq : preIn = preOut :=
      (calls_targets_unique fuel).2 fuel rules holes before preIn preOut
        beforeAcceptedIn beforeAcceptedOut
    have suffixEq : suffixIn = suffixOut :=
      (calls_targets_unique fuel).2 fuel rules holes after suffixIn suffixOut
        suffixAcceptedIn suffixAcceptedOut
    have inputMember : input ∈ before ++ input :: after :=
      List.mem_append_of_mem_right before (by simp)
    have selectedBound := treeNodeCount_le_treeListNodeCount_of_mem inputMember
    have treeEnough : 2 * treeNodeCount input < fuel := by omega
    cases fuel with
    | zero => omega
    | succ callFuel =>
        have callEnough : 2 * treeNodeCount input ≤ callFuel := by omega
        obtain ⟨callTargets, callAccepted⟩ :=
          (calls_sufficient_fuel callFuel).1 rules holes input callEnough
        have focusAsCall : calls callFuel rules holes input = some focusIn := by
          simpa [callsMany_singleton_succ] using _focusAcceptedIn
        have sameTargets : callTargets = focusIn :=
          (calls_targets_unique callFuel).1 callFuel rules holes input
            callTargets focusIn callAccepted focusAsCall
        subst callTargets
        have sourceCall : StaticCall rules holes input target :=
          inner.root_subtree.liftStaticCall staticCall
        obtain ⟨block, blockBefore, blockAfter, blockProof, blockShape⟩ :=
          sourceCall.candidateBlock_occurs callFuel focusIn callAccepted
        subst preOut
        subst suffixOut
        exact ⟨preIn, suffixIn, focusIn, focusOut, block, blockBefore, blockAfter,
          inputAccepted, outputAccepted, blockShape, blockProof.target_mem⟩
  · intro head rootInput rootOutput inputs outputs _rest restIH
    intro fuel rules holes target staticCall inputEnough outputEnough
    have inputTailEnough : 2 * treeListNodeCount inputs < fuel := by
      have tailSmaller := treeListNodeCount_cons_tail_decreases head inputs
      change 2 * treeListNodeCount (head :: inputs) < fuel at inputEnough
      omega
    have outputTailEnough : 2 * treeListNodeCount outputs < fuel := by
      have tailSmaller := treeListNodeCount_cons_tail_decreases head outputs
      change 2 * treeListNodeCount (head :: outputs) < fuel at outputEnough
      omega
    obtain ⟨pre, suffix, inputFocus, outputFocus, block, blockBefore, blockAfter,
        inputTailAccepted, outputTailAccepted, blockShape, targetMember⟩ :=
      restIH fuel rules holes target staticCall inputTailEnough outputTailEnough
    obtain ⟨headIn, tailIn, headAcceptedIn, tailAcceptedIn, inputWholeAccepted⟩ :=
      callsMany_append_sufficient fuel rules holes [head] inputs inputEnough
    obtain ⟨headOut, tailOut, headAcceptedOut, tailAcceptedOut, outputWholeAccepted⟩ :=
      callsMany_append_sufficient fuel rules holes [head] outputs outputEnough
    have headEq : headIn = headOut :=
      (calls_targets_unique fuel).2 fuel rules holes [head] headIn headOut
        headAcceptedIn headAcceptedOut
    have tailInEq : tailIn = pre ++ inputFocus ++ suffix :=
      Option.some.inj (tailAcceptedIn.symm.trans inputTailAccepted)
    have tailOutEq : tailOut = pre ++ outputFocus ++ suffix :=
      Option.some.inj (tailAcceptedOut.symm.trans outputTailAccepted)
    subst headOut
    subst tailIn
    subst tailOut
    have inputWholeAccepted' : callsMany fuel rules holes (head :: inputs) =
        some (headIn ++ pre ++ inputFocus ++ suffix) := by
      simpa [List.append_assoc] using inputWholeAccepted
    have outputWholeAccepted' : callsMany fuel rules holes (head :: outputs) =
        some (headIn ++ pre ++ outputFocus ++ suffix) := by
      simpa [List.append_assoc] using outputWholeAccepted
    exact ⟨headIn ++ pre, suffix, inputFocus, outputFocus, block, blockBefore,
      blockAfter, inputWholeAccepted', outputWholeAccepted', blockShape, targetMember⟩

theorem ExpansionListContext.staticCall_rank_edge_in_changed_segment
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (fuel graphFuel : Nat) (rules : List (Nat × Tree)) (holes : List String)
    (target index owner : Nat) (rule template : Tree) (tail : List (Nat × Tree))
    (dependencies : List Nat) (edges : List Edge) (ranks : List Nat)
    (staticCall : StaticCall rules [] rootInput target)
    (rootInTemplate : TreeSubtree rootInput template)
    (parsed : parameters rule = some (holes, template))
    (dependencyCheck : calls graphFuel rules holes template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true)
    (inputEnough : 2 * treeListNodeCount inputs < fuel)
    (outputEnough : 2 * treeListNodeCount outputs < fuel) :
    ∃ pre suffix inputFocus outputFocus block blockBefore blockAfter,
      callsMany fuel rules [] inputs = some (pre ++ inputFocus ++ suffix) ∧
      callsMany fuel rules [] outputs = some (pre ++ outputFocus ++ suffix) ∧
      inputFocus = blockBefore ++ block ++ blockAfter ∧ target ∈ block ∧
      (target, index) ∈ edges ∧ rank ranks target < rank ranks index := by
  obtain ⟨pre, suffix, inputFocus, outputFocus, block, blockBefore, blockAfter,
      inputAccepted, outputAccepted, blockShape, targetMember⟩ :=
    context.staticCall_block_in_changed_segment fuel rules [] target staticCall
      inputEnough outputEnough
  have templateCall : StaticCall rules holes template target :=
    (rootInTemplate.liftStaticCall staticCall).weaken_from_empty_holes holes
  have graphEdge := staticCall_template_graphRows_edge graphFuel rules index owner rule tail
    holes template target edges templateCall parsed dependencyCheck graphAccepted
  exact ⟨pre, suffix, inputFocus, outputFocus, block, blockBefore, blockAfter,
    inputAccepted, outputAccepted, blockShape, targetMember, graphEdge,
    checkRanks_decreases ranksAccepted graphEdge⟩

theorem CStep.selected_candidate_rank_edge_in_frontier_context
    (graphFuel : Nat) (rules : List (Nat × Tree))
    {source target : ExpansionState} (step : CStep rules source target)
    (index owner : Nat) (rule template : Tree) (tail : List (Nat × Tree))
    (holes : List String) (dependencies : List Nat) (edges : List Edge)
    (ranks : List Nat) (sourceTemplate : TreeSubtree source.tree template)
    (parsed : parameters rule = some (holes, template))
    (dependencyCheck : calls graphFuel rules holes template = some dependencies)
    (graphAccepted : graphRows graphFuel rules index ((owner, rule) :: tail) = some edges)
    (ranksAccepted : checkRanks edges ranks = true) :
    ∃ candidate scanFuel rootInput rootOutput sourceItems targetItems,
      (candidate, index) ∈ edges ∧ rank ranks candidate < rank ranks index ∧
      ∃ (listContext : ExpansionListContext rootInput rootOutput sourceItems targetItems),
      ∃ pre suffix inputFocus outputFocus block blockBefore blockAfter,
        callsMany scanFuel rules [] sourceItems = some (pre ++ inputFocus ++ suffix) ∧
        callsMany scanFuel rules [] targetItems = some (pre ++ outputFocus ++ suffix) ∧
        inputFocus = blockBefore ++ block ++ blockAfter ∧ candidate ∈ block := by
  obtain ⟨rootInput, rootOutput, candidate, _evidence, context, staticCall⟩ :=
    step.locatedStaticCandidate rules
  have rootInTemplate : TreeSubtree rootInput template :=
    context.root_subtree.trans sourceTemplate
  let scanFuel := 2 * (treeNodeCount source.tree + treeNodeCount target.tree) + 1
  let listContext : ExpansionListContext rootInput rootOutput [source.tree] [target.tree] :=
    .selected [] [] context
  have inputEnough : 2 * treeListNodeCount [source.tree] < scanFuel := by
    change 2 * treeNodeCount source.tree < scanFuel
    simp [scanFuel]
    omega
  have outputEnough : 2 * treeListNodeCount [target.tree] < scanFuel := by
    change 2 * treeNodeCount target.tree < scanFuel
    simp [scanFuel]
    omega
  obtain ⟨pre, suffix, inputFocus, outputFocus, block, blockBefore, blockAfter,
      inputAccepted, outputAccepted, blockShape, targetMember, graphEdge,
      rankDecrease⟩ :=
    listContext.staticCall_rank_edge_in_changed_segment scanFuel graphFuel rules holes candidate
      index owner rule template tail dependencies edges ranks staticCall rootInTemplate
      parsed dependencyCheck graphAccepted ranksAccepted inputEnough outputEnough
  exact ⟨candidate, scanFuel, rootInput, rootOutput, [source.tree], [target.tree],
    graphEdge, rankDecrease, listContext, pre, suffix, inputFocus, outputFocus, block,
    blockBefore, blockAfter, inputAccepted, outputAccepted, blockShape, targetMember⟩

/- A complete selected-call occurrence may contain several alternative rule
   indices and nested argument calls. Once the copy proof has shown that the
   output focus is a subbag of the selected rule's static children, this
   context lemma packages the unchanged siblings and performs the block
   replacement without discarding or reordering them. -/
theorem ExpansionListContext.frontierExpansionBlock_of_focus
    {edges : List Edge}
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (fuel : Nat) (rules : List (Nat × Tree))
    (inputFrontier outputFrontier : List Nat)
    (inputAccepted : callsMany fuel rules [] inputs = some inputFrontier)
    (outputAccepted : callsMany fuel rules [] outputs = some outputFrontier)
    (inputEnough : 2 * treeListNodeCount inputs < fuel)
    (outputEnough : 2 * treeListNodeCount outputs < fuel)
    (parent : Nat) (alternatives children : List Nat)
    (focusShape : ∀ pre suffix inputFocus outputFocus,
      callsMany fuel rules [] inputs = some (pre ++ inputFocus ++ suffix) →
      callsMany fuel rules [] outputs = some (pre ++ outputFocus ++ suffix) →
      inputFocus = parent :: alternatives ∧ outputFocus = children)
    (childrenCovered : ListSubbag children (staticChildren edges parent)) :
    FrontierExpansionBlock edges inputFrontier outputFrontier := by
  obtain ⟨pre, suffix, inputFocus, outputFocus, inputDecomposition,
      outputDecomposition⟩ := context.callsMany_decomposition fuel rules []
      inputEnough outputEnough
  obtain ⟨inputFocusEq, outputFocusEq⟩ := focusShape pre suffix inputFocus outputFocus
    inputDecomposition outputDecomposition
  have inputFrontierShape : inputFrontier = pre ++ parent :: alternatives ++ suffix := by
    have sameAccepted := inputAccepted.symm.trans inputDecomposition
    calc
      inputFrontier = pre ++ inputFocus ++ suffix := Option.some.inj sameAccepted
      _ = pre ++ parent :: alternatives ++ suffix := by rw [inputFocusEq]
  have outputFrontierShape : outputFrontier = pre ++ children ++ suffix := by
    have sameAccepted := outputAccepted.symm.trans outputDecomposition
    calc
      outputFrontier = pre ++ outputFocus ++ suffix := Option.some.inj sameAccepted
      _ = pre ++ children ++ suffix := by rw [outputFocusEq]
  have focusBlock : FrontierExpansionBlock edges inputFocus outputFocus := by
    rw [inputFocusEq, outputFocusEq]
    simpa using (FrontierExpansionBlock.replaceBlock [] alternatives [] parent
      children childrenCovered)
  rw [inputFrontierShape, outputFrontierShape]
  simpa [inputFocusEq, outputFocusEq] using focusBlock.with_context pre suffix

/-- When signature uniqueness reduces the selected input focus to its one
    runtime candidate, the same context decomposition yields the original
    single-candidate `FrontierExpansion` relation. -/
theorem ExpansionListContext.frontierExpansion_of_single_focus
    {edges : List Edge}
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (fuel : Nat) (rules : List (Nat × Tree))
    (inputFrontier outputFrontier : List Nat)
    (inputAccepted : callsMany fuel rules [] inputs = some inputFrontier)
    (outputAccepted : callsMany fuel rules [] outputs = some outputFrontier)
    (inputEnough : 2 * treeListNodeCount inputs < fuel)
    (outputEnough : 2 * treeListNodeCount outputs < fuel)
    (parent : Nat) (children : List Nat)
    (focusShape : ∀ pre suffix inputFocus outputFocus,
      callsMany fuel rules [] inputs = some (pre ++ inputFocus ++ suffix) →
      callsMany fuel rules [] outputs = some (pre ++ outputFocus ++ suffix) →
      inputFocus = [parent] ∧ outputFocus = children)
    (childrenCovered : ListSubbag children (staticChildren edges parent)) :
    FrontierExpansion edges inputFrontier outputFrontier := by
  obtain ⟨pre, suffix, inputFocus, outputFocus, inputDecomposition,
      outputDecomposition⟩ := context.callsMany_decomposition fuel rules []
      inputEnough outputEnough
  obtain ⟨inputFocusEq, outputFocusEq⟩ := focusShape pre suffix inputFocus outputFocus
    inputDecomposition outputDecomposition
  have inputFrontierShape : inputFrontier = pre ++ parent :: suffix := by
    have sameAccepted := inputAccepted.symm.trans inputDecomposition
    calc
      inputFrontier = pre ++ inputFocus ++ suffix := Option.some.inj sameAccepted
      _ = pre ++ parent :: suffix := by simp [inputFocusEq, List.append_assoc]
  have outputFrontierShape : outputFrontier = pre ++ children ++ suffix := by
    have sameAccepted := outputAccepted.symm.trans outputDecomposition
    calc
      outputFrontier = pre ++ outputFocus ++ suffix := Option.some.inj sameAccepted
      _ = pre ++ children ++ suffix := by rw [outputFocusEq]
  rw [inputFrontierShape, outputFrontierShape]
  exact .replace pre suffix parent children childrenCovered

/- A rank-frontier step only needs every resulting call to be below the
   selected parent. It does not require the output occurrences to fit inside
   the finite multiplicity of `staticChildren`; this matters when copying
   duplicates a hole argument. -/
theorem ExpansionListContext.rankFrontierBlockStep_of_focus
    {ranks : List Nat} {bound : Nat}
    {rootInput rootOutput : Tree} {inputs outputs : List Tree}
    (context : ExpansionListContext rootInput rootOutput inputs outputs)
    (fuel : Nat) (rules : List (Nat × Tree))
    (inputFrontier outputFrontier : List Nat)
    (inputAccepted : callsMany fuel rules [] inputs = some inputFrontier)
    (outputAccepted : callsMany fuel rules [] outputs = some outputFrontier)
    (inputEnough : 2 * treeListNodeCount inputs < fuel)
    (outputEnough : 2 * treeListNodeCount outputs < fuel)
    (parent : Nat) (alternatives children : List Nat)
    (focusShape : ∀ pre suffix inputFocus outputFocus,
      callsMany fuel rules [] inputs = some (pre ++ inputFocus ++ suffix) →
      callsMany fuel rules [] outputs = some (pre ++ outputFocus ++ suffix) →
      inputFocus = alternatives ∧ outputFocus = children)
    (parentBound : rank ranks parent ≤ bound)
    (parentMember : parent ∈ alternatives)
    (childrenLower : ∀ child, child ∈ children → rank ranks child < rank ranks parent) :
    RankFrontierBlockStep bound ranks inputFrontier outputFrontier := by
  obtain ⟨pre, suffix, inputFocus, outputFocus, inputDecomposition,
      outputDecomposition⟩ := context.callsMany_decomposition fuel rules []
      inputEnough outputEnough
  obtain ⟨inputFocusEq, outputFocusEq⟩ := focusShape pre suffix inputFocus outputFocus
    inputDecomposition outputDecomposition
  have inputFrontierShape : inputFrontier = pre ++ alternatives ++ suffix := by
    have sameAccepted := inputAccepted.symm.trans inputDecomposition
    calc
      inputFrontier = pre ++ inputFocus ++ suffix := Option.some.inj sameAccepted
      _ = pre ++ alternatives ++ suffix := by rw [inputFocusEq]
  have outputFrontierShape : outputFrontier = pre ++ children ++ suffix := by
    have sameAccepted := outputAccepted.symm.trans outputDecomposition
    calc
      outputFrontier = pre ++ outputFocus ++ suffix := Option.some.inj sameAccepted
      _ = pre ++ children ++ suffix := by rw [outputFocusEq]
  rw [inputFrontierShape, outputFrontierShape]
  exact .replace pre suffix parent alternatives children parentBound parentMember childrenLower

/-- With no graph edges, the strict frontier relation can remove exactly one
   candidate. This distinguishes it from `FrontierExpansionBlock`, which can
   discard the other rule indices for the same syntactic call. -/
theorem FrontierExpansion.emptyEdges_length_drop {before after : List Nat}
    (step : FrontierExpansion [] before after) :
    before.length = after.length + 1 := by
  cases step with
  | replace pre suffix parent children covered =>
      have childrenNil : children = [] := by
        cases children with
        | nil => rfl
        | cons head tail =>
            have member : head ∈ head :: tail := by simp
            have impossible : head ∈ staticChildren [] parent := covered.member member
            simpa [staticChildren] using impossible
      simp [childrenNil, List.length_append]
      omega

private def duplicateFrontierHead : Atom := ⟨"dup-frontier", none, 0⟩
private def duplicateFrontierParameter : Atom := ⟨"x", none, 1⟩
private def duplicateFrontierValue : Atom := ⟨"frontier-value", none, 2⟩

private def duplicateFrontierRule : Tree :=
  .list [.list [.atom duplicateFrontierHead, .atom duplicateFrontierParameter],
    .atom ⟨"left", none, 3⟩, .atom ⟨"right", none, 4⟩,
    .atom duplicateFrontierValue]

private def duplicateFrontierRules : List (Nat × Tree) :=
  [(0, duplicateFrontierRule), (1, duplicateFrontierRule)]

private def duplicateFrontierInput : Tree :=
  .list [.atom duplicateFrontierHead, .atom ⟨"argument", none, 5⟩]

private def duplicateFrontierOutput : Tree :=
  .atom {duplicateFrontierValue with origin := some 0}

/-- The requested single-candidate relation is not valid for arbitrary
   `CStep` and accepted checked graphs: duplicate signatures put both indices
   in the source frontier, while runtime dispatch selects the first rule and
   yields an empty output frontier. `FrontierExpansionBlock` is the relation
   that models this actual transition. -/
theorem duplicate_signature_CStep_not_FrontierExpansion :
    CStep duplicateFrontierRules ⟨5, 0, duplicateFrontierInput⟩
      ⟨4, 0, duplicateFrontierOutput⟩ ∧
    graphRows 5 duplicateFrontierRules 0 duplicateFrontierRules = some [] ∧
    checkRanks [] [] = true ∧
    ¬ FrontierExpansion []
      (MacroTermination.callsFrontier duplicateFrontierRules duplicateFrontierInput)
      (MacroTermination.callsFrontier duplicateFrontierRules duplicateFrontierOutput) := by
  have actualStep : CStep duplicateFrontierRules ⟨5, 0, duplicateFrontierInput⟩
      ⟨4, 0, duplicateFrontierOutput⟩ := by
    apply cStep_of_root_progressed duplicateFrontierRules 4 0 duplicateFrontierInput
      duplicateFrontierOutput 0
    rfl
  have graphValid : graphRows 5 duplicateFrontierRules 0 duplicateFrontierRules = some [] := by
    decide
  have ranksValid : checkRanks [] [] = true := by decide
  have sourceCalls : calls (2 * treeNodeCount duplicateFrontierInput)
      duplicateFrontierRules [] duplicateFrontierInput = some [0, 1] := by
    decide
  have outputCalls : calls (2 * treeNodeCount duplicateFrontierOutput)
      duplicateFrontierRules [] duplicateFrontierOutput = some [] := by
    decide
  have sourceFrontier : MacroTermination.callsFrontier duplicateFrontierRules
      duplicateFrontierInput = [0, 1] :=
    MacroTermination.callsFrontier_eq_of_success duplicateFrontierRules
      duplicateFrontierInput _ _ sourceCalls
  have outputFrontier : MacroTermination.callsFrontier duplicateFrontierRules
      duplicateFrontierOutput = [] :=
    MacroTermination.callsFrontier_eq_of_success duplicateFrontierRules
      duplicateFrontierOutput _ _ outputCalls
  refine ⟨actualStep, graphValid, ranksValid, ?_⟩
  rw [sourceFrontier, outputFrontier]
  intro strictStep
  have lengthDrop := FrontierExpansion.emptyEdges_length_drop strictStep
  simp at lengthDrop

private def droppedOuterHead : Atom := ⟨"drop-frontier", none, 1⟩
private def droppedOuterParameter : Atom := ⟨"unused", none, 4⟩
private def droppedArgumentHead : Atom := ⟨"dropped-argument", none, 16⟩
private def droppedArgumentValue : Atom := ⟨"dropped-value", none, 25⟩

private def droppedOuterRule : Tree :=
  .list [.list [.atom droppedOuterHead, .atom droppedOuterParameter],
    .atom ⟨"drop-frontier-macro", none, 7⟩,
    .atom ⟨"metadata", none, 10⟩,
    .atom ⟨"dropped-value", none, 13⟩]

private def droppedArgumentRule : Tree :=
  .list [.list [.atom droppedArgumentHead],
    .atom ⟨"dropped-argument-macro", none, 19⟩,
    .atom ⟨"metadata", none, 22⟩,
    .atom droppedArgumentValue]

private def droppedArgumentRules : List (Nat × Tree) :=
  [(0, droppedOuterRule), (1, droppedArgumentRule)]

private def droppedArgumentInput : Tree :=
  .list [.atom droppedOuterHead, .list [.atom droppedArgumentHead]]

private def droppedArgumentOutput : Tree :=
  .atom ⟨"dropped-value", some 0, 13⟩

/-- Even with unambiguous signatures and source-valid rules, one expansion
    may discard macro calls nested in an unused argument. The single-item
    `FrontierExpansion` relation cannot remove those calls together with the
    expanded parent. -/
theorem dropped_argument_CStep_not_FrontierExpansion :
    CStep droppedArgumentRules ⟨5, 0, droppedArgumentInput⟩
      ⟨4, 0, droppedArgumentOutput⟩ ∧
    targetsOfSignature "drop-frontier" 1 0 droppedArgumentRules = [0] ∧
    targetsOfSignature "dropped-argument" 0 0 droppedArgumentRules = [1] ∧
    (∀ owner rule, (owner, rule) ∈ droppedArgumentRules →
      sourceAtomsValid rule = true) ∧
    graphRows 5 droppedArgumentRules 0 droppedArgumentRules = some [] ∧
    checkRanks [] [] = true ∧
    ¬ FrontierExpansion []
      (MacroTermination.callsFrontier droppedArgumentRules droppedArgumentInput)
      (MacroTermination.callsFrontier droppedArgumentRules droppedArgumentOutput) := by
  have actualStep : CStep droppedArgumentRules ⟨5, 0, droppedArgumentInput⟩
      ⟨4, 0, droppedArgumentOutput⟩ := by
    apply cStep_of_root_progressed droppedArgumentRules 4 0 droppedArgumentInput
      droppedArgumentOutput 0
    rfl
  have outerTarget :
      targetsOfSignature "drop-frontier" 1 0 droppedArgumentRules = [0] := by
    decide
  have nestedTarget :
      targetsOfSignature "dropped-argument" 0 0 droppedArgumentRules = [1] := by
    decide
  have outerRuleValid : sourceAtomsValid droppedOuterRule = true := by decide
  have nestedRuleValid : sourceAtomsValid droppedArgumentRule = true := by decide
  have validRules : ∀ owner rule, (owner, rule) ∈ droppedArgumentRules →
      sourceAtomsValid rule = true := by
    intro owner rule member
    simp [droppedArgumentRules] at member
    rcases member with outer | nested
    · rcases outer with ⟨rfl, rfl⟩
      exact outerRuleValid
    · rcases nested with ⟨rfl, rfl⟩
      exact nestedRuleValid
  have graphValid :
      graphRows 5 droppedArgumentRules 0 droppedArgumentRules = some [] := by
    decide
  have ranksValid : checkRanks [] [] = true := by decide
  have sourceCalls : calls (2 * treeNodeCount droppedArgumentInput)
      droppedArgumentRules [] droppedArgumentInput = some [0, 1] := by
    decide
  have outputCalls : calls (2 * treeNodeCount droppedArgumentOutput)
      droppedArgumentRules [] droppedArgumentOutput = some [] := by
    decide
  have sourceFrontier : MacroTermination.callsFrontier droppedArgumentRules
      droppedArgumentInput = [0, 1] :=
    MacroTermination.callsFrontier_eq_of_success droppedArgumentRules
      droppedArgumentInput _ _ sourceCalls
  have outputFrontier : MacroTermination.callsFrontier droppedArgumentRules
      droppedArgumentOutput = [] :=
    MacroTermination.callsFrontier_eq_of_success droppedArgumentRules
      droppedArgumentOutput _ _ outputCalls
  refine ⟨actualStep, outerTarget, nestedTarget, validRules, graphValid, ranksValid, ?_⟩
  rw [sourceFrontier, outputFrontier]
  intro strictStep
  have lengthDrop := FrontierExpansion.emptyEdges_length_drop strictStep
  simp at lengthDrop

/-- The accepted unused-argument transition is a single block replacement:
    the expanded parent and its discarded argument call both leave the
    frontier. This is the exact shape that the single-item relation omits. -/
theorem dropped_argument_CStep_frontierExpansionBlock :
    CStep droppedArgumentRules ⟨5, 0, droppedArgumentInput⟩
      ⟨4, 0, droppedArgumentOutput⟩ ∧
    FrontierExpansionBlock []
      (MacroTermination.callsFrontier droppedArgumentRules droppedArgumentInput)
      (MacroTermination.callsFrontier droppedArgumentRules droppedArgumentOutput) := by
  have actualStep : CStep droppedArgumentRules ⟨5, 0, droppedArgumentInput⟩
      ⟨4, 0, droppedArgumentOutput⟩ := by
    apply cStep_of_root_progressed droppedArgumentRules 4 0 droppedArgumentInput
      droppedArgumentOutput 0
    rfl
  have sourceCalls : calls (2 * treeNodeCount droppedArgumentInput)
      droppedArgumentRules [] droppedArgumentInput = some [0, 1] := by
    decide
  have outputCalls : calls (2 * treeNodeCount droppedArgumentOutput)
      droppedArgumentRules [] droppedArgumentOutput = some [] := by
    decide
  have sourceFrontier : MacroTermination.callsFrontier droppedArgumentRules
      droppedArgumentInput = [0, 1] :=
    MacroTermination.callsFrontier_eq_of_success droppedArgumentRules
      droppedArgumentInput _ _ sourceCalls
  have outputFrontier : MacroTermination.callsFrontier droppedArgumentRules
      droppedArgumentOutput = [] :=
    MacroTermination.callsFrontier_eq_of_success droppedArgumentRules
      droppedArgumentOutput _ _ outputCalls
  refine ⟨actualStep, ?_⟩
  rw [sourceFrontier, outputFrontier]
  exact .replaceBlock [] [1] [] 0 [] (.nil _)

private def duplicatedArgumentHead : Atom := ⟨"duplicate-argument-frontier", none, 30⟩
private def duplicatedArgumentParameter : Atom := ⟨"argument", none, 31⟩

private def duplicatedArgumentOuterRule : Tree :=
  .list [.list [.atom duplicatedArgumentHead, .atom duplicatedArgumentParameter],
    .atom ⟨"duplicate-argument-macro", none, 32⟩,
    .atom ⟨"metadata", none, 33⟩,
    .list [.atom duplicatedArgumentParameter, .atom duplicatedArgumentParameter]]

private def duplicatedArgumentRules : List (Nat × Tree) :=
  [(0, duplicatedArgumentOuterRule), (1, droppedArgumentRule)]

private def duplicatedArgumentInput : Tree :=
  .list [.atom duplicatedArgumentHead, .list [.atom droppedArgumentHead]]

private def duplicatedArgumentOutput : Tree :=
  .list [.list [.atom droppedArgumentHead], .list [.atom droppedArgumentHead]]

/-- A macro may copy a hole more than once, duplicating every call in its
    captured argument. The conservative graph extractor accounts for this by
    adding every rule index at each hole occurrence. Since that includes the
    current rule, `checkRanks` rejects this rule with a self edge. This records
    why the duplication example is not a counterexample to a theorem whose
    hypotheses include accepted ranks. -/
theorem duplicated_argument_CStep_graph_rejected :
    CStep duplicatedArgumentRules ⟨5, 0, duplicatedArgumentInput⟩
      ⟨4, 0, duplicatedArgumentOutput⟩ ∧
    graphRows 10 duplicatedArgumentRules 0 duplicatedArgumentRules =
      some [(0, 0), (0, 0), (1, 0), (0, 0), (1, 0)] ∧
    (∀ ranks, checkRanks [(0, 0), (0, 0), (1, 0), (0, 0), (1, 0)] ranks = false) ∧
    MacroTermination.callsFrontier duplicatedArgumentRules duplicatedArgumentInput = [0, 1] ∧
    MacroTermination.callsFrontier duplicatedArgumentRules duplicatedArgumentOutput = [1, 1] := by
  have actualStep : CStep duplicatedArgumentRules ⟨5, 0, duplicatedArgumentInput⟩
      ⟨4, 0, duplicatedArgumentOutput⟩ := by
    apply cStep_of_root_progressed duplicatedArgumentRules 4 0 duplicatedArgumentInput
      duplicatedArgumentOutput 0
    rfl
  have graphValid :
      graphRows 10 duplicatedArgumentRules 0 duplicatedArgumentRules =
        some [(0, 0), (0, 0), (1, 0), (0, 0), (1, 0)] := by
    decide
  have ranksRejected : ∀ ranks,
      checkRanks [(0, 0), (0, 0), (1, 0), (0, 0), (1, 0)] ranks = false := by
    intro ranks
    simp [checkRanks]
  have sourceCalls : calls (2 * treeNodeCount duplicatedArgumentInput)
      duplicatedArgumentRules [] duplicatedArgumentInput = some [0, 1] := by
    decide
  have outputCalls : calls (2 * treeNodeCount duplicatedArgumentOutput)
      duplicatedArgumentRules [] duplicatedArgumentOutput = some [1, 1] := by
    decide
  have sourceFrontier : MacroTermination.callsFrontier duplicatedArgumentRules
      duplicatedArgumentInput = [0, 1] :=
    MacroTermination.callsFrontier_eq_of_success duplicatedArgumentRules
      duplicatedArgumentInput _ _ sourceCalls
  have outputFrontier : MacroTermination.callsFrontier duplicatedArgumentRules
      duplicatedArgumentOutput = [1, 1] :=
    MacroTermination.callsFrontier_eq_of_success duplicatedArgumentRules
      duplicatedArgumentOutput _ _ outputCalls
  exact ⟨actualStep, graphValid, ranksRejected, sourceFrontier, outputFrontier⟩

private def generatedCollisionOuterHead : Atom := ⟨"collision-outer", none, 0⟩
private def generatedCollisionTargetHead : Atom := ⟨"#%nlisp1", none, 5⟩
private def generatedCollisionLambdaHead : Atom := ⟨"lambda", none, 0⟩
private def generatedCollisionBinder : Atom := ⟨"x", none, 1⟩
private def generatedCollisionType : Atom := ⟨"Type", none, 2⟩
private def generatedCollisionValue : Atom := ⟨"collision-value", none, 3⟩

private def generatedCollisionOuterRule : Tree :=
  .list [.list [.atom generatedCollisionOuterHead],
    .atom ⟨"collision-outer-macro", none, 4⟩,
    .atom ⟨"metadata", none, 6⟩,
    .list [.atom generatedCollisionLambdaHead,
      .list [.list [.atom generatedCollisionBinder, .atom generatedCollisionType]],
      .atom generatedCollisionType,
      .list [.atom generatedCollisionBinder]]]

private def generatedCollisionTargetRule : Tree :=
  .list [.list [.atom generatedCollisionTargetHead],
    .atom ⟨"collision-target-macro", none, 7⟩,
    .atom ⟨"metadata", none, 8⟩,
    .atom generatedCollisionValue]

private def generatedCollisionRules : List (Nat × Tree) :=
  [(0, generatedCollisionOuterRule), (1, generatedCollisionTargetRule)]

private def generatedCollisionInput : Tree :=
  .list [.atom generatedCollisionOuterHead]

private def generatedCollisionOutput : Tree :=
  .list [.atom generatedCollisionLambdaHead,
    .list [.list [.atom generatedCollisionTargetHead, .atom generatedCollisionType]],
    .atom generatedCollisionType,
    .list [.atom generatedCollisionTargetHead]]

/-- Graph acceptance alone does not rule out a macro head colliding with a
   generated binder name. Copying `x` to `#%nlisp1` creates a call absent from
   the source template's graph row. The usual sourceAtomsValid rule condition
   excludes this case and is therefore necessary for a checked-step theorem. -/
theorem generated_binder_collision_CStep_not_FrontierExpansion :
    CStep generatedCollisionRules ⟨10, 0, generatedCollisionInput⟩
      ⟨9, 1, generatedCollisionOutput⟩ ∧
    graphRows 10 generatedCollisionRules 0 generatedCollisionRules = some [] ∧
    checkRanks [] [] = true ∧
    ¬ FrontierExpansion []
      (MacroTermination.callsFrontier generatedCollisionRules generatedCollisionInput)
      (MacroTermination.callsFrontier generatedCollisionRules generatedCollisionOutput) := by
  have actualStep : CStep generatedCollisionRules ⟨10, 0, generatedCollisionInput⟩
      ⟨9, 1, generatedCollisionOutput⟩ := by
    apply cStep_of_root_progressed generatedCollisionRules 9 0 generatedCollisionInput
      generatedCollisionOutput 1
    rfl
  have graphValid : graphRows 10 generatedCollisionRules 0 generatedCollisionRules = some [] := by
    decide
  have ranksValid : checkRanks [] [] = true := by decide
  have sourceCalls : calls (2 * treeNodeCount generatedCollisionInput)
      generatedCollisionRules [] generatedCollisionInput = some [0] := by
    decide
  have outputCalls : calls (2 * treeNodeCount generatedCollisionOutput)
      generatedCollisionRules [] generatedCollisionOutput = some [1] := by
    decide
  have sourceFrontier : MacroTermination.callsFrontier generatedCollisionRules
      generatedCollisionInput = [0] :=
    MacroTermination.callsFrontier_eq_of_success generatedCollisionRules
      generatedCollisionInput _ _ sourceCalls
  have outputFrontier : MacroTermination.callsFrontier generatedCollisionRules
      generatedCollisionOutput = [1] :=
    MacroTermination.callsFrontier_eq_of_success generatedCollisionRules
      generatedCollisionOutput _ _ outputCalls
  refine ⟨actualStep, graphValid, ranksValid, ?_⟩
  rw [sourceFrontier, outputFrontier]
  intro strictStep
  have lengthDrop := FrontierExpansion.emptyEdges_length_drop strictStep
  simp at lengthDrop

private def contextCreatedInnerHead : Atom := ⟨"context-inner", none, 1⟩
private def contextCreatedOuterHead : Atom := ⟨"context-outer", none, 4⟩
private def contextCreatedArgument : Atom := ⟨"context-argument", none, 7⟩
private def contextCreatedInnerRule : Tree :=
  .list [.list [.atom contextCreatedInnerHead],
    .atom ⟨"context-inner-macro", none, 10⟩,
    .atom ⟨"context-inner-metadata", none, 13⟩,
    .atom contextCreatedOuterHead]
private def contextCreatedOuterRule : Tree :=
  .list [.list [.atom contextCreatedOuterHead,
      .atom ⟨"context-outer-parameter", none, 16⟩],
    .atom ⟨"context-outer-macro", none, 19⟩,
    .atom ⟨"context-outer-metadata", none, 22⟩,
    .atom ⟨"context-done", none, 25⟩]

private def contextCreatedRules : List (Nat × Tree) :=
  [(0, contextCreatedInnerRule), (1, contextCreatedOuterRule)]

private def contextCreatedInput : Tree :=
  .list [.list [.atom contextCreatedInnerHead], .atom contextCreatedArgument]

private def contextCreatedOutput : Tree :=
  .list [.atom ⟨contextCreatedOuterHead.name, some 0,
    contextCreatedOuterHead.token⟩, .atom contextCreatedArgument]

/-- When a nested head expands to a literal macro-name atom, the graph's
    latent root-atom edge accounts for the newly created enclosing call. -/
theorem nested_head_expansion_created_call_covered_by_latent_edge :
    CStep contextCreatedRules ⟨5, 0, contextCreatedInput⟩
      ⟨4, 0, contextCreatedOutput⟩ ∧
    (∀ owner rule, (owner, rule) ∈ contextCreatedRules →
      sourceAtomsValid rule = true) ∧
    graphRows 20 contextCreatedRules 0 contextCreatedRules = some [(1, 0)] ∧
    checkRanks [(1, 0)] [1, 0] = true ∧
    MacroTermination.callsFrontier contextCreatedRules contextCreatedInput = [0] ∧
    MacroTermination.callsFrontier contextCreatedRules contextCreatedOutput = [1] ∧
    FrontierExpansionBlock [(1, 0)] [0] [1] := by
  have actualStep : CStep contextCreatedRules
      ⟨5, 0, contextCreatedInput⟩ ⟨4, 0, contextCreatedOutput⟩ := by
    have innerMatched : matchRule contextCreatedInnerRule
        (.list [.atom contextCreatedInnerHead]) =
        some ([], .atom contextCreatedOuterHead) := by
      rfl
    have innerCopied : copyWithMacros (macroNames contextCreatedRules) 5 0
        [] [] 0 (.atom contextCreatedOuterHead) =
        some (.atom ⟨contextCreatedOuterHead.name, some 0,
          contextCreatedOuterHead.token⟩, 0) := by
      rfl
    have innerRoot : tryRoot contextCreatedRules 5 0
        (.list [.atom contextCreatedInnerHead]) =
        .progressed (.atom ⟨contextCreatedOuterHead.name, some 0,
          contextCreatedOuterHead.token⟩) 0 := by
      simpa [contextCreatedRules] using
        (tryRoot_progressed_of_head 0 contextCreatedInnerRule
          [(1, contextCreatedOuterRule)] 5 0
          (.list [.atom contextCreatedInnerHead])
          (.atom ⟨contextCreatedOuterHead.name, some 0,
            contextCreatedOuterHead.token⟩) 0 [] (.atom contextCreatedOuterHead)
          innerMatched innerCopied)
    have childStep := stepAtStructural_root_progressed contextCreatedRules 5 0
      (.list [.atom contextCreatedInnerHead])
      (.atom ⟨contextCreatedOuterHead.name, some 0, contextCreatedOuterHead.token⟩)
      0 innerRoot
    have outerNoRedex : tryRoot contextCreatedRules 5 0 contextCreatedInput =
        .noRedex := by
      simp [tryRoot, tryRootWithMacros, contextCreatedRules, contextCreatedInput,
        matchRule]
    have children : StepItemsEvidence contextCreatedRules 5 0
        [.list [.atom contextCreatedInnerHead], .atom contextCreatedArgument]
        (.progressed contextCreatedOutput 0) := by
      apply StepItemsEvidence.head
      simpa [contextCreatedOutput] using childStep
    have progressed := stepAtStructural_list_of_child_evidence contextCreatedRules
      5 0 [.list [.atom contextCreatedInnerHead], .atom contextCreatedArgument]
      (.progressed contextCreatedOutput 0) outerNoRedex children
    exact cStep_of_stepAt_progressed contextCreatedRules 4 0 contextCreatedInput
      contextCreatedOutput 0 progressed
  have validRules : ∀ owner rule, (owner, rule) ∈ contextCreatedRules →
      sourceAtomsValid rule = true := by
    intro owner rule member
    simp [contextCreatedRules] at member
    rcases member with inner | outer
    · rcases inner with ⟨rfl, rfl⟩
      decide
    · rcases outer with ⟨rfl, rfl⟩
      decide
  have graphValid :
      graphRows 20 contextCreatedRules 0 contextCreatedRules = some [(1, 0)] := by
    decide
  have ranksValid : checkRanks [(1, 0)] [1, 0] = true := by decide
  have inputCalls : calls (2 * treeNodeCount contextCreatedInput)
      contextCreatedRules [] contextCreatedInput = some [0] := by
    decide
  have outputCalls : calls (2 * treeNodeCount contextCreatedOutput)
      contextCreatedRules [] contextCreatedOutput = some [1] := by
    decide
  have inputFrontier :
      MacroTermination.callsFrontier contextCreatedRules contextCreatedInput = [0] :=
    MacroTermination.callsFrontier_eq_of_success contextCreatedRules
      contextCreatedInput _ _ inputCalls
  have outputFrontier :
      MacroTermination.callsFrontier contextCreatedRules contextCreatedOutput = [1] :=
    MacroTermination.callsFrontier_eq_of_success contextCreatedRules
      contextCreatedOutput _ _ outputCalls
  refine ⟨actualStep, validRules, graphValid, ranksValid,
    inputFrontier, outputFrontier, ?_⟩
  change FrontierExpansionBlock [(1, 0)] [0] [1]
  exact .replaceBlock [] [] [] 0 [1] (by
    change ListSubbag [1] [1]
    exact .keep 1 [] [] (.nil []))

end NLisp.MacroReferenceModel
