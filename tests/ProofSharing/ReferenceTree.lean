import NLisp.ProofSharing.ReferenceTree
import NLisp.ProofSharing.RuleTransport
import NLisp.ProofSharing.T1Composition

open NLisp.CMacroCopy NLisp.CExpansion NLisp.ProofSharing NLisp.MacroContractPreservation

def refX : Atom := ⟨"x", some 2, 10⟩
def refY : Atom := ⟨"y", some 3, 11⟩
def generatedX : Atom := ⟨"x", some 7, 101⟩
def generatedY : Atom := ⟨"y", some 8, 102⟩
def holeH : Atom := ⟨"h", some 4, 12⟩
def literalZ : Atom := ⟨"z", some 5, 13⟩

def branchedReferenceBody : Tree :=
  .list [.list [.atom refX, .list [.atom refY]], .list [.atom refY], .atom refX]

def referenceRenames : Renames := [("x", generatedX), ("y", generatedY)]
def capturedTree : Tree := .list [.atom ⟨"captured", none, 200⟩]
def mixedCopyBody : Tree :=
  .list [.list [.atom refX, .atom holeH, .atom literalZ],
         .list [.atom refX, .atom literalZ]]
def loopHead : Atom := ⟨"m", none, 41⟩
def loopCall : Tree := .list [.atom ⟨"m", some 0, 41⟩]
def loopTemplate : Tree := .list [.atom ⟨"x", none, 70⟩]
def loopOutput : Tree := .list [.atom ⟨"x", some 0, 70⟩]
def loopRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead,
    loopTemplate]
def loopRules : List (Nat × Tree) := [(0, loopRule)]
def nestedMacroHead : Atom := ⟨"n", none, 55⟩
def outerMacroCall : Tree := .list [.atom ⟨"m", some 0, 41⟩]
def innerMacroCallTemplate : Tree :=
  .list [.atom nestedMacroHead,
    .list [.atom nestedMacroHead, .atom literalZ]]
def outerMacroRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead,
    innerMacroCallTemplate]
def innerMacroRule : Tree :=
  .list [.list [.atom nestedMacroHead], .atom nestedMacroHead,
    .atom nestedMacroHead, .list [.atom nestedMacroHead]]
def nestedMacroRules : List (Nat × Tree) :=
  [(0, outerMacroRule), (1, innerMacroRule)]
def nestedMacroOutput : Tree :=
  .list [.atom {nestedMacroHead with origin := some 0},
    .list [.atom {nestedMacroHead with origin := some 0},
      .atom {literalZ with origin := some 0}]]
def multiArgumentMacroTemplate : Tree :=
  .list [.atom nestedMacroHead,
    .list [.atom literalZ, .list [.atom literalZ]],
    .atom literalZ,
    .list [.list [.atom literalZ]]]
def multiArgumentMacroOutput : Tree :=
  .list [.atom {nestedMacroHead with origin := some 0},
    .list [.atom {literalZ with origin := some 0},
      .list [.atom {literalZ with origin := some 0}]],
    .atom {literalZ with origin := some 0},
    .list [.list [.atom {literalZ with origin := some 0}]]]
def multiArgumentRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead,
    multiArgumentMacroTemplate]
def multiRules : List (Nat × Tree) := (0, multiArgumentRule) :: nestedMacroRules
def branchCallOne : Tree := .list [.atom nestedMacroHead, .atom literalZ]
def branchCallTwo : Tree :=
  .list [.atom nestedMacroHead, .list [.atom nestedMacroHead, .atom literalZ]]
def branchingCallsTemplate : Tree :=
  .list [.atom nestedMacroHead, branchCallOne, branchCallTwo]
def branchCallOneOutput : Tree :=
  .list [.atom {nestedMacroHead with origin := some 0},
    .atom {literalZ with origin := some 0}]
def branchCallTwoOutput : Tree :=
  .list [.atom {nestedMacroHead with origin := some 0},
    .list [.atom {nestedMacroHead with origin := some 0},
      .atom {literalZ with origin := some 0}]]
def branchingCallsOutput : Tree :=
  .list [.atom {nestedMacroHead with origin := some 0},
    branchCallOneOutput, branchCallTwoOutput]
def branchingCallsRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead,
    branchingCallsTemplate]
def branchingCallsRules : List (Nat × Tree) :=
  (0, branchingCallsRule) :: nestedMacroRules
def letHeadAtom : Atom := ⟨"let", none, 300⟩
def simpleLetBody : Tree := .atom literalZ
def simpleLetTree : Tree := .list [.atom letHeadAtom, .list [], simpleLetBody]
def simpleLetOutput : Tree :=
  .list [.atom letHeadAtom, .list [], .atom {literalZ with origin := some 9}]
def simpleLetRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead, simpleLetTree]
def simpleLetRules : List (Nat × Tree) := [(9, simpleLetRule)]
def defaultMatchHead : Atom := ⟨"match", none, 500⟩
def defaultMatchCase : Tree := .list [.list [], .atom literalZ]
def defaultMatchTree : Tree := .list
  [.atom defaultMatchHead, .list [.atom literalZ], defaultMatchCase]
def defaultMatchOutput : Tree := .list
  [.atom defaultMatchHead,
    .list [.atom {literalZ with origin := some 9}],
    .list [.list [], .atom {literalZ with origin := some 9}]]
def twoDefaultMatchTree : Tree := .list
  [.atom defaultMatchHead, .list [.atom literalZ], defaultMatchCase, defaultMatchCase]
def twoDefaultMatchOutput : Tree := .list
  [.atom defaultMatchHead, .list [.atom {literalZ with origin := some 9}],
    .list [.list [], .atom {literalZ with origin := some 9}],
    .list [.list [], .atom {literalZ with origin := some 9}]]
def constructorPattern : Tree := .atom ⟨"Some", none, 501⟩
def matchPatternX : Tree := .atom ⟨"x", none, 502⟩
def matchPatternXRefAtom : Atom := ⟨"x", some 2, 503⟩
def matchPatternXRef : Tree := .atom matchPatternXRefAtom
def boundMatchCase : Tree :=
  .list [.list [constructorPattern, matchPatternX], matchPatternXRef]
def boundAndDefaultMatchTree : Tree := .list
  [.atom defaultMatchHead, .list [.atom literalZ], boundMatchCase, defaultMatchCase]
def boundAndDefaultMatchOutput : Tree := .list
  [.atom defaultMatchHead, .list [.atom {literalZ with origin := some 9}],
    .list [.list [constructorPattern, .atom ⟨"#%nlisp41", none, 125⟩],
      .atom ⟨"#%nlisp41", some 2, 125⟩],
    .list [.list [], .atom {literalZ with origin := some 9}]]
def boundAndDefaultMatchRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead, boundAndDefaultMatchTree]
def boundAndDefaultMatchRules : List (Nat × Tree) := [(9, boundAndDefaultMatchRule)]
def nestedBoundMatchBody : Tree := .list [.list [.atom matchPatternXRefAtom]]
def nestedBoundMatchCase : Tree :=
  .list [.list [constructorPattern, matchPatternX], nestedBoundMatchBody]
def nestedBoundAndDefaultMatchTree : Tree := .list
  [.atom defaultMatchHead, .list [.atom literalZ], nestedBoundMatchCase, defaultMatchCase]
def nestedBoundAndDefaultMatchRule : Tree :=
  .list [.list [.atom loopHead], .atom loopHead, .atom loopHead,
    nestedBoundAndDefaultMatchTree]
def nestedBoundAndDefaultMatchRules : List (Nat × Tree) :=
  [(9, nestedBoundAndDefaultMatchRule)]
def nestedBoundAndDefaultMatchOutput : Tree := .list
  [.atom defaultMatchHead, .list [.atom {literalZ with origin := some 9}],
    .list [.list [constructorPattern, .atom ⟨"#%nlisp41", none, 125⟩],
      .list [.list [.atom ⟨"#%nlisp41", some 2, 125⟩]]],
    .list [.list [], .atom {literalZ with origin := some 9}]]
def emptyProfileInterface : BindingInterface where
  ruleDependencies := []
  holeContracts := []
  externalBindings := []
  rigidBindings := []
  generated := ⟨0, []⟩
  inputTypes := []
  outputType := .integer
def sequentialLetBindings : List Tree :=
  [.list [.list [.atom ⟨"x", none, 601⟩, .atom ⟨"Integer", none, 602⟩],
      .list [.atom ⟨"lambda", none, 603⟩,
        .list [.list [.atom ⟨"y", none, 604⟩, .atom ⟨"Integer", none, 605⟩]],
        .atom ⟨"Integer", none, 606⟩, .atom ⟨"y", some 3, 607⟩]],
    .list [.list [.atom ⟨"z", none, 608⟩, .atom ⟨"Integer", none, 609⟩],
      .atom literalZ]]
def sequentialLetBody : Tree := .atom ⟨"z", some 4, 610⟩
def sequentialLetTree : Tree :=
  .list [.atom letHeadAtom, .list sequentialLetBindings, sequentialLetBody]
def copiedLambdaInitializer : Tree := .list
  [.atom ⟨"lambda", none, 603⟩,
    .list [.list [.atom ⟨"#%nlisp32", none, 98⟩, .atom ⟨"Integer", none, 605⟩]],
    .atom ⟨"Integer", none, 606⟩, .atom ⟨"#%nlisp32", some 3, 98⟩]
def copiedSequentialBindingX : Tree := .list
  [.list [.atom ⟨"#%nlisp31", none, 95⟩, .atom ⟨"Integer", none, 602⟩],
    copiedLambdaInitializer]
def copiedSequentialBindingZ : Tree := .list
  [.list [.atom ⟨"#%nlisp33", none, 101⟩, .atom ⟨"Integer", none, 609⟩],
    .atom {literalZ with origin := some 9}]
def sequentialLetOutput : Tree := .list
  [.atom letHeadAtom, .list [copiedSequentialBindingX, copiedSequentialBindingZ],
    .atom ⟨"#%nlisp33", some 4, 101⟩]
def sequentialLetInterface : BindingInterface :=
  {emptyProfileInterface with generated := ⟨3,
    [⟨0, "x", .integer, []⟩, ⟨2, "z", .integer, []⟩]⟩}
def oneLetBindings : List Tree :=
  [.list [.list [.atom ⟨"x", none, 301⟩, .atom ⟨"Integer", none, 302⟩],
    .list [.atom ⟨"m", none, 303⟩, .atom literalZ]]]
def oneLetBody : Tree := .atom ⟨"x", some 2, 304⟩
def oneLetTree : Tree := .list [.atom letHeadAtom, .list oneLetBindings, oneLetBody]
def oneLetOutput : Tree :=
  .list [.atom letHeadAtom,
    .list [.list [.list [.atom ⟨"#%nlisp31", none, 95⟩,
      .atom ⟨"Integer", none, 302⟩],
      .list [.atom ⟨"m", some 9, 303⟩, .atom {literalZ with origin := some 9}]]],
    .atom ⟨"#%nlisp31", some 2, 95⟩]
def macroChainHeads : List Atom := [loopHead, nestedMacroHead, nestedMacroHead]
def checkedChainHeads : List Atom := [nestedMacroHead, nestedMacroHead]
def macroChainTerminalOutput : Tree := .atom {literalZ with origin := some 77}

example (patternCopied : List Tree) (finalRenames : Renames)
    (accepted : copyPatternWithMacros [] 5 [] [] 4
      [.atom refX, .atom refY] = some (patternCopied, finalRenames, 6)) :
    ∃ copiedAtoms copiedBody,
      patternCopied = copiedAtoms.map Tree.atom ∧
      finalRenames = patternBinderRenamePairs [refX, refY] copiedAtoms ++ [] ∧
      copiedAtoms.length = 2 ∧
      copyWithMacros [] (referenceTreeFuel branchedReferenceBody) 0 [] finalRenames 6
        branchedReferenceBody = some (copiedBody, 6) ∧
      ReferenceCopyTree [] finalRenames branchedReferenceBody copiedBody := by
  exact copyPatternWithMacros_atom_environment_reference_body [] 5 [] [] 4 0
    [refX, refY] patternCopied finalRenames branchedReferenceBody (by decide)
    (by
      simp [PatternReferenceTreeSafe, branchedReferenceBody, refX, refY] <;> decide)
    accepted

example : ∃ copies,
    copyManyWithMacros []  (referenceListFuel [branchedReferenceBody]) 0 []
      referenceRenames 20 [branchedReferenceBody] = some (copies, 20) ∧
    ReferenceCopyTrees [] referenceRenames [branchedReferenceBody] copies := by
  exact copyManyWithMacros_reference_trees [] referenceRenames
    [branchedReferenceBody] (by
      have hx : lookup "x" referenceRenames = some generatedX := by decide
      have hy : lookup "y" referenceRenames = some generatedY := by decide
      simp [ReferenceTreesSafe, ReferenceTreeSafe, branchedReferenceBody,
        refX, refY, counterNeutralListHead, hx, hy] <;> decide) [] 0 20
    (referenceListFuel [branchedReferenceBody]) (by omega)

/-! A single concrete execution exercises all three copier atom branches in
one branching tree: rename lookup wins first, then a hole is substituted, and
an unmatched literal receives the current origin. -/
example : ∃ copies,
    copyManyWithMacros [] (referenceListFuel [mixedCopyBody]) 99
      [("h", capturedTree)] [("x", generatedX)] 30 [mixedCopyBody] =
        some (copies, 30) ∧
    CopierCopyTrees [] [("h", capturedTree)] [("x", generatedX)] 99
      [mixedCopyBody] copies := by
  exact copyManyWithMacros_tree_structure [] [("h", capturedTree)]
    [("x", generatedX)] 99 [mixedCopyBody] (by
      simp [NeutralCopyTreesSafe, NeutralCopyTreeSafe, mixedCopyBody,
        counterNeutralListHead, refX, holeH, literalZ] <;> decide) 30
    (referenceListFuel [mixedCopyBody]) (by omega)

example : ∃ holes template,
    (0, loopRule) ∈ loopRules ∧
    matchRule loopRule loopCall = some (holes, template) ∧
    CopierCopyTree ["m"] holes [] 0 template loopOutput ∧ 41 = 41 := by
  have accepted : NLisp.ExpansionCertificate.checkStep loopRules 0 4 41 41
      loopRule loopCall loopOutput = true := by decide
  exact checkStep_success_copy_structure loopRules 0 4 41 41 loopRule
    loopCall loopOutput accepted
    (by
      intro holes template matched
      have matchShape : matchRule loopRule loopCall =
          some ([], loopTemplate) := by decide
      rw [matchShape] at matched
      cases matched
      simp [NeutralCopyTreeSafe, counterNeutralListHead, macroNames,
        loopRules, loopRule, loopTemplate, loopHead] <;> decide)

example : ∃ output,
    copyWithMacros ["m"] 3 9 [] [] 2
      (.list [.atom loopHead, .atom literalZ]) = some (output, 2) ∧
    CopierCopyTree ["m"] [] [] 9
      (.list [.atom loopHead, .atom literalZ]) output := by
  refine ⟨.list [.atom {loopHead with origin := some 9},
      .atom {literalZ with origin := some 9}], ?_, ?_⟩
  · decide
  · have result := copyWithMacros_macro_call_success_structure ["m"] [] [] 9
      loopHead [.atom literalZ]
      (by simp [NeutralCopyTreesSafe]) (by decide) (by decide)
      2 2 (.list [.atom {loopHead with origin := some 9},
        .atom {literalZ with origin := some 9}]) 2 (by decide)
    exact result.1

example :
    (0, outerMacroRule) ∈ nestedMacroRules ∧
    CopierCopyTree (macroNames nestedMacroRules) [] [] 0
      innerMacroCallTemplate nestedMacroOutput ∧ 55 = 55 := by
  have matched : matchRule outerMacroRule outerMacroCall =
      some ([], innerMacroCallTemplate) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep nestedMacroRules
      0 5 55 55 outerMacroRule outerMacroCall nestedMacroOutput = true := by decide
  exact checkStep_success_nested_macro_call_structure nestedMacroRules 0 5 55 55
    outerMacroRule outerMacroCall nestedMacroOutput [] nestedMacroHead nestedMacroHead
    [.atom literalZ] matched accepted (by omega)
    (by simp [NeutralCopyTreesSafe]) (by decide) (by decide) (by decide) (by decide)

example : ∃ terminalCopy,
    copyWithMacros ["m", "n"] 8 77 [] [] 25
      (macroCallChain macroChainHeads (.atom literalZ)) =
        some (macroCallChainOutput 77 macroChainHeads terminalCopy, 25) ∧
    CopierCopyTree ["m", "n"] [] [] 77
      (macroCallChain macroChainHeads (.atom literalZ))
      (macroCallChainOutput 77 macroChainHeads terminalCopy) := by
  obtain ⟨terminalCopy, outputEq, relation, _counterEq⟩ :=
    copyWithMacros_macro_call_chain_success_structure ["m", "n"] [] [] 77
      macroChainHeads (.atom literalZ) trivial
      (by
        intro head member
        simp [macroChainHeads] at member
        rcases member with rfl | rfl | rfl <;> decide)
      (by
        intro head member
        simp [macroChainHeads] at member
        rcases member with rfl | rfl | rfl <;> decide)
      25 1 (macroCallChainOutput 77 macroChainHeads macroChainTerminalOutput) 25 (by decide)
  refine ⟨terminalCopy, ?_, ?_⟩
  · have actual : copyWithMacros ["m", "n"] 8 77 [] [] 25
        (macroCallChain macroChainHeads (.atom literalZ)) =
          some (macroCallChainOutput 77 macroChainHeads macroChainTerminalOutput, 25) := by
      decide
    exact actual.trans (by rw [outputEq])
  · rw [← outputEq]
    exact relation

example :
    (0, outerMacroRule) ∈ nestedMacroRules ∧
    ∃ terminalCopy,
      nestedMacroOutput = macroCallChainOutput 0 checkedChainHeads terminalCopy ∧
      CopierCopyTree (macroNames nestedMacroRules) [] [] 0
        (macroCallChain checkedChainHeads (.atom literalZ)) nestedMacroOutput ∧
      55 = 55 := by
  have matched : matchRule outerMacroRule outerMacroCall =
      some ([], macroCallChain checkedChainHeads (.atom literalZ)) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep nestedMacroRules
      0 6 55 55 outerMacroRule outerMacroCall nestedMacroOutput = true := by decide
  exact checkStep_success_macro_call_chain_structure nestedMacroRules 0 6 55 55
    outerMacroRule outerMacroCall nestedMacroOutput [] checkedChainHeads
    (.atom literalZ) matched accepted (by simp [checkedChainHeads]) trivial
    (by
      intro head member
      simp [checkedChainHeads] at member
      rcases member with rfl | rfl <;> decide)
    (by
      intro head member
      simp [checkedChainHeads] at member
      rcases member with rfl | rfl <;> decide)

/-! The checker bridge also handles an arbitrary number of arguments with
branching ordinary subtrees. This exercises the list traversal independently
of the single-argument nested-call chain above. -/
example :
    (0, multiArgumentRule) ∈ multiRules ∧
      CopierCopyTree (macroNames multiRules) [] [] 0
        multiArgumentMacroTemplate multiArgumentMacroOutput ∧ 55 = 55 := by
  have matched : matchRule multiArgumentRule outerMacroCall =
      some ([], multiArgumentMacroTemplate) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep multiRules
      0 40 55 55 multiArgumentRule outerMacroCall multiArgumentMacroOutput = true := by decide
  exact checkStep_success_macro_call_structure multiRules 0 40 55 55
    multiArgumentRule outerMacroCall multiArgumentMacroOutput [] nestedMacroHead
    [.list [.atom literalZ, .list [.atom literalZ]], .atom literalZ,
      .list [.list [.atom literalZ]]]
    matched accepted (by omega)
    (by simp [NeutralCopyTreesSafe, NeutralCopyTreeSafe, counterNeutralListHead,
      multiArgumentMacroTemplate, literalZ, nestedMacroHead, macroNames,
      nestedMacroRules, innerMacroRule] <;> decide)
    (by decide) (by decide)

example :
    (0, branchingCallsRule) ∈ branchingCallsRules ∧
      CopierCopyTree (macroNames branchingCallsRules) [] [] 0
        branchingCallsTemplate branchingCallsOutput ∧
      (deriveRecursiveMacroCopySource (macroNames branchingCallsRules) []
        branchingCallsTemplate).isSome = true ∧ 55 = 55 := by
  have matched : matchRule branchingCallsRule outerMacroCall =
      some ([], branchingCallsTemplate) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep branchingCallsRules
      0 24 55 55 branchingCallsRule outerMacroCall branchingCallsOutput = true := by decide
  let callOneSafe : MacroAwareCopyTreeSafe (macroNames branchingCallsRules) []
      branchCallOne :=
    .macroCall nestedMacroHead [.atom literalZ] (by decide) (by decide)
      (.cons (.atom literalZ) [] (.atom literalZ) .nil)
  let callTwoSafe : MacroAwareCopyTreeSafe (macroNames branchingCallsRules) []
      branchCallTwo :=
    .macroCall nestedMacroHead [branchCallOne] (by decide) (by decide)
      (.cons branchCallOne [] callOneSafe .nil)
  have templateSafe : MacroAwareCopyTreeSafe (macroNames branchingCallsRules) []
      branchingCallsTemplate :=
    .macroCall nestedMacroHead [branchCallOne, branchCallTwo]
      (by decide) (by decide)
      (.cons branchCallOne [branchCallTwo] callOneSafe
        (.cons branchCallTwo [] callTwoSafe .nil))
  have classifierAccepted :=
    MacroAwareCopyTreeSafe.deriveRecursiveMacroCopySource_succeeds
      (macroNames branchingCallsRules) [] branchingCallsTemplate templateSafe
  obtain ⟨member, relation, counter⟩ :=
    checkStep_success_dispatch_structure branchingCallsRules 0 24 55 55
    branchingCallsRule outerMacroCall branchingCallsOutput [] branchingCallsTemplate
    matched accepted templateSafe
  exact ⟨member, relation, classifierAccepted, counter⟩

example : ∃ evidence : CopierLetCopyEvidence ["m"] [] [] 9 letHeadAtom []
      simpleLetBody simpleLetOutput,
    evidence.advance = 0 ∧ evidence.fresh = 30 := by
  have accepted : copyWithMacros ["m"] 15 9 [] [] 30 simpleLetTree =
      some (simpleLetOutput, 30) := by decide
  obtain ⟨evidence, _fuelEq, freshEq, advanceEq, _finalEq⟩ :=
    copyWithMacros_let_dispatch_success_structure ["m"] [] [] 9 letHeadAtom []
      simpleLetBody 0 (by exact .atom literalZ) (by rfl) (by decide) (by decide)
      (CounterAdvancingBindingsAt.nil) 14 30 simpleLetOutput 30 accepted
  exact ⟨evidence, advanceEq, freshEq⟩

example : (9, simpleLetRule) ∈ simpleLetRules ∧
    ∃ evidence : CopierLetCopyEvidence (macroNames simpleLetRules) [] [] 9
      letHeadAtom [] simpleLetBody simpleLetOutput,
      evidence.advance = 0 ∧ 30 = 30 ∧
      checkGeneratedOffsetEvidence emptyProfileInterface [] 0 = true ∧
      bindingTokens evidence.bindingCopies = [] := by
  have matched : matchRule simpleLetRule loopCall = some ([], simpleLetTree) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep simpleLetRules
      9 15 30 30 simpleLetRule loopCall simpleLetOutput = true := by decide
  obtain ⟨member, evidence, advanceEq, finalEq⟩ :=
    checkStep_success_let_dispatch_structure simpleLetRules 9 14 30 30
      simpleLetRule loopCall simpleLetOutput letHeadAtom [] simpleLetBody 0
      (by simpa [simpleLetTree] using matched) accepted
      (by exact .atom literalZ) (by rfl) (by decide) (by decide)
      CounterAdvancingBindingsAt.nil
  let checked : CheckedBindingSchedule (macroNames simpleLetRules) [] [] := ⟨0, .nil⟩
  have interfaceEvidence := evidence.interface_offsets checked emptyProfileInterface
    (by decide) (by rfl) (by simp [emptyProfileInterface, advanceEq])
  exact ⟨member, evidence, advanceEq, finalEq, interfaceEvidence.1, interfaceEvidence.2⟩

example : ∃ evidence : CopierLetCopyEvidence ["m"] [] [] 9 letHeadAtom
      oneLetBindings oneLetBody oneLetOutput,
    evidence.advance = 1 ∧ evidence.fresh = 30 ∧
      bindingTokens evidence.bindingCopies = [95] := by
  let checked : CheckedBindingSchedule ["m"] [] oneLetBindings :=
    (deriveLetBindingSchedule ["m"] [] oneLetBindings).get (by decide)
  have checkedAdvance : checked.totalAdvance = 1 := by rfl
  have profile : CounterAdvancingBindingsAt ["m"] [] oneLetBindings 1 := by
    rw [← checkedAdvance]
    exact checked.sources.counterAdvancingAt ["m"] [] oneLetBindings checked.totalAdvance
  have accepted : copyWithMacros ["m"] 30 9 [] [] 30 oneLetTree =
      some (oneLetOutput, 31) := by decide
  obtain ⟨evidence, _fuelEq, freshEq, advanceEq, _finalEq⟩ :=
    copyWithMacros_let_dispatch_success_structure ["m"] [] [] 9 letHeadAtom
      oneLetBindings oneLetBody 1 (by exact .atom ⟨"x", some 2, 304⟩)
      (by rfl) (by decide) (by decide) profile 29 30 oneLetOutput 31 accepted
  refine ⟨evidence, advanceEq, freshEq, ?_⟩
  have offsets := evidence.interface_offsets checked
    {emptyProfileInterface with generated := ⟨1, [⟨0, "x", .integer, []⟩]⟩}
    (by decide) (by decide) (by simp [advanceEq])
  simpa [relativeBindingOffsets, instantiateGeneratedToken, freshToken,
    freshEq] using offsets.2

example : ∃ evidence : CopierLetCopyEvidence [] [] [] 9 letHeadAtom
      sequentialLetBindings sequentialLetBody sequentialLetOutput,
    evidence.advance = 3 ∧
      bindingTokens evidence.bindingCopies = [95, 101] ∧
      bindingTokens evidence.bindingCopies =
        [instantiateGeneratedToken 30 0, instantiateGeneratedToken 30 2] ∧
      lookup "x" evidence.localNames = some ⟨"#%nlisp31", none, 95⟩ ∧
      lookup "z" evidence.localNames = some ⟨"#%nlisp33", none, 101⟩ ∧
      (∃ offsetX offsetZ, offsetX = 0 ∧ offsetZ = 2) ∧
      ∃ bodyBinder bodyOffset,
        lookup "z" evidence.localNames = some bodyBinder ∧ bodyOffset = 2 ∧
        evidence.bodyCopy = .atom (realizeAtom
          { freshBase := 30
            externalIdentity := fun slot => 3 * slot + 1
            rigidIdentities := []
            external_injective := by intro left right same; simp at same; omega
            external_source_class := by intro slot; simp; omega
            rigid_source_class := by intro identity member; simp at member
            external_rigid_disjoint := by intro slot identity member; simp at member }
          ⟨bodyBinder.name, some 4, .generated bodyOffset⟩) := by
  let checked : CheckedBindingSchedule [] [] sequentialLetBindings :=
    (deriveLetBindingSchedule [] [] sequentialLetBindings).get (by decide)
  have profile : CounterAdvancingBindingsAt [] [] sequentialLetBindings 3 := by
    have advance : checked.totalAdvance = 3 := by decide
    rw [← advance]
    exact checked.sources.counterAdvancingAt [] [] sequentialLetBindings checked.totalAdvance
  have extractedMetadata : extractLetBindingMetadata [] sequentialLetBindings =
      some [⟨"x", .integer, []⟩, ⟨"z", .integer, []⟩] := by rfl
  have generatedBindings : materializeGeneratedBindings [0, 2]
      [⟨"x", .integer, []⟩, ⟨"z", .integer, []⟩] =
        some [⟨0, "x", .integer, []⟩, ⟨2, "z", .integer, []⟩] := rfl
  have generatedFreshProfile : materializeFreshProfile checked.offsetProfile
      [⟨"x", .integer, []⟩, ⟨"z", .integer, []⟩] =
        some ⟨3, [⟨0, "x", .integer, []⟩, ⟨2, "z", .integer, []⟩]⟩ := by
    unfold materializeFreshProfile
    rw [show checked.offsetProfile.offsets = [0, 2] by decide]
    rw [show checked.offsetProfile.totalAdvance = 3 by decide]
    rw [generatedBindings]
    rfl
  have generatedInterface : materializeCheckedLetBindingInterface emptyProfileInterface
      checked [] = some sequentialLetInterface := by
    simp [materializeCheckedLetBindingInterface, materializeLetBindingInterface,
      extractedMetadata, materializeBindingInterface,
      generatedFreshProfile, BindingInterface.withFreshProfile, sequentialLetInterface,
      emptyProfileInterface]
  have interfaceStructure := materializeCheckedLetBindingInterface_structure_sound
      emptyProfileInterface sequentialLetInterface checked []
      (by decide) generatedInterface
  have accepted : copyWithMacros [] 60 9 [] [] 30 sequentialLetTree =
      some (sequentialLetOutput, 33) := by decide
  obtain ⟨evidence, _fuelEq, freshEq, advanceEq, _finalEq⟩ :=
    copyWithMacros_let_dispatch_success_structure [] [] [] 9 letHeadAtom
      sequentialLetBindings sequentialLetBody 3
      (by exact .atom ⟨"z", some 4, 610⟩)
      (by rfl) (by decide) (by decide) profile 59 30 sequentialLetOutput 33 accepted
  have offsets := evidence.interface_offsets checked sequentialLetInterface interfaceStructure (by rfl)
    (by simp [sequentialLetInterface, advanceEq])
  have tokensEq : bindingTokens evidence.bindingCopies = [95, 101] := by
    have h := offsets.2
    rw [show relativeBindingOffsets checked.schedule = [0, 2] by decide, freshEq] at h
    simpa [instantiateGeneratedToken, freshToken] using h
  have bindingsAccepted := evidence.bindingsCopied
  rw [_fuelEq, freshEq] at bindingsAccepted
  have concreteBindings : copyBindingsWithMacros [] 59 9 [] [] [] 30
      sequentialLetBindings = some
        ([copiedSequentialBindingX, copiedSequentialBindingZ],
          [("z", ⟨"#%nlisp33", none, 101⟩), ("x", ⟨"#%nlisp31", none, 95⟩)], 33) := by
    decide
  have resultEq := Option.some.inj (bindingsAccepted.symm.trans concreteBindings)
  have namesEq : evidence.localNames =
      [("z", ⟨"#%nlisp33", none, 101⟩), ("x", ⟨"#%nlisp31", none, 95⟩)] :=
    congrArg (fun result : List Tree × Renames × Nat => result.2.1) resultEq
  have lookupX : lookup "x" evidence.localNames = some ⟨"#%nlisp31", none, 95⟩ := by
    rw [namesEq]
    decide
  have lookupZ : lookup "z" evidence.localNames = some ⟨"#%nlisp33", none, 101⟩ := by
    rw [namesEq]
    decide
  have atomRows : AtomBindingRows sequentialLetBindings
      [⟨"x", none, 601⟩, ⟨"z", none, 608⟩] := by
    exact .cons _ _ _ _ _ (.cons _ _ _ _ _ .nil)
  obtain ⟨binderX, offsetX, lookupXFromInterface, _offsetXMember, tokenX,
      _offsetXBound⟩ :=
    copyBindingsWithMacros_atom_environment_generated_lookup [] 59 9 [] [] [] 30
      sequentialLetBindings evidence.bindingCopies
      [⟨"x", none, 601⟩, ⟨"z", none, 608⟩] evidence.localNames evidence.middle
      checked atomRows (by decide) bindingsAccepted "x" (by simp)
  obtain ⟨binderZ, offsetZ, lookupZFromInterface, _offsetZMember, tokenZ,
      _offsetZBound⟩ :=
    copyBindingsWithMacros_atom_environment_generated_lookup [] 59 9 [] [] [] 30
      sequentialLetBindings evidence.bindingCopies
      [⟨"x", none, 601⟩, ⟨"z", none, 608⟩] evidence.localNames evidence.middle
      checked atomRows (by decide) bindingsAccepted "z" (by simp)
  have binderXEq : binderX = ⟨"#%nlisp31", none, 95⟩ :=
    Option.some.inj (lookupXFromInterface.symm.trans lookupX)
  have binderZEq : binderZ = ⟨"#%nlisp33", none, 101⟩ :=
    Option.some.inj (lookupZFromInterface.symm.trans lookupZ)
  have offsetXEq : offsetX = 0 :=
    instantiateGeneratedToken_injective 30 (by
      calc
        instantiateGeneratedToken 30 offsetX = binderX.token := tokenX.symm
        _ = 95 := congrArg Atom.token binderXEq
        _ = instantiateGeneratedToken 30 0 := by decide)
  have offsetZEq : offsetZ = 2 :=
    instantiateGeneratedToken_injective 30 (by
      calc
        instantiateGeneratedToken 30 offsetZ = binderZ.token := tokenZ.symm
        _ = 101 := congrArg Atom.token binderZEq
        _ = instantiateGeneratedToken 30 2 := by decide)
  let instantiation : BindingInstantiation := {
    freshBase := 30
    externalIdentity := fun slot => 3 * slot + 1
    rigidIdentities := []
    external_injective := by intro left right same; simp at same; omega
    external_source_class := by intro slot; simp; omega
    rigid_source_class := by intro identity member; simp at member
    external_rigid_disjoint := by intro slot identity member; simp at member
  }
  obtain ⟨bodyBinder, bodyOffset, bodyLookup, _bodyOffsetMember, bodyToken,
      _bodyOffsetBound, bodyRealized⟩ :=
    evidence.atom_body_reference_realizes_generated checked atomRows (by decide)
      instantiation (by simpa [instantiation] using freshEq.symm)
      ⟨"z", some 4, 610⟩ rfl (by simp)
  have bodyBinderEq : bodyBinder = ⟨"#%nlisp33", none, 101⟩ :=
    Option.some.inj (bodyLookup.symm.trans lookupZ)
  have bodyOffsetEq : bodyOffset = 2 :=
    instantiateGeneratedToken_injective evidence.fresh (by
      calc
        instantiateGeneratedToken evidence.fresh bodyOffset = bodyBinder.token := bodyToken.symm
        _ = 101 := congrArg Atom.token bodyBinderEq
        _ = instantiateGeneratedToken evidence.fresh 2 := by rw [freshEq]; decide)
  exact ⟨evidence, advanceEq, tokensEq, by
    simpa [instantiateGeneratedToken, freshToken] using tokensEq,
    lookupX, lookupZ, ⟨offsetX, offsetZ, offsetXEq, offsetZEq⟩,
    bodyBinder, bodyOffset, bodyLookup, bodyOffsetEq, by
      simpa [instantiation] using bodyRealized⟩

example : ∃ copiedCases,
    copyCasesWithMacros [] 19 9 [] [] 40 [defaultMatchCase] =
      some (copiedCases, 40) ∧
    defaultMatchOutput = .list (.atom defaultMatchHead ::
      .list [.atom {literalZ with origin := some 9}] :: copiedCases) := by
  have scrutineeCopied : copyWithMacros [] 19 9 [] [] 40
      (.list [.atom literalZ]) =
      some (.list [.atom {literalZ with origin := some 9}], 40) := by decide
  have bodyProfile : CounterAdvancingInitializerAt [] [] (.atom literalZ) 0 := by
    intro fuel origin renames fresh copied final accepted
    exact copyWithMacros_atom_keeps_counter [] fuel origin [] renames fresh
      literalZ copied final accepted
  have caseProfile : CounterAdvancingCasesAt [] [] [defaultMatchCase] 0 :=
    .emptyPattern (.atom literalZ) [] 0 0 bodyProfile .nil
  have accepted : copyWithMacros [] 20 9 [] [] 40 defaultMatchTree =
      some (defaultMatchOutput, 40) := by decide
  obtain ⟨copiedCases, casesCopied, outputShape, _finalCounter⟩ :=
    copyWithMacros_match_default_profiled_counter [] [] [] 9 40 19 defaultMatchHead
      [.atom literalZ] defaultMatchCase defaultMatchOutput
      (.list [.atom {literalZ with origin := some 9}]) 0 40
      (by rfl) (by decide) (by decide) scrutineeCopied caseProfile accepted
  exact ⟨copiedCases, casesCopied, outputShape⟩

example : ∃ copiedCases,
    copyCasesWithMacros [] 29 9 [] [] 40 [boundMatchCase, defaultMatchCase] =
      some (copiedCases, 41) ∧
    boundAndDefaultMatchOutput = .list (.atom defaultMatchHead ::
      .list [.atom {literalZ with origin := some 9}] :: copiedCases) ∧
    counterPreservingCaseTokens copiedCases = [125] := by
  let checked : CheckedMatchCaseSchedule [] [] [boundMatchCase, defaultMatchCase] :=
    (deriveMatchCaseSchedule [] [] [boundMatchCase, defaultMatchCase]).get (by decide)
  have checkedAdvance : checked.totalAdvance = 1 := by rfl
  have caseProfile : CounterAdvancingCasesAt [] []
      [boundMatchCase, defaultMatchCase] 1 := by
    rw [← checkedAdvance]
    exact checked.sources.counterAdvancingAt [] [] [boundMatchCase, defaultMatchCase]
      checked.totalAdvance
  have scrutineeCopied : copyWithMacros [] 29 9 [] [] 40
      (.list [.atom literalZ]) =
      some (.list [.atom {literalZ with origin := some 9}], 40) := by decide
  have accepted : copyWithMacros [] 30 9 [] [] 40 boundAndDefaultMatchTree =
      some (boundAndDefaultMatchOutput, 41) := by decide
  obtain ⟨copiedCases, casesCopied, outputShape, _finalCounter⟩ :=
    copyWithMacros_match_cases_profiled_counter [] [] [] 9 40 29 defaultMatchHead
      [.atom literalZ] boundMatchCase defaultMatchCase [] boundAndDefaultMatchOutput
      (.list [.atom {literalZ with origin := some 9}]) 1 41
      (by rfl) (by decide) (by decide) scrutineeCopied caseProfile accepted
  have scheduleOffsets : checked.offsets = [0] := by rfl
  have tokenEvidence := checked.copy_token_offsets casesCopied
  rw [scheduleOffsets] at tokenEvidence
  refine ⟨copiedCases, casesCopied, outputShape, ?_⟩
  simpa [instantiateGeneratedToken, freshToken] using tokenEvidence

example : (9, boundAndDefaultMatchRule) ∈ boundAndDefaultMatchRules ∧
    ∃ copiedCases,
      copyCasesWithMacros (macroNames boundAndDefaultMatchRules) 30 9 [] [] 40
        [boundMatchCase, defaultMatchCase] = some (copiedCases, 41) ∧
      boundAndDefaultMatchOutput = .list (.atom defaultMatchHead ::
        .list [.atom {literalZ with origin := some 9}] :: copiedCases) := by
  let macros := macroNames boundAndDefaultMatchRules
  let cases := [boundMatchCase, defaultMatchCase]
  have boundBodyProfile : CounterAdvancingInitializerAt macros [] matchPatternXRef 0 := by
    intro fuel origin renames fresh copied final accepted
    exact copyWithMacros_atom_keeps_counter macros fuel origin [] renames fresh
      matchPatternXRefAtom copied final accepted
  have defaultBodyProfile : CounterAdvancingInitializerAt macros [] (.atom literalZ) 0 := by
    intro fuel origin renames fresh copied final accepted
    exact copyWithMacros_atom_keeps_counter macros fuel origin [] renames fresh
      literalZ copied final accepted
  have caseProfile : CounterAdvancingCasesAt macros [] cases 1 :=
    .boundPattern constructorPattern [matchPatternX] matchPatternXRef [defaultMatchCase]
      0 0 boundBodyProfile
      (.emptyPattern (.atom literalZ) [] 0 0 defaultBodyProfile .nil)
  have matched : matchRule boundAndDefaultMatchRule loopCall =
      some (([] : Holes), boundAndDefaultMatchTree) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep boundAndDefaultMatchRules
      9 31 40 41 boundAndDefaultMatchRule loopCall boundAndDefaultMatchOutput = true := by
    decide
  have scrutineeCopied : copyWithMacros macros 30 9 [] [] 40
      (.list [.atom literalZ]) =
      some (.list [.atom {literalZ with origin := some 9}], 40) := by decide
  have result := checkStep_success_match_cases_profiled_counter boundAndDefaultMatchRules
    9 31 40 41 boundAndDefaultMatchRule loopCall boundAndDefaultMatchOutput []
    defaultMatchHead [.atom literalZ] boundMatchCase defaultMatchCase []
    (.list [.atom {literalZ with origin := some 9}]) 1 matched accepted
    (by rfl) (by decide) (by decide) scrutineeCopied caseProfile (by decide)
  simpa [show 31 - 1 = 30 by decide, show 40 + 1 = 41 by decide] using result

example : ∃ copiedCases,
    copyCasesWithMacros [] 19 9 [] [] 40 [defaultMatchCase, defaultMatchCase] =
      some (copiedCases, 40) ∧
    twoDefaultMatchOutput = .list (.atom defaultMatchHead ::
      .list [.atom {literalZ with origin := some 9}] :: copiedCases) := by
  have scrutineeCopied : copyWithMacros [] 19 9 [] [] 40
      (.list [.atom literalZ]) =
      some (.list [.atom {literalZ with origin := some 9}], 40) := by decide
  have bodyProfile : CounterAdvancingInitializerAt [] [] (.atom literalZ) 0 := by
    intro fuel origin renames fresh copied final accepted
    exact copyWithMacros_atom_keeps_counter [] fuel origin [] renames fresh
      literalZ copied final accepted
  have caseProfile : CounterAdvancingCasesAt [] []
      [defaultMatchCase, defaultMatchCase] 0 := by
    exact .emptyPattern (.atom literalZ) [defaultMatchCase] 0 0 bodyProfile
      (.emptyPattern (.atom literalZ) [] 0 0 bodyProfile .nil)
  have accepted : copyWithMacros [] 20 9 [] [] 40 twoDefaultMatchTree =
      some (twoDefaultMatchOutput, 40) := by decide
  obtain ⟨copiedCases, casesCopied, outputShape, _finalCounter⟩ :=
    copyWithMacros_match_cases_profiled_counter [] [] [] 9 40 19 defaultMatchHead
      [.atom literalZ] defaultMatchCase defaultMatchCase [] twoDefaultMatchOutput
      (.list [.atom {literalZ with origin := some 9}]) 0 40
      (by rfl) (by decide) (by decide) scrutineeCopied caseProfile accepted
  exact ⟨copiedCases, casesCopied, outputShape⟩

#print axioms copyManyWithMacros_reference_trees
#print axioms copyPatternWithMacros_atom_environment_reference_body
#print axioms copyPatternWithMacros_atom_environment_reference_body_shadowing
#print axioms copyPatternWithMacros_atom_selected_reference_body_shadowing
#print axioms copyPatternWithMacros_atom_selected_reference_body_token
#print axioms copyManyWithMacros_tree_success_structure
#print axioms copyWithMacros_tree_success_structure
#print axioms copyWithMacros_macro_call_success_structure
#print axioms checkStep_success_copy_structure
#print axioms checkStep_success_macro_call_structure
#print axioms copyWithMacros_macro_call_one_nested_argument
#print axioms checkStep_success_nested_macro_call_structure
#print axioms copyWithMacros_macro_call_chain_success_structure
#print axioms checkStep_success_macro_call_chain_structure
#print axioms copyWithMacros_dispatch_success_structure
#print axioms checkStep_success_dispatch_structure
#print axioms MacroAwareCopyTreeSafe.deriveRecursiveMacroCopySource_succeeds
#print axioms copyWithMacros_let_dispatch_success_structure
#print axioms CopierLetCopyEvidence.atom_body_reference_realizes_binding
#print axioms CopierLetCopyEvidence.atom_body_reference_realizes_generated
#print axioms CopierLetCopyEvidence.body_path_reference_realizes_generated
#print axioms checkStep_success_let_dispatch_structure
#print axioms copyBindingsWithMacros_atom_environment
#print axioms copyBindingsWithMacros_atom_environment_generated_lookup
#print axioms copyPatternWithMacros_atom_environment_shadowing_generated_lookup
#print axioms copyPatternWithMacros_atom_environment_shadowing_reference_realizes_generated
#print axioms copyWithMacros_match_default_profiled_counter
#print axioms checkStep_success_match_default_profiled_counter
#print axioms copyWithMacros_match_cases_profiled_counter
#print axioms checkStep_success_match_cases_profiled_counter

example :
    patternBinderStackLookup "x" [refX, refX] [generatedX, generatedY] =
      some (generatedY, 1) := by decide

example (patternCopies : List Atom) (finalRenames : Renames) (binder : Atom)
    (accepted : copyPatternWithMacros [] 12 [] [] 0
      ([Tree.atom refX, Tree.atom refX] : List Tree) =
        some (patternCopies.map Tree.atom, finalRenames, 2))
    (selected : patternBinderStackLookup "x" [refX, refX] patternCopies =
      some (binder, 1)) :
    ∃ copiedBody,
      copyWithMacros [] (referenceTreeFuel (.atom refX)) 9 [] finalRenames 2
        (.atom refX) = some (copiedBody, 2) ∧
      copiedBody = .atom ⟨binder.name, refX.origin, binder.token⟩ ∧
      binder.token = instantiateGeneratedToken 0 1 := by
  exact copyPatternWithMacros_atom_selected_reference_body_token
    [] 12 [] [] 0 9 [refX, refX] patternCopies (patternCopies.map Tree.atom)
    finalRenames "x" binder 1 refX selected rfl accepted rfl

private def caseYSource : Atom := ⟨"y", none, 2⟩
private def caseYsSource : Atom := ⟨"ys", none, 3⟩
private def caseYCopy : Atom := ⟨"#%nlisp7", none, 23⟩
private def caseYsCopy : Atom := ⟨"#%nlisp8", none, 26⟩
private def casePatternCopies : List Atom := [caseYCopy, caseYsCopy]
private def casePatternRenames : Renames :=
  [("ys", caseYsCopy), ("y", caseYCopy)]

example : copyPatternWithMacros [] 12 [] [] 6
      [.atom caseYSource, .atom caseYsSource] =
    some (casePatternCopies.map Tree.atom, casePatternRenames, 8) := by decide

example : ∃ copiedBody,
    copyWithMacros [] (referenceTreeFuel (.atom refY)) 9 [] casePatternRenames 8
      (.atom ⟨"ys", some 3, 11⟩) = some (copiedBody, 8) ∧
    copiedBody = .atom ⟨"#%nlisp8", some 3, 26⟩ := by
  have selected : patternBinderStackLookup "ys" [caseYSource, caseYsSource]
      casePatternCopies = some (caseYsCopy, 1) := by decide
  have accepted : copyPatternWithMacros [] 12 [] [] (4 + 2)
      [.atom caseYSource, .atom caseYsSource] =
        some (casePatternCopies.map Tree.atom, casePatternRenames, 4 + 2 + 2) := by
    decide
  have shifted := copyPatternWithMacros_atom_case_body_reference_shifted_token
    [] 12 [] [] 4 2 9 [caseYSource, caseYsSource] casePatternCopies
    (casePatternCopies.map Tree.atom) casePatternRenames "ys" caseYsCopy 1
    ⟨"ys", some 3, 11⟩ selected rfl accepted rfl 3 (by decide)
  simpa [instantiateGeneratedToken, freshToken] using shifted

#print axioms copyPatternWithMacros_atom_case_body_reference_shifted_token

private def proofTwoCaseSources : List Tree :=
  [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"x", none, 1⟩,
      .atom ⟨"xs", none, 1⟩], .atom ⟨"first", none, 1⟩],
    .list [.list [.atom ⟨"Cons", none, 2⟩, .atom caseYSource,
      .atom caseYsSource], .atom ⟨"ys", some 3, 11⟩]]

private def proofTwoCaseChecked : CheckedMatchCaseSchedule [] [] proofTwoCaseSources :=
  (deriveMatchCaseSchedule [] [] proofTwoCaseSources).get (by decide)

private def proofTwoCaseOutputs : List Tree :=
  [.list [.list [.atom ⟨"Cons", none, 1⟩,
      .atom ⟨"#%nlisp5", none, 17⟩, .atom ⟨"#%nlisp6", none, 20⟩],
      .atom ⟨"first", some 0, 1⟩],
    .list [.list [.atom ⟨"Cons", none, 2⟩, .atom caseYCopy,
      .atom caseYsCopy], .atom ⟨"#%nlisp8", some 3, 26⟩]]

example : copyCasesWithMacros [] 24 0 [] [] 4 proofTwoCaseSources =
    some (proofTwoCaseOutputs, 8) := by decide

example : ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
    (patternFuel : Nat) (localNames : Renames) (copiedParameters : List Tree)
    (afterPattern : Nat) (copiedBody : Tree) (afterBody : Nat)
    (patternNameList : List String),
    proofTwoCaseSources.get? 1 = some (.list [.list (constructor :: parameters), body]) ∧
    proofTwoCaseOutputs.get? 1 =
      some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
    2 = parameters.length ∧
    patternNames parameters = some patternNameList ∧
    copyPatternWithMacros [] patternFuel [] [] (4 + 2) parameters =
      some (copiedParameters, localNames, afterPattern) ∧
    copyWithMacros [] patternFuel 0 [] localNames afterPattern body =
      some (copiedBody, afterBody) := by
  have accepted : copyCasesWithMacros [] (22 + proofTwoCaseSources.length)
      0 [] [] 4 proofTwoCaseSources = some (proofTwoCaseOutputs, 8) := by decide
  exact copyCasesWithMacros_profile_extract_bound_pattern proofTwoCaseChecked.sources
    22 0 4 8 [] proofTwoCaseOutputs 1 2 2 accepted (by decide) (by decide) (by decide)

#print axioms copyCasesWithMacros_profile_extract_bound_pattern
#print axioms copyCasesWithMacros_profile_extract_bound_pattern_atoms
#print axioms copyWithMacros_atom_fuel_irrelevant
#print axioms copyPatternWithMacros_atom_case_body_reference_shifted_token_at_fuel
#print axioms copyCasesWithMacros_profile_selected_body_atom_token
#print axioms patternNames_success_atom_list
#print axioms treeAtomList_injective

example : ∃ atoms : List Atom,
    [Tree.atom caseYSource, Tree.atom caseYsSource] = atoms.map Tree.atom ∧
    ["y", "ys"] = atoms.map Atom.name := by
  exact patternNames_success_atom_list (by decide)

example (atoms : List Atom)
    (mapped : List.map Tree.atom atoms =
      [Tree.atom caseYSource, Tree.atom caseYsSource]) :
    atoms = [caseYSource, caseYsSource] := by
  apply treeAtomList_injective
  simpa using mapped

example : copyWithMacros [] 1 0 [] [("ys", caseYsCopy)] 8
      (.atom (⟨"ys", some 3, 11⟩ : Atom)) =
    copyWithMacros [] 12 0 [] [("ys", caseYsCopy)] 8
      (.atom (⟨"ys", some 3, 11⟩ : Atom)) := by
  exact copyWithMacros_atom_fuel_irrelevant [] 1 12 0 [] [("ys", caseYsCopy)]
    8 ⟨"ys", some 3, 11⟩ (by decide) (by decide)

example :
    lookup "x" (patternBinderRenamePairs [refX, refX] [generatedX, generatedY]) =
      some generatedY := by decide

example : ∃ binder offset,
    patternBinderStackLookup "x" [refX, refX]
      [{generatedX with token := 5}, {generatedY with token := 8}] =
        some (binder, offset) ∧
    offset = 1 ∧ binder.token = instantiateGeneratedToken 0 offset := by
  obtain ⟨binder, offset, selected, _bound, token⟩ :=
    patternBinderStackLookup_token_offset "x" [refX, refX]
    [{generatedX with token := 5}, {generatedY with token := 8}] 0
      (by decide) (by decide) (by decide)
  have offsetEq := congrArg Prod.snd (Option.some.inj selected)
  exact ⟨binder, offset, selected, by simpa using offsetEq.symm, token⟩

example :
    ∃ (item : GeneratedBindingMetadata) (copiedCases : List Tree) (copiedBody : Tree)
      (patternAtoms copiedAtoms : List Atom),
      [⟨"x", .integer, [0]⟩].get? 0 = some item ∧
      item.type = .integer ∧ item.scopePath = [0] ∧
      (⟨0, "x", .integer, [0]⟩ : GeneratedBinding).offset = 0 ∧
      (⟨0, "x", .integer, [0]⟩ : GeneratedBinding).name = "x" ∧
      (⟨0, "x", .integer, [0]⟩ : GeneratedBinding).type = item.type ∧
      (⟨0, "x", .integer, [0]⟩ : GeneratedBinding).scopePath = item.scopePath ∧
      boundAndDefaultMatchOutput = .list (.atom defaultMatchHead ::
        .list [.atom {literalZ with origin := some 9}] :: copiedCases) ∧
      Expands boundAndDefaultMatchRules loopCall boundAndDefaultMatchOutput ∧
      patternBinderStackLookup "x" patternAtoms copiedAtoms =
        some (⟨"#%nlisp41", none, 125⟩, 0) ∧
      copiedBody = .atom ⟨"#%nlisp41", some 2, 125⟩ := by
  let macros := macroNames boundAndDefaultMatchRules
  let cases := [boundMatchCase, defaultMatchCase]
  let checked : CheckedMatchCaseSchedule macros [] cases :=
    (deriveMatchCaseSchedule macros [] cases).get (by decide)
  let result : BindingInterface :=
    materializeCheckedMatchBindingInterface emptyProfileInterface checked
      (.option .integer) [] |>.get (by decide)
  have metadata : extractTypedMatchMetadataFromSources (.option .integer) []
      checked.sources 0 = some [⟨"x", .integer, [0]⟩] := by
    simp [extractTypedMatchMetadataFromSources, checked, deriveMatchCaseSchedule,
      boundMatchCase, matchPatternX, constructorPattern, matchPatternBinderName?,
      typedPatternBinderTypes?, pairGeneratedBindingMetadata]
  have sourceNames : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some ["x"] := by decide
  have caseNames : extractTypedMatchCaseBinderNamesFromSources checked.sources 0 =
      some ["x"] := by decide
  have materialized : materializeCheckedMatchBindingInterface emptyProfileInterface
      checked (.option .integer) [] = some result := by simp [result]
  have matched : matchRule boundAndDefaultMatchRule loopCall =
      some (([] : Holes), boundAndDefaultMatchTree) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep boundAndDefaultMatchRules
      9 31 40 41 boundAndDefaultMatchRule loopCall boundAndDefaultMatchOutput = true := by
    decide
  have scrutineeCopied : copyWithMacros macros 30 9 [] [] 40
      (.list [.atom literalZ]) =
      some (.list [.atom {literalZ with origin := some 9}], 40) := by decide
  have checkedResult := checkStep_success_match_selected_token_typed_descriptor
    emptyProfileInterface result boundAndDefaultMatchRules 9 31 40 41
    boundAndDefaultMatchRule loopCall boundAndDefaultMatchOutput [] defaultMatchHead
    [.atom literalZ] boundMatchCase defaultMatchCase []
    (.list [.atom {literalZ with origin := some 9}]) checked (.option .integer) []
    [⟨"x", .integer, [0]⟩] ["x"] ["x"] 0 1 0 0 metadata sourceNames caseNames
    (by decide) (by decide) (by decide) materialized matched accepted (by rfl)
    (by decide) (by decide) scrutineeCopied (by decide) 28 (by decide)
    (by decide) "x" matchPatternXRefAtom (by rfl)
  rcases checkedResult with ⟨_member, semanticExpansion, copiedCases, constructor, parameters,
    body, copiedParameters,
    copiedBody, patternAtoms, copiedAtoms, outputShape, sourceAt,
    outputAt, sourceAtomShape, copiedAtomShape, selectedResults⟩
  have sourceAtomsExact : patternAtoms = [⟨"x", none, 502⟩] := by
    have h := sourceAt
    simp [boundMatchCase] at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom patternAtoms =
        List.map Tree.atom [⟨"x", none, 502⟩] := by
      rw [← sourceAtomShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have copiedAtomsExact : copiedAtoms = [⟨"#%nlisp41", none, 125⟩] := by
    have casesEq : copiedCases =
        [.list [.list [constructorPattern, .atom ⟨"#%nlisp41", none, 125⟩],
          .atom ⟨"#%nlisp41", some 2, 125⟩],
         .list [.list [], .atom {literalZ with origin := some 9}]] := by
      have h := outputShape
      simp [boundAndDefaultMatchOutput] at h
      exact h.symm
    have h := outputAt
    rw [casesEq] at h
    simp at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom copiedAtoms =
        List.map Tree.atom [⟨"#%nlisp41", none, 125⟩] := by
      rw [← copiedAtomShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have selected : patternBinderStackLookup "x" patternAtoms copiedAtoms =
      some (⟨"#%nlisp41", none, 125⟩, 0) := by
    rw [sourceAtomsExact, copiedAtomsExact]
    decide
  have binderAt : result.generated.binders.get? 0 =
      some ⟨0, "x", .integer, [0]⟩ := by decide
  obtain ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, token⟩ :=
    selectedResults ⟨"#%nlisp41", none, 125⟩ 0 ⟨0, "x", .integer, [0]⟩
      selected binderAt
  have bodyShape : body = .atom matchPatternXRefAtom := by
    have h := sourceAt
    simp [boundMatchCase] at h
    rcases h with ⟨_, bodyAt⟩
    exact bodyAt.symm
  have copiedBodyShape : copiedBody = .atom ⟨"#%nlisp41", some 2, 125⟩ := by
    simpa [instantiateGeneratedToken, freshToken] using token bodyShape
  have outputShapeExact : boundAndDefaultMatchOutput =
      .list (.atom defaultMatchHead ::
        .list [.atom {literalZ with origin := some 9}] :: copiedCases) := outputShape
  exact ⟨item, copiedCases, copiedBody, patternAtoms, copiedAtoms,
    itemAt, typeEq.symm, scopeEq.symm, offsetEq, nameEq, typeEq, scopeEq,
    outputShapeExact, semanticExpansion, selected, copiedBodyShape⟩

example : ∃ copied : Tree,
    NLisp.CExpansion.treeAtPath nestedBoundAndDefaultMatchOutput
      [2, 1, 0, 0] = some copied ∧
    copied = .atom ⟨"#%nlisp41", some 2, 125⟩ ∧
    NLisp.CExpansion.treeAtPath
      (.list [.list [.atom ⟨"#%nlisp41", some 2, 125⟩]]) [0, 0] =
        some (.atom ⟨"#%nlisp41", some 2, 125⟩) := by
  let macros := macroNames nestedBoundAndDefaultMatchRules
  let cases := [nestedBoundMatchCase, defaultMatchCase]
  let checked : CheckedMatchCaseSchedule macros [] cases :=
    (deriveMatchCaseSchedule macros [] cases).get (by decide)
  let result : BindingInterface :=
    materializeCheckedMatchBindingInterface emptyProfileInterface checked
      (.option .integer) [] |>.get (by decide)
  have metadata : extractTypedMatchMetadataFromSources (.option .integer) []
      checked.sources 0 = some [⟨"x", .integer, [0]⟩] := by
    simp [extractTypedMatchMetadataFromSources, checked, deriveMatchCaseSchedule,
      nestedBoundMatchCase, matchPatternX, constructorPattern, matchPatternBinderName?,
      typedPatternBinderTypes?, pairGeneratedBindingMetadata]
  have sourceNames : extractTypedMatchBinderNamesFromSources checked.sources 0 =
      some ["x"] := by decide
  have caseNames : extractTypedMatchCaseBinderNamesFromSources checked.sources 0 =
      some ["x"] := by decide
  have materialized : materializeCheckedMatchBindingInterface emptyProfileInterface
      checked (.option .integer) [] = some result := by simp [result]
  have matched : matchRule nestedBoundAndDefaultMatchRule loopCall =
      some (([] : Holes), nestedBoundAndDefaultMatchTree) := by decide
  have accepted : NLisp.ExpansionCertificate.checkStep nestedBoundAndDefaultMatchRules
      9 43 40 41 nestedBoundAndDefaultMatchRule loopCall
      nestedBoundAndDefaultMatchOutput = true := by decide
  have scrutineeCopied : copyWithMacros macros 42 9 [] [] 40
      (.list [.atom literalZ]) =
      some (.list [.atom {literalZ with origin := some 9}], 40) := by decide
  have checkedResult := checkStep_success_match_selected_path_typed_descriptor
    emptyProfileInterface result nestedBoundAndDefaultMatchRules 9 43 40 41
    nestedBoundAndDefaultMatchRule loopCall nestedBoundAndDefaultMatchOutput []
    defaultMatchHead [.atom literalZ] nestedBoundMatchCase defaultMatchCase []
    (.list [.atom {literalZ with origin := some 9}]) checked (.option .integer) []
    [⟨"x", .integer, [0]⟩] ["x"] ["x"] 0 1 0 0 metadata sourceNames caseNames
    (by decide) (by decide) (by decide) materialized matched accepted (by rfl)
    (by decide) (by decide) scrutineeCopied (by decide) 40 (by decide) (by decide)
    "x"
  rcases checkedResult with ⟨_member, _semantic, copiedCases, constructor,
    parameters, body, copiedParameters, copiedBody, patternAtoms,
    copiedAtoms, outputShape, sourceAt, outputAt, sourceShape,
    copiedShape, selectedResults⟩
  have patternAtomsExact : patternAtoms = [⟨"x", none, 502⟩] := by
    have h := sourceAt
    simp [nestedBoundMatchCase] at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom patternAtoms =
        List.map Tree.atom [⟨"x", none, 502⟩] := by
      rw [← sourceShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have copiedAtomsExact : copiedAtoms = [⟨"#%nlisp41", none, 125⟩] := by
    have casesEq : copiedCases =
        [.list [.list [constructorPattern, .atom ⟨"#%nlisp41", none, 125⟩],
          .list [.list [.atom ⟨"#%nlisp41", some 2, 125⟩]]],
         .list [.list [], .atom {literalZ with origin := some 9}]] := by
      have h := outputShape
      simp [nestedBoundAndDefaultMatchOutput] at h
      exact h.symm
    have h := outputAt
    rw [casesEq] at h
    simp at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom copiedAtoms =
        List.map Tree.atom [⟨"#%nlisp41", none, 125⟩] := by
      rw [← copiedShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have selected : patternBinderStackLookup "x" patternAtoms copiedAtoms =
      some (⟨"#%nlisp41", none, 125⟩, 0) := by
    rw [patternAtomsExact, copiedAtomsExact]
    decide
  have binderAt : result.generated.binders.get? 0 =
      some ⟨0, "x", .integer, [0]⟩ := by decide
  have bodyShape : body = nestedBoundMatchBody := by
    have h := sourceAt
    simp [nestedBoundMatchCase] at h
    rcases h with ⟨_, bodyAt⟩
    exact bodyAt.symm
  have bodySafe : PatternReferenceTreeSafe macros patternAtoms body := by
    rw [patternAtomsExact, bodyShape]
    simp [PatternReferenceTreeSafe, nestedBoundMatchBody, matchPatternXRefAtom,
      counterNeutralListHead, macros, nestedBoundAndDefaultMatchRules,
      nestedBoundAndDefaultMatchRule] <;> decide
  have atPath : NLisp.CExpansion.treeAtPath body [0, 0] =
      some (.atom matchPatternXRefAtom) := by
    rw [bodyShape]
    rfl
  obtain ⟨_, _, _, _, _, _, selectedPath⟩ :=
    selectedResults ⟨"#%nlisp41", none, 125⟩ 0 ⟨0, "x", .integer, [0]⟩
      selected binderAt
  have nestedBodyPath := selectedPath [0, 0] matchPatternXRefAtom rfl bodySafe atPath
  have copiedShapeForBody : copiedBody =
      .list [.list [.atom ⟨"#%nlisp41", some 2, 125⟩]] := by
    have casesEq : copiedCases =
        [.list [.list [constructorPattern, .atom ⟨"#%nlisp41", none, 125⟩],
          .list [.list [.atom ⟨"#%nlisp41", some 2, 125⟩]]],
         .list [.list [], .atom {literalZ with origin := some 9}]] := by
      have h := outputShape
      simp [nestedBoundAndDefaultMatchOutput] at h
      exact h.symm
    have row := outputAt
    rw [casesEq] at row
    simp at row
    rcases row with ⟨⟨_, parametersAt⟩, bodyAt⟩
    exact bodyAt.symm
  have outputPath : NLisp.CExpansion.treeAtPath nestedBoundAndDefaultMatchOutput
      [2, 1, 0, 0] = some (.atom ⟨"#%nlisp41", some 2, 125⟩) := by decide
  have nestedBodyPathExpected : NLisp.CExpansion.treeAtPath copiedBody [0, 0] =
      some (.atom ⟨"#%nlisp41", some 2, 125⟩) := by
    simpa [copiedShapeForBody, instantiateGeneratedToken, freshToken] using nestedBodyPath
  exact ⟨.atom ⟨"#%nlisp41", some 2, 125⟩, outputPath, rfl,
    by simpa [copiedShapeForBody] using nestedBodyPathExpected⟩

#print axioms checkStep_success_match_selected_token_typed_descriptor
#print axioms copyCasesWithMacros_profile_selected_path_typed_descriptor
#print axioms checkStep_success_match_selected_path_typed_descriptor
#print axioms copyCasesWithMacros_profile_selected_body_path_token
