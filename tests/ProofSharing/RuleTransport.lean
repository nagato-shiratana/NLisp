import NLisp.ProofSharing.ReferenceTree
import NLisp.ProofSharing.RuleTransport
import NLisp.ProofSharing.T1Composition

open NLisp.CMacroCopy NLisp.ProofSharing

example : ∃ copied index offset,
    patternBinderCopyLookup "y" [⟨"x", none, 1⟩, ⟨"y", none, 2⟩]
      [⟨"#%nlisp5", none, 17⟩, ⟨"#%nlisp8", none, 26⟩] = some copied ∧
    ([⟨"#%nlisp5", none, 17⟩, ⟨"#%nlisp8", none, 26⟩] : List Atom).get? index =
      some copied ∧
    ([0, 3] : List Nat).get? index = some offset ∧ offset ∈ [0, 3] ∧
    copied.token = instantiateGeneratedToken 4 offset := by
  apply patternBinderCopyLookup_profiled_token_offset_index
    "y" [⟨"x", none, 1⟩, ⟨"y", none, 2⟩]
    [⟨"#%nlisp5", none, 17⟩, ⟨"#%nlisp8", none, 26⟩] [0, 3] 4
  · rfl
  · rfl
  · decide
  · decide

private def orderedMatchParameters : List AbstractTree :=
  [.atom ⟨"x", none, .rigid 900⟩, .atom ⟨"y", none, .rigid 901⟩]

private def orderedMatchArguments : List AbstractTree :=
  [.atom ⟨"left", none, .external 0⟩,
    .list [.atom ⟨"right", none, .external 1⟩]]

private def orderedMatchHoles : List (String × AbstractTree) :=
  [("x", .atom ⟨"left", none, .external 0⟩),
    ("y", .list [.atom ⟨"right", none, .external 1⟩])]

private def typedTwoSlotInterface : BindingInterface :=
  { ruleDependencies := []
    holeContracts := [⟨0, .integer⟩, ⟨1, .list .integer⟩]
    externalBindings := []
    rigidBindings := []
    generated := ⟨0, []⟩
    inputTypes := [.integer, .list .integer]
    outputType := .integer }

private def typedTwoSlotContract : NLisp.TypedExpansion.MacroContract
    [.integer, .list .integer] .integer :=
  ⟨.int 7⟩

private def typedCaptureEnvironment :
    NLisp.MacroContractPreservation.TypedHoleEnvironment [] := []

private def typedBooleanArguments : List NLisp.CMacroCopy.Tree :=
  [.atom ⟨"true", none, 70⟩, .atom ⟨"false", none, 71⟩]

example : TypedArgumentReads typedCaptureEnvironment typedBooleanArguments
    [⟨.boolean, .bool true⟩, ⟨.boolean, .bool false⟩] := by
  have falseNotTrue : "false" ≠ "true" := by decide
  apply TypedArgumentReads.of_readTypedArguments
  simp [readTypedArguments, typedBooleanArguments,
    NLisp.MacroContractPreservation.readTyped,
    NLisp.TypedExpansion.Expr.erase, falseNotTrue]

example : ∃ expr : NLisp.TypedExpansion.Expr [] .boolean,
    NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment
      (.atom ⟨"false", none, 71⟩) =
        some (Sigma.mk .boolean expr) ∧
    expr.erase = NLisp.TypedExpansion.Term.bool false := by
  have reads : TypedArgumentReads typedCaptureEnvironment typedBooleanArguments
      [⟨.boolean, .bool true⟩, ⟨.boolean, .bool false⟩] := by
    have falseNotTrue : "false" ≠ "true" := by decide
    apply TypedArgumentReads.of_readTypedArguments
    simp [readTypedArguments, typedBooleanArguments,
      NLisp.MacroContractPreservation.readTyped,
      NLisp.TypedExpansion.Expr.erase, falseNotTrue]
  have treeAt : typedBooleanArguments.get? 1 =
      some (.atom ⟨"false", none, 71⟩) := by decide
  let slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term) :=
    [⟨.boolean, .bool true⟩, ⟨.boolean, .bool false⟩]
  have slotAt : slots.get? 1 = some (Sigma.mk .boolean
      (NLisp.TypedExpansion.Term.bool false)) := by simp [slots]
  exact TypedArgumentReads.get?_read typedCaptureEnvironment typedBooleanArguments
    slots reads 1 (.atom ⟨"false", none, 71⟩) .boolean
    (.bool false) treeAt slotAt

example {Γ : List NLisp.TypedExpansion.Ty}
    (environment : NLisp.MacroContractPreservation.TypedHoleEnvironment Γ)
    (trees : List NLisp.CMacroCopy.Tree)
    (slots : List (Σ type : NLisp.TypedExpansion.Ty,
      NLisp.TypedExpansion.Term))
    (reads : TypedArgumentReads environment trees slots)
    (index : Nat) (tree : NLisp.CMacroCopy.Tree)
    (type : NLisp.TypedExpansion.Ty) (variableIndex : Nat)
    (treeAt : trees.get? index = some tree)
    (slotAt : slots.get? index = some ⟨type, .var variableIndex⟩) :
    ∃ value : NLisp.TypedExpansion.Var Γ type,
      NLisp.MacroContractPreservation.readTyped environment tree =
        some ⟨type, .var value⟩ ∧ value.index = variableIndex :=
  TypedArgumentReads.get?_variable_read environment trees slots reads index
    tree type variableIndex treeAt slotAt

/-- A type-only interface cannot identify the invocation's Boolean value.
The reader evidence rejects a different term even though both terms have the
same contract type. -/
private theorem trueCaptureCannotReadFalse :
    ¬ TypedCaptureReads typedCaptureEnvironment
      [("x", .atom ⟨"true", none, 42⟩)] [⟨.boolean, .bool false⟩] := by
  intro reads
  cases reads with
  | cons read erase tail =>
      have pairEq :
          (⟨NLisp.TypedExpansion.Ty.boolean,
            NLisp.TypedExpansion.Expr.bool true⟩ :
              Σ type, NLisp.TypedExpansion.Expr [] type) =
            ⟨.boolean, _⟩ := by
        simpa [NLisp.MacroContractPreservation.readTyped] using read
      have erasedEq := congrArg
        (fun value : Σ type, NLisp.TypedExpansion.Expr [] type => value.2.erase)
        pairEq
      have contradiction : NLisp.TypedExpansion.Term.bool true = .bool false := by
        simpa [NLisp.TypedExpansion.Expr.erase] using erasedEq.trans erase
      cases contradiction

private def typedCaptureTree : NLisp.CMacroCopy.Tree :=
  .atom ⟨"true", none, 17⟩

private def typedCaptureInterface : BindingInterface :=
  { ruleDependencies := []
    holeContracts := [⟨0, .boolean⟩]
    externalBindings := []
    rigidBindings := []
    generated := ⟨0, []⟩
    inputTypes := [.boolean]
    outputType := .boolean }

private def typedCaptureContract : NLisp.TypedExpansion.MacroContract
    [.boolean] .boolean :=
  ⟨.bool false⟩

private def typedCaptureStep :
    NLisp.MacroContractPreservation.TypedMacroStep [] [.boolean] .boolean :=
  { contract := ⟨.var .zero⟩
    substitution := fun v => match v with
      | .zero => .bool true }

private def typedInputMacroHead : NLisp.CMacroCopy.Atom := ⟨"m", none, 40⟩
private def typedInputParameter : NLisp.CMacroCopy.Atom := ⟨"x", none, 41⟩
private def typedInputArgument : NLisp.CMacroCopy.Tree :=
  .atom ⟨"true", none, 42⟩
private def typedInputRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom typedInputMacroHead, .atom typedInputParameter],
    .atom typedInputMacroHead, .atom typedInputMacroHead, .atom typedInputParameter]
private def typedInputCall : NLisp.CMacroCopy.Tree :=
  .list [.atom typedInputMacroHead, typedInputArgument]
private def typedInputRules : List (Nat × NLisp.CMacroCopy.Tree) :=
  [(0, typedInputRule)]
private def typedInputSubstitution :
    NLisp.TypedExpansion.Sub [.boolean] [] :=
  fun value => match value with
    | .zero => .bool true
private def typedInputSlots :
    List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term) :=
  [⟨.boolean, .bool true⟩]
private def typedInputStepValue : NLisp.MacroContractPreservation.CTypedStep
    typedInputRules (fun _ _ => True) [] [] [.boolean] .boolean :=
  { origin := 0
    fuel := 1
    fresh := 0
    final := 0
    rule := typedInputRule
    input := typedInputCall
    output := typedInputArgument
    template := .atom typedInputParameter
    holes := [("x", typedInputArgument)]
    member := by simp [typedInputRules]
    matched := by decide
    copied := by decide
    typed :=
      { contract := ⟨(.bool false : NLisp.TypedExpansion.Expr [.boolean] .boolean)⟩
        substitution := typedInputSubstitution }
    output_corresponds := trivial
    duplicatedHole := none
    freshBinder := .noFreshBinder
      { source_valid := by decide
        target_valid := by decide
        rename := fun value => by cases value
        preserves := by intro type value; cases value } }

private def typedInputBadSubstitution :
    NLisp.TypedExpansion.Sub [.boolean] [] := fun value =>
      match value with
      | .zero => .bool false

/-- CTypedStep currently records only output correspondence. Without an input
substitution witness, the same checked Boolean interface and successful C
match can coexist with a different Boolean substitution image. -/
private def typedInputBadStep : NLisp.MacroContractPreservation.CTypedStep
    typedInputRules (fun _ _ => True) [] [] [.boolean] .boolean :=
  { typedInputStepValue with
    typed :=
      { contract := typedInputStepValue.typed.contract
        substitution := typedInputBadSubstitution }
    output_corresponds := trivial
    duplicatedHole := none }

example : typedInputBadStep.input = typedInputStepValue.input ∧
    typedInputBadStep.matched = typedInputStepValue.matched ∧
    typedInputBadStep.copied = typedInputStepValue.copied ∧
    typedInputBadStep.holes = typedInputStepValue.holes ∧
    typedCaptureInterface.checkMacroContract typedInputBadStep.typed.contract = true ∧
    ¬ TypedCaptureReads typedCaptureEnvironment typedInputBadStep.holes
      (typedSubstitutionSlots [.boolean] typedInputBadStep.typed.substitution) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, ?_⟩
  simpa [typedInputBadStep, typedInputBadSubstitution, typedInputStepValue,
    typedInputArgument, typedSubstitutionSlots,
    NLisp.TypedExpansion.Expr.erase] using trueCaptureCannotReadFalse

#print axioms trueCaptureCannotReadFalse

private def typedInputReads : TypedArgumentReads typedCaptureEnvironment
    [typedInputArgument] typedInputSlots := by
  refine .cons (expr := (.bool true : NLisp.TypedExpansion.Expr [] .boolean))
    ?_ ?_ .nil
  · simp [NLisp.MacroContractPreservation.readTyped, typedInputArgument]
  · rfl

example : TypedCaptureReads typedCaptureEnvironment typedInputStepValue.holes
    typedInputSlots := by
  simpa [typedInputSlots, typedInputSubstitution] using
    (CTypedStep.matched_input_arguments_preserve_typed_reads typedInputStepValue
      typedCaptureEnvironment typedInputMacroHead typedInputMacroHead
      [.atom typedInputParameter] [typedInputArgument]
      (.atom typedInputMacroHead) (.atom typedInputMacroHead)
      rfl rfl rfl typedInputReads)

example : TypedCaptureReads typedCaptureEnvironment typedInputStepValue.holes
    (typedSubstitutionSlots [.boolean] typedInputStepValue.typed.substitution) := by
  apply CTypedStep.matched_single_input_read_preserves_typed_reads
    typedInputStepValue typedCaptureEnvironment typedInputMacroHead
    typedInputMacroHead [.atom typedInputParameter] typedInputArgument
    (.atom typedInputMacroHead) (.atom typedInputMacroHead) rfl rfl rfl
    (.bool true)
  · simp [NLisp.MacroContractPreservation.readTyped, typedInputArgument]
  · rfl

example : TypedCaptureReads typedCaptureEnvironment typedInputStepValue.holes
    (typedSubstitutionSlots [.boolean] typedInputStepValue.typed.substitution) := by
  have readerAccepted : readTypedArguments typedCaptureEnvironment
      [typedInputArgument] = some [⟨.boolean, .bool true⟩] := by
    simp [readTypedArguments, typedInputArgument,
      NLisp.MacroContractPreservation.readTyped,
      NLisp.TypedExpansion.Expr.erase]
  have slotsAgree : readTypedArguments typedCaptureEnvironment
      [typedInputArgument] = some
        (typedSubstitutionSlots [.boolean] typedInputStepValue.typed.substitution) := by
    simpa [typedInputStepValue, typedInputSubstitution, typedSubstitutionSlots,
      NLisp.TypedExpansion.Expr.erase]
      using readerAccepted
  exact CTypedStep.matched_input_reader_results_preserve_typed_reads
    typedInputStepValue typedCaptureEnvironment typedInputMacroHead
    typedInputMacroHead [.atom typedInputParameter] [typedInputArgument]
    (.atom typedInputMacroHead) (.atom typedInputMacroHead) rfl rfl rfl
    slotsAgree

#print axioms CTypedStep.matched_input_arguments_preserve_typed_reads
#print axioms CTypedStep.matched_single_input_read_preserves_typed_reads
#print axioms TypedArgumentReads.of_readTypedArguments
#print axioms CTypedStep.matched_input_reader_results_preserve_typed_reads
#print axioms BindingInterface.matchedCaptures_preserve_reader_results

private def checkedTypedRule : NLisp.CMacroCopy.Tree :=
  .list [.list [.atom ⟨"m", none, 40⟩, .atom ⟨"x", none, 41⟩],
    .list [.list [.atom ⟨"x", none, 42⟩,
      .list [.atom ⟨"Syntax", none, 43⟩, .atom ⟨"Boolean", none, 44⟩]]],
    .list [.atom ⟨"Syntax", none, 45⟩, .atom ⟨"Boolean", none, 46⟩],
    .atom ⟨"x", none, 47⟩]

private def checkedTypedInfo : TypedRuleContractInfo :=
  { macroName := "m"
    parameterNames := ["x"]
    inputContracts := [("x", .boolean)]
    inputNames := ["x"]
    inputTypes := [.boolean]
    outputType := .boolean
    templateBody := .atom ⟨"x", none, 47⟩
    inputNamesFromContracts := rfl
    inputTypesFromContracts := rfl
    inputNamesAgree := rfl
    parameterNamesUnique := by decide }

private def checkedTypedDependency : RuleDependency :=
  ⟨7, "m", 1, checkedTypedRule⟩

private def checkedTypedInterface : BindingInterface :=
  { ruleDependencies := [checkedTypedDependency]
    holeContracts := [⟨0, .boolean⟩]
    externalBindings := []
    rigidBindings := []
    generated := ⟨0, []⟩
    inputTypes := [.boolean]
    outputType := .boolean }

private def checkedTypedContract : NLisp.TypedExpansion.MacroContract
    [.boolean] .boolean :=
  ⟨.var .zero⟩

private def checkedTypedParameters : List NLisp.CMacroCopy.Tree :=
  [.atom ⟨"x", none, 48⟩]

private def checkedTypedHoles : List (String × NLisp.CMacroCopy.Tree) :=
  [("x", typedCaptureTree)]

private def namedTypedParameters : List (String × NLisp.TypedExpansion.Ty) :=
  [("x", .boolean), ("y", .integer)]

private def integerParameterRows : List (String × NLisp.TypedExpansion.Ty) :=
  [("x", .integer), ("y", .integer)]

private def integerPairSubstitution :
    NLisp.TypedExpansion.Sub [.integer, .integer] [] :=
  fun v => match v with
    | .zero => .int 2
    | .succ .zero => .int 3

private def integerPairHoles : NLisp.CMacroCopy.Holes :=
  [("x", .atom ⟨"2", none, 60⟩), ("y", .atom ⟨"3", none, 61⟩)]

private def integerPairArguments : List NLisp.CMacroCopy.Tree :=
  [.atom ⟨"2", none, 60⟩, .atom ⟨"3", none, 61⟩]

private def integerPairSlots :
    List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term) :=
  [⟨.integer, .int 2⟩, ⟨.integer, .int 3⟩]

private def integerPairReads :
    TypedCaptureReads typedCaptureEnvironment integerPairHoles integerPairSlots :=
  .cons rfl rfl (.cons rfl rfl .nil)

private def integerPairArgumentReads :
    TypedArgumentReads typedCaptureEnvironment integerPairArguments integerPairSlots :=
  .cons rfl rfl (.cons rfl rfl .nil)

private def checkedIntegerInfo : TypedRuleContractInfo :=
  { macroName := "m"
    parameterNames := ["x"]
    inputContracts := [("x", .integer)]
    inputNames := ["x"]
    inputTypes := [.integer]
    outputType := .integer
    templateBody := .atom ⟨"x", none, 63⟩
    inputNamesFromContracts := rfl
    inputTypesFromContracts := rfl
    inputNamesAgree := rfl
    parameterNamesUnique := by decide }

private def integerInvocationSubstitution :
    NLisp.TypedExpansion.Sub [.integer] [] :=
  fun v => match v with
    | .zero => .int 2

private def integerInvocationHoles : NLisp.CMacroCopy.Holes :=
  [("x", .atom ⟨"2", none, 60⟩)]

example : ∃ occurrence : TypedIntegerParameterOccurrence []
    checkedIntegerInfo.inputContracts typedCaptureEnvironment
    integerInvocationHoles integerInvocationSubstitution,
    occurrence.atom = ⟨"x", none, 63⟩ ∧
      occurrence.actual.erase = (integerInvocationSubstitution .zero).erase := by
  obtain ⟨occurrence, atomEq, _variableEq, image⟩ :=
    integerParameterOccurrence_of_rule_capture checkedIntegerInfo
    typedCaptureEnvironment "x" ⟨"x", none, 63⟩ rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (.head "x" .integer [])
    [.atom ⟨"x", none, 20⟩] [.atom ⟨"2", none, 60⟩]
    integerInvocationHoles ["x"] rfl rfl rfl
    [⟨.integer, .int 2⟩] (.cons rfl rfl .nil)
    (.atom ⟨"2", none, 60⟩) rfl integerInvocationSubstitution
    (by simp [typedSubstitutionSlots, integerInvocationSubstitution,
      checkedIntegerInfo, NLisp.TypedExpansion.Expr.erase])
  exact ⟨occurrence, atomEq, by simpa using image⟩

private def integerXOccurrence : TypedIntegerParameterOccurrence
    [] integerParameterRows typedCaptureEnvironment integerPairHoles integerPairSubstitution :=
  { atom := ⟨"x", none, 63⟩
    name := "x"
    varRef := .zero
    captured := .atom ⟨"2", none, 60⟩
    actual := .int 2
    assignment := .head "x" .integer [("y", .integer)]
    atomName := rfl
    notTrue := by decide
    notFalse := by decide
    notUnit := by decide
    notString := by decide
    notCharacter := by decide
    notFloat := by decide
    notInteger := by decide
    capturedByName := rfl
    capturedRead := rfl
    image := rfl }

private def integerYOccurrence : TypedIntegerParameterOccurrence
    [] integerParameterRows typedCaptureEnvironment integerPairHoles integerPairSubstitution :=
  { atom := ⟨"y", none, 64⟩
    name := "y"
    varRef := .succ .zero
    captured := .atom ⟨"3", none, 61⟩
    actual := .int 3
    assignment := .tail (by decide) (.head "y" .integer [])
    atomName := rfl
    notTrue := by decide
    notFalse := by decide
    notUnit := by decide
    notString := by decide
    notCharacter := by decide
    notFloat := by decide
    notInteger := by decide
    capturedByName := rfl
    capturedRead := rfl
    image := rfl }

private def integerOccurrenceEntries : List (String × TypedIntegerParameterOccurrence
    [] integerParameterRows typedCaptureEnvironment integerPairHoles integerPairSubstitution) :=
  [("x", integerXOccurrence), ("y", integerYOccurrence)]

private def integerOccurrenceResolver : String → TypedIntegerParameterOccurrence
    [] integerParameterRows typedCaptureEnvironment integerPairHoles integerPairSubstitution :=
  integerOccurrenceTableResolverOfNonempty integerOccurrenceEntries
    (by simp [integerOccurrenceEntries])

private def nestedIntegerTemplate : IntegerTemplateSyntax :=
  .add ⟨"+", none, 65⟩ rfl
    (.mul ⟨"*", none, 66⟩ rfl (.parameter "x") (.parameter "y"))
    (.parameter "x")

private def nestedIntegerTree : NLisp.CMacroCopy.Tree :=
  .list [.atom ⟨"+", none, 65⟩,
    .list [.atom ⟨"*", none, 66⟩, .atom ⟨"x", none, 63⟩,
      .atom ⟨"y", none, 64⟩],
    .atom ⟨"x", none, 63⟩]

private def checkedNestedIntegerRule : NLisp.CMacroCopy.Tree :=
  .list [
    .list [.atom ⟨"m", none, 80⟩, .atom ⟨"x", none, 81⟩,
      .atom ⟨"y", none, 82⟩],
    .list [
      .list [.atom ⟨"x", none, 83⟩,
        .list [.atom ⟨"Syntax", none, 84⟩, .atom ⟨"Integer", none, 85⟩]],
      .list [.atom ⟨"y", none, 86⟩,
        .list [.atom ⟨"Syntax", none, 87⟩, .atom ⟨"Integer", none, 88⟩]]],
    .list [.atom ⟨"Syntax", none, 89⟩, .atom ⟨"Integer", none, 90⟩],
    nestedIntegerTree]

private def checkedNestedIntegerInfo : TypedRuleContractInfo :=
  { macroName := "m"
    parameterNames := ["x", "y"]
    inputContracts := [("x", .integer), ("y", .integer)]
    inputNames := ["x", "y"]
    inputTypes := [.integer, .integer]
    outputType := .integer
    templateBody := nestedIntegerTree
    inputNamesFromContracts := rfl
    inputTypesFromContracts := rfl
    inputNamesAgree := rfl
    parameterNamesUnique := by decide }

private def checkedBooleanLeafIntegerOutputInfo : TypedRuleContractInfo :=
  { macroName := "m"
    parameterNames := ["x"]
    inputContracts := [("x", .boolean)]
    inputNames := ["x"]
    inputTypes := [.boolean]
    outputType := .integer
    templateBody := .atom ⟨"x", none, 92⟩
    inputNamesFromContracts := rfl
    inputTypesFromContracts := rfl
    inputNamesAgree := rfl
    parameterNamesUnique := by decide }

example : typedRuleContractInfo? checkedNestedIntegerRule =
    some checkedNestedIntegerInfo := rfl

example : parseIntegerTemplate? 20 checkedNestedIntegerInfo.templateBody =
    some nestedIntegerTemplate := by rfl

example : checkedIntegerTemplate? 20 checkedNestedIntegerInfo =
    some nestedIntegerTemplate := by rfl

example : checkedIntegerTemplate? 20
    { checkedNestedIntegerInfo with templateBody := .atom ⟨"unbound", none, 91⟩ } =
      none := by rfl

example : checkedIntegerTemplate? 20 checkedBooleanLeafIntegerOutputInfo = none := by rfl

example : ∃ parameterVar : NLisp.TypedExpansion.Var
    (List.map Prod.snd checkedNestedIntegerInfo.inputContracts) .integer,
    NamedParameterVar checkedNestedIntegerInfo.inputContracts "x" .integer parameterVar := by
  exact IntegerTemplateSyntax.leaf_has_typed_integer_variable
    checkedNestedIntegerInfo nestedIntegerTemplate "x"
    (by decide)
    (by simp [IntegerTemplateSyntax.parameterNames, nestedIntegerTemplate])

example : ∃ occurrence : TypedIntegerParameterOccurrence []
    checkedNestedIntegerInfo.inputContracts typedCaptureEnvironment
    integerPairHoles integerPairSubstitution,
    occurrence.atom = ⟨"x", none, 63⟩ ∧
      occurrence.actual.erase =
        (integerPairSubstitution occurrence.varRef).erase := by
  exact integerParameterOccurrence_of_checked_leaf
    checkedNestedIntegerInfo nestedIntegerTemplate (by decide) "x"
    (by simp [IntegerTemplateSyntax.parameterNames, nestedIntegerTemplate])
    typedCaptureEnvironment ⟨"x", none, 63⟩ rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    [.atom ⟨"x", none, 20⟩, .atom ⟨"y", none, 21⟩]
    integerPairArguments integerPairHoles ["x", "y"]
    rfl rfl rfl integerPairSlots integerPairReads
    (.atom ⟨"2", none, 60⟩) rfl integerPairSubstitution
    (by simp [typedSubstitutionSlots, integerPairSubstitution,
      integerPairSlots, NLisp.TypedExpansion.Expr.erase])

example : ∃ entries : List (String × TypedIntegerParameterOccurrence []
    checkedNestedIntegerInfo.inputContracts typedCaptureEnvironment integerPairHoles
    integerPairSubstitution),
    integerSyntaxEntriesMatch entries nestedIntegerTemplate := by
  exact checkedIntegerTemplate_occurrence_table
    checkedNestedIntegerInfo nestedIntegerTemplate (by decide)
    typedCaptureEnvironment
    [.atom ⟨"x", none, 20⟩, .atom ⟨"y", none, 21⟩]
    integerPairArguments integerPairHoles ["x", "y"]
    rfl rfl rfl integerPairSlots integerPairReads integerPairSubstitution
    (by simp [typedSubstitutionSlots, integerPairSubstitution,
      integerPairSlots, NLisp.TypedExpansion.Expr.erase])

example : ∃ resolve : String → TypedIntegerParameterOccurrence []
    checkedNestedIntegerInfo.inputContracts typedCaptureEnvironment integerPairHoles
    integerPairSubstitution, ∃ output,
      integerSyntaxResolverMatches resolve nestedIntegerTemplate ∧
        NLisp.MacroContractPreservation.supportedCopy integerPairHoles 12
          (integerSyntaxSupportedTemplate nestedIntegerTemplate) = some output ∧
        NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment output =
          some ⟨.integer, integerSyntaxTargetExpr [] checkedNestedIntegerInfo.inputContracts
            typedCaptureEnvironment integerPairHoles integerPairSubstitution resolve
            nestedIntegerTemplate⟩ ∧
        (integerSyntaxTargetExpr [] checkedNestedIntegerInfo.inputContracts
          typedCaptureEnvironment integerPairHoles integerPairSubstitution resolve
          nestedIntegerTemplate).erase =
          (NLisp.TypedExpansion.Expr.subst integerPairSubstitution
            (integerSyntaxSourceExpr [] checkedNestedIntegerInfo.inputContracts
              typedCaptureEnvironment integerPairHoles integerPairSubstitution resolve
              nestedIntegerTemplate)).erase := by
  exact checkedIntegerRule_copy_substitutes_of_typed_arguments
    20 checkedNestedIntegerInfo nestedIntegerTemplate rfl
    typedCaptureEnvironment
    [.atom ⟨"x", none, 20⟩, .atom ⟨"y", none, 21⟩]
    integerPairArguments integerPairHoles ["x", "y"]
    rfl rfl rfl integerPairSubstitution integerPairArgumentReads 12

example : ∃ occurrence : TypedIntegerParameterOccurrence []
    checkedNestedIntegerInfo.inputContracts typedCaptureEnvironment
    integerPairHoles integerPairSubstitution,
    occurrence.name = "x" ∧
      occurrence.actual.erase =
        (integerPairSubstitution occurrence.varRef).erase := by
  exact integerParameterOccurrence_of_checked_leaf_from_matcher
    checkedNestedIntegerInfo nestedIntegerTemplate (by decide) "x"
    (by simp [IntegerTemplateSyntax.parameterNames, nestedIntegerTemplate])
    typedCaptureEnvironment
    [.atom ⟨"x", none, 20⟩, .atom ⟨"y", none, 21⟩]
    integerPairArguments integerPairHoles ["x", "y"]
    rfl rfl rfl integerPairSlots integerPairReads integerPairSubstitution
    (by simp [typedSubstitutionSlots, integerPairSubstitution,
      integerPairSlots, NLisp.TypedExpansion.Expr.erase])

example : ∃ parameterVar : NLisp.TypedExpansion.Var
    (List.map Prod.snd checkedNestedIntegerInfo.inputContracts) .integer,
    NamedParameterVar checkedNestedIntegerInfo.inputContracts "y" .integer parameterVar := by
  exact IntegerTemplateSyntax.leaf_has_typed_integer_variable
    checkedNestedIntegerInfo nestedIntegerTemplate "y"
    (by decide)
    (by simp [IntegerTemplateSyntax.parameterNames, nestedIntegerTemplate])

example (fuel : Nat) (info : TypedRuleContractInfo)
    (parsedTemplate : IntegerTemplateSyntax)
    (extracted : checkedIntegerTemplate? fuel info = some parsedTemplate) :
    parseIntegerTemplate? fuel info.templateBody = some parsedTemplate ∧
      info.outputType = .integer ∧
        parsedTemplate.parametersAreIntegerInputs info = true :=
  checkedIntegerTemplate?_sound fuel info parsedTemplate extracted

example : parseIntegerTemplate? 20 nestedIntegerTree = some nestedIntegerTemplate := by rfl

example (fuel : Nat) (tree : NLisp.CMacroCopy.Tree)
    (term : IntegerTemplateSyntax)
    (parsed : parseIntegerTemplate? fuel tree = some term) :
    integerSyntaxRepresentsTree term tree :=
  parseIntegerTemplateFuel_sound fuel tree term parsed

example : parseIntegerTemplate? 5
    (.list [.atom ⟨"+", none, 70⟩, .atom ⟨"x", none, 71⟩]) = none := rfl

example : parseIntegerTemplate? 5
    (.list [.atom ⟨"quote", none, 72⟩, .atom ⟨"x", none, 73⟩,
      .atom ⟨"y", none, 74⟩]) = none := rfl

private def productionCaptureArguments : List NLisp.CMacroCopy.Tree :=
  [typedCaptureTree, .list [typedCaptureTree]]

private def productionCaptureParameters : List NLisp.CMacroCopy.Tree :=
  [.atom ⟨"x", none, 20⟩, .atom ⟨"y", none, 21⟩]

private def productionCaptureHoles : List (String × NLisp.CMacroCopy.Tree) :=
  [("x", typedCaptureTree), ("y", .list [typedCaptureTree])]

private def indexedCaptureRows : List (String × NLisp.CMacroCopy.Tree) :=
  [("x", typedCaptureTree), ("y", typedCaptureTree)]

private def indexedCaptureSlots :
    List (Σ type : NLisp.TypedExpansion.Ty, NLisp.TypedExpansion.Term) :=
  [⟨.boolean, .bool true⟩, ⟨.boolean, .bool true⟩]

private def indexedCaptureReads :
    TypedCaptureReads typedCaptureEnvironment indexedCaptureRows indexedCaptureSlots :=
  .cons rfl rfl (.cons rfl rfl .nil)

example : abstractHoleEntries orderedMatchParameters orderedMatchArguments =
    some orderedMatchHoles := rfl

example : NLisp.CExpansion.holeEntries productionCaptureParameters
      productionCaptureArguments = some productionCaptureHoles := rfl

example : NLisp.MacroContractPreservation.lookupTyped "y"
      (typedParameterEnvironment namedTypedParameters) =
    some ⟨.integer, .var (.succ .zero)⟩ := by
  apply lookupTyped_typedParameterEnvironment namedTypedParameters "y" .integer
  exact .tail (by decide) (.head "y" .integer [])

example : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment namedTypedParameters)
      (.atom ⟨"y", none, 49⟩) = some ⟨.integer, .var (.succ .zero)⟩ := by
  apply readTyped_parameter_atom namedTypedParameters "y" .integer
    (.tail (by decide) (.head "y" .integer [])) ⟨"y", none, 49⟩ rfl <;> decide

example : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment integerParameterRows)
      (.list [.atom ⟨"+", none, 52⟩, .atom ⟨"x", none, 53⟩,
        .atom ⟨"y", none, 54⟩]) =
    some ⟨.integer, .app (.app (.builtin .add) (.var .zero))
      (.var (.succ .zero))⟩ := by
  apply readTyped_parameter_add integerParameterRows ⟨"+", none, 52⟩
    ⟨"x", none, 53⟩ ⟨"y", none, 54⟩ rfl
  · apply readTyped_parameter_atom integerParameterRows "x" .integer
      (.head "x" .integer [("y", .integer)]) ⟨"x", none, 53⟩ rfl <;> decide
  · apply readTyped_parameter_atom integerParameterRows "y" .integer
      (.tail (by decide) (.head "y" .integer [])) ⟨"y", none, 54⟩ rfl <;> decide

example (operator : IntegerBinaryOperator) :
    ∃ output,
      NLisp.MacroContractPreservation.supportedCopy integerPairHoles 100
        (.list [.literal ⟨operator.symbol, none, 52⟩, .hole "x", .hole "y"]) =
          some output ∧
      NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment output =
        some ⟨.integer,
          NLisp.TypedExpansion.Expr.subst integerPairSubstitution
            (operator.build (.var .zero) (.var (.succ .zero)))⟩ := by
  have transported := twoHoleIntegerBinary_copy_matches_substitution
    (rows := integerParameterRows) (environment := typedCaptureEnvironment)
    (holes := integerPairHoles) (substitution := integerPairSubstitution)
    (origin := 100) (operator := operator)
    (head := ⟨operator.symbol, none, 52⟩)
    (leftAtom := ⟨"x", none, 53⟩) (rightAtom := ⟨"y", none, 54⟩)
    (headIsOperator := rfl) (leftName := "x") (rightName := "y")
    (leftAssignment := .head "x" .integer [("y", .integer)])
    (rightAssignment := .tail (by decide) (.head "y" .integer []))
    (leftAtomName := rfl) (rightAtomName := rfl)
    (leftNotTrue := by decide) (leftNotFalse := by decide)
    (leftNotUnit := by decide) (leftNotString := by decide)
    (leftNotCharacter := by decide) (leftNotFloat := by decide)
    (leftNotInteger := by decide) (rightNotTrue := by decide)
    (rightNotFalse := by decide) (rightNotUnit := by decide)
    (rightNotString := by decide) (rightNotCharacter := by decide)
    (rightNotFloat := by decide) (rightNotInteger := by decide)
    (leftCaptured := .atom ⟨"2", none, 60⟩)
    (rightCaptured := .atom ⟨"3", none, 61⟩)
    (leftCapturedByName := rfl) (rightCapturedByName := rfl)
    (leftActual := .int 2) (rightActual := .int 3)
    (leftCapturedRead := rfl) (rightCapturedRead := rfl)
    (leftImage := rfl) (rightImage := rfl)
  rcases transported with ⟨_source, output, copied, outputRead⟩
  exact ⟨output, copied, outputRead⟩

example :
    ∃ output,
      NLisp.MacroContractPreservation.supportedCopy integerPairHoles 100
        (.list [.literal ⟨"+", none, 65⟩,
          .list [.literal ⟨"*", none, 66⟩, .hole "x", .hole "y"], .hole "x"]) =
          some output ∧
      NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment output =
        some ⟨.integer,
          (.app (.app (.builtin .add)
            (.app (.app (.builtin .mul) (.int 2)) (.int 3))) (.int 2))⟩ ∧
      (((.app (.app (.builtin .add)
        (.app (.app (.builtin .mul) (.int 2)) (.int 3))) (.int 2)) :
          NLisp.TypedExpansion.Expr [] .integer).erase) =
        (NLisp.TypedExpansion.Expr.subst integerPairSubstitution
          ((.app (.app (.builtin .add)
            (.app (.app (.builtin .mul) (.var .zero)) (.var (.succ .zero))))
            (.var .zero)) : NLisp.TypedExpansion.Expr [.integer, .integer] .integer)).erase := by
  have transported := nestedAddMulThreeHole_copy_matches_substitution
    integerParameterRows typedCaptureEnvironment integerPairHoles
    integerPairSubstitution 100 ⟨"+", none, 65⟩ ⟨"*", none, 66⟩ rfl rfl
    integerXOccurrence integerYOccurrence integerXOccurrence
  exact transported.2

example :
    ∃ output,
      NLisp.MacroContractPreservation.supportedCopy integerPairHoles 100
        (integerSyntaxSupportedTemplate nestedIntegerTemplate) = some output ∧
      NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment output =
        some ⟨.integer, integerSyntaxTargetExpr [] integerParameterRows typedCaptureEnvironment
          integerPairHoles integerPairSubstitution integerOccurrenceResolver
          nestedIntegerTemplate⟩ ∧
      (integerSyntaxTargetExpr [] integerParameterRows typedCaptureEnvironment
        integerPairHoles integerPairSubstitution integerOccurrenceResolver
        nestedIntegerTemplate).erase =
        (NLisp.TypedExpansion.Expr.subst integerPairSubstitution
          (integerSyntaxSourceExpr [] integerParameterRows typedCaptureEnvironment
            integerPairHoles integerPairSubstitution integerOccurrenceResolver
            nestedIntegerTemplate)).erase := by
  exact (IntegerTemplateSyntax.copy_substitutes
    [] integerParameterRows typedCaptureEnvironment integerPairHoles
    integerPairSubstitution integerOccurrenceResolver nestedIntegerTemplate
    (IntegerTemplateSyntax.entries_imply_table_resolver_matches
      integerOccurrenceEntries nestedIntegerTemplate (by
        simp [integerSyntaxEntriesMatch, lookupIntegerParameterOccurrence,
          integerOccurrenceEntries, integerXOccurrence, integerYOccurrence,
          nestedIntegerTemplate] <;> decide)) 100).2

example :
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy [] integerPairHoles
      (integerSyntaxSourceTree [] integerParameterRows typedCaptureEnvironment
        integerPairHoles integerPairSubstitution integerOccurrenceResolver
        nestedIntegerTemplate) = some (integerSyntaxSupportedTemplate nestedIntegerTemplate) := by
  apply integerSyntaxSourceTree_classifier_agrees
  · intro head arithmeticName
    simp
  · intro head arithmeticName
    rcases arithmeticName with h | h | h <;>
      simp [integerPairHoles, NLisp.CMacroCopy.lookup, h] <;> decide
  · exact IntegerTemplateSyntax.entries_imply_table_resolver_matches
      integerOccurrenceEntries nestedIntegerTemplate (by
        simp [integerSyntaxEntriesMatch, lookupIntegerParameterOccurrence,
          integerOccurrenceEntries, integerXOccurrence, integerYOccurrence,
          nestedIntegerTemplate] <;> decide)

example :
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy [] integerPairHoles
      nestedIntegerTree = some (integerSyntaxSupportedTemplate nestedIntegerTemplate) := by
  have represented : integerSyntaxRepresentsTree nestedIntegerTemplate nestedIntegerTree := by
    exact parseIntegerTemplate?_sound 20 nestedIntegerTree nestedIntegerTemplate rfl
  have resolverMatches := IntegerTemplateSyntax.entries_imply_table_resolver_matches
    integerOccurrenceEntries nestedIntegerTemplate (by
      simp [integerSyntaxEntriesMatch, lookupIntegerParameterOccurrence,
        integerOccurrenceEntries, integerXOccurrence, integerYOccurrence,
        nestedIntegerTemplate] <;> decide)
  have leavesCaptured : ∀ name, name ∈ nestedIntegerTemplate.parameterNames →
      (NLisp.CMacroCopy.lookup name integerPairHoles).isSome = true := by
    intro name member
    have nameMatches := integerSyntaxResolverMatches_name_of_mem
      integerOccurrenceResolver nestedIntegerTemplate resolverMatches name member
    have captured := (integerOccurrenceResolver name).capturedByName
    have found : NLisp.CMacroCopy.lookup name integerPairHoles =
        some (integerOccurrenceResolver name).captured := by
      simpa only [nameMatches] using captured
    simp [found]
  exact integerSyntaxRepresentsTree_classifier_agrees [] integerPairHoles
    nestedIntegerTemplate nestedIntegerTree represented leavesCaptured
    (by intro head arithmeticName; simp)
    (by
      intro head arithmeticName
      rcases arithmeticName with h | h | h <;>
        simp [integerPairHoles, NLisp.CMacroCopy.lookup, h] <;> decide)

example (info : TypedRuleContractInfo)
    (checked : typedRuleContractInfo? checkedNestedIntegerRule = some info)
    (term : IntegerTemplateSyntax)
    (parsed : parseIntegerTemplate? 20 info.templateBody = some term) :
    ∃ output, NLisp.MacroContractPreservation.supportedCopy integerPairHoles 100
      (integerSyntaxSupportedTemplate term) = some output := by
  rw [show typedRuleContractInfo? checkedNestedIntegerRule =
      some checkedNestedIntegerInfo by rfl] at checked
  cases checked
  have termEq : term = nestedIntegerTemplate := by
    have parsedTree : parseIntegerTemplate? 20 checkedNestedIntegerInfo.templateBody =
        some nestedIntegerTemplate := rfl
    rw [parsedTree] at parsed
    exact (Option.some.inj parsed).symm
  subst term
  obtain ⟨output, copied, _outputRead, _image⟩ :=
    (IntegerTemplateSyntax.copy_substitutes
      [] integerParameterRows typedCaptureEnvironment integerPairHoles
      integerPairSubstitution integerOccurrenceResolver nestedIntegerTemplate
      (IntegerTemplateSyntax.entries_imply_table_resolver_matches
        integerOccurrenceEntries nestedIntegerTemplate (by
          simp [integerSyntaxEntriesMatch, lookupIntegerParameterOccurrence,
            integerOccurrenceEntries, integerXOccurrence, integerYOccurrence,
            nestedIntegerTemplate] <;> decide)) 100).2
  exact ⟨output, copied⟩

example : typedRuleContractInfo? checkedTypedRule = some checkedTypedInfo := rfl

example : checkedTypedInfo.inputContracts.map Prod.fst = checkedTypedInfo.parameterNames ∧
    checkedTypedInfo.inputContracts.map Prod.snd = checkedTypedInfo.inputTypes :=
  checkedTypedInfo.inputContracts_aligned

example : NLisp.MacroContractPreservation.readTyped
      (typedParameterEnvironment checkedTypedInfo.inputContracts)
      (.atom ⟨"x", none, 50⟩) = some ⟨.boolean, .var .zero⟩ := by
  apply readTyped_typedRuleParameter checkedTypedInfo "x" .boolean
    (.head "x" .boolean []) ⟨"x", none, 50⟩ rfl <;> decide

example : ∃ type, ∃ v : NLisp.TypedExpansion.Var
      (List.map Prod.snd checkedTypedInfo.inputContracts) type,
    v.index = 0 ∧
      NLisp.MacroContractPreservation.readTyped
        (typedParameterEnvironment checkedTypedInfo.inputContracts)
        (.atom ⟨"x", none, 51⟩) = some ⟨type, .var v⟩ := by
  apply readTyped_typedRuleParameter_atIndex checkedTypedInfo "x" 0 rfl
    ⟨"x", none, 51⟩ rfl <;> decide

example : ∃ type, ∃ v : NLisp.TypedExpansion.Var
      (List.map Prod.snd checkedTypedInfo.inputContracts) type,
    ∃ expr : NLisp.TypedExpansion.Expr [] type,
      v.index = 0 ∧
        NLisp.MacroContractPreservation.readTyped
          (typedParameterEnvironment checkedTypedInfo.inputContracts)
          (.atom ⟨"x", none, 52⟩) = some ⟨type, .var v⟩ ∧
        NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment
          typedCaptureTree = some ⟨type, expr⟩ ∧
        expr.erase = (typedCaptureStep.substitution v).erase := by
  exact TypedCaptureReads.typedRuleTemplateAtom_matches_invocation
    checkedTypedInfo typedCaptureEnvironment "x" 0 ⟨"x", none, 52⟩ rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    checkedTypedParameters [typedCaptureTree] checkedTypedHoles ["x"] rfl rfl
    (by decide) [⟨.boolean, .bool true⟩] (.cons rfl rfl .nil)
    typedCaptureTree rfl typedCaptureStep.substitution rfl rfl

example : ∃ info,
    typedRuleContractInfo? checkedTypedRule = some info ∧
      info.inputTypes = [.boolean] ∧ info.outputType = .boolean ∧
      TypedCaptureReads typedCaptureEnvironment checkedTypedHoles
        (typedSubstitutionSlots [.boolean] typedCaptureStep.substitution) := by
  have typedInput : TypedArgumentReads typedCaptureEnvironment
      [typedCaptureTree]
      (typedSubstitutionSlots [.boolean] typedCaptureStep.substitution) :=
    .cons rfl rfl .nil
  exact BindingInterface.checkedRuleMatch_preserves_typed_captures
    checkedTypedInterface checkedTypedDependency checkedTypedContract
    typedCaptureEnvironment checkedTypedParameters [typedCaptureTree]
    checkedTypedHoles
    (typedSubstitutionSlots [.boolean] typedCaptureStep.substitution)
    (by decide) (by decide) (typedSubstitutionSlots_types _ _) typedInput

example : productionCaptureHoles.map Prod.snd = productionCaptureArguments :=
  holeEntries_preserves_argument_order productionCaptureParameters
    productionCaptureArguments productionCaptureHoles rfl

example : productionCaptureHoles.map Prod.fst = ["x", "y"] :=
  holeEntries_preserves_parameter_names productionCaptureParameters
    productionCaptureArguments productionCaptureHoles ["x", "y"] rfl rfl

example : NLisp.CExpansion.holeEntries
      [.atom ⟨"x", none, 30⟩, .atom ⟨"x", none, 31⟩]
      [.atom ⟨"true", none, 32⟩, .atom ⟨"false", none, 33⟩] =
    some ([("x", NLisp.CMacroCopy.Tree.atom ⟨"true", none, 32⟩),
      ("x", NLisp.CMacroCopy.Tree.atom ⟨"false", none, 33⟩)] :
        NLisp.CMacroCopy.Holes) := rfl

example : NLisp.CMacroCopy.lookup "x"
      ([("x", NLisp.CMacroCopy.Tree.atom ⟨"true", none, 32⟩),
        ("x", NLisp.CMacroCopy.Tree.atom ⟨"false", none, 33⟩)] :
          NLisp.CMacroCopy.Holes) =
    some (NLisp.CMacroCopy.Tree.atom ⟨"true", none, 32⟩) := rfl

example : firstParameterIndex "x" ["x", "x"] = some 0 := rfl

example : lookupTypedCaptureSlotIndex "x"
      [("x", typedCaptureTree), ("x", .atom ⟨"false", none, 34⟩)]
      [⟨.boolean, .bool true⟩, ⟨.boolean, .bool false⟩] =
    some (0, typedCaptureTree, ⟨.boolean, .bool true⟩) := rfl

example :
    orderedMatchHoles.map Prod.fst = ["x", "y"] ∧
      orderedMatchHoles.map Prod.snd = orderedMatchArguments := by
  apply abstractHoleEntries_preserves_order orderedMatchParameters
    orderedMatchArguments orderedMatchHoles ["x", "y"]
  · rfl
  · rfl

example :
    TypedCaptureReads typedCaptureEnvironment
      [("argument", typedCaptureTree)] [⟨.boolean, .bool true⟩] := by
  have typedInput : TypedArgumentReads typedCaptureEnvironment
      [typedCaptureTree] [⟨.boolean, .bool true⟩] := .cons rfl rfl .nil
  exact (BindingInterface.matchedCaptures_preserve_typed_argument_reads
    typedCaptureInterface typedCaptureContract typedCaptureEnvironment
    [typedCaptureTree] [("argument", typedCaptureTree)]
    [⟨.boolean, .bool true⟩] (by decide) rfl rfl typedInput).2

example :
    TypedCaptureReads typedCaptureEnvironment
      [("argument", typedCaptureTree)] [⟨.boolean, .bool true⟩] := by
  have readerAccepted : readTypedArguments typedCaptureEnvironment
      [typedCaptureTree] = some [⟨.boolean, .bool true⟩] := by
    simp [readTypedArguments, typedCaptureTree,
      NLisp.MacroContractPreservation.readTyped,
      NLisp.TypedExpansion.Expr.erase]
  exact (BindingInterface.matchedCaptures_preserve_reader_results
    typedCaptureInterface typedCaptureContract typedCaptureEnvironment
    [typedCaptureTree] [("argument", typedCaptureTree)]
    [⟨.boolean, .bool true⟩] (by decide) rfl rfl readerAccepted).2

example :
    TypedCaptureReads typedCaptureEnvironment
      [("argument", typedCaptureTree)]
      (typedSubstitutionSlots [.boolean] typedCaptureStep.substitution) := by
  have typedInput : TypedArgumentReads typedCaptureEnvironment
      [typedCaptureTree]
      (typedSubstitutionSlots [.boolean] typedCaptureStep.substitution) :=
    .cons rfl rfl .nil
  exact (BindingInterface.matchedCaptures_correspond_to_typed_substitution
    typedCaptureInterface typedCaptureStep typedCaptureEnvironment
    [typedCaptureTree] [("argument", typedCaptureTree)] (by decide) rfl
    typedInput).2

example :
    ∃ slot, lookupTypedCaptureSlot "argument"
        [("argument", typedCaptureTree)] [⟨.boolean, .bool true⟩] =
          some (typedCaptureTree, slot) ∧
      ∃ expr, NLisp.MacroContractPreservation.readTyped
        typedCaptureEnvironment typedCaptureTree = some ⟨slot.1, expr⟩ ∧
        expr.erase = slot.2 :=
  TypedCaptureReads.lookup_typed_capture_slot typedCaptureEnvironment
    [("argument", typedCaptureTree)] [⟨.boolean, .bool true⟩]
    (.cons rfl rfl .nil) "argument" typedCaptureTree rfl

example :
    ∃ slot, lookupTypedCaptureSlotIndex "y" indexedCaptureRows
        indexedCaptureSlots = some (1, typedCaptureTree, slot) ∧
      ∃ expr, NLisp.MacroContractPreservation.readTyped
        typedCaptureEnvironment typedCaptureTree = some ⟨slot.1, expr⟩ ∧
        expr.erase = slot.2 := by
  obtain ⟨index, slot, found, _inRange, slotAtIndex, typed⟩ :=
    TypedCaptureReads.lookup_typed_capture_slot_index
      typedCaptureEnvironment indexedCaptureRows indexedCaptureSlots
      indexedCaptureReads "y" typedCaptureTree (by rfl)
  have indexIsOne : index = 1 := by
    simp only [lookupTypedCaptureSlotIndex, indexedCaptureRows,
      indexedCaptureSlots] at found
    have differentNames : ("y" : String) ≠ "x" := by decide
    rw [if_neg differentNames] at found
    change some (1, typedCaptureTree, ⟨.boolean, .bool true⟩) =
      some (index, typedCaptureTree, slot) at found
    have tupleEq := Option.some.inj found
    exact (congrArg Prod.fst tupleEq).symm
  subst index
  exact ⟨slot, found, typed⟩

example : ∃ expr,
    NLisp.MacroContractPreservation.readTyped typedCaptureEnvironment
        typedCaptureTree = some ⟨.boolean, expr⟩ ∧
      expr.erase = (typedCaptureStep.substitution
        (NLisp.TypedExpansion.Var.zero :
          NLisp.TypedExpansion.Var [.boolean] .boolean)).erase := by
  exact TypedCaptureReads.lookup_matches_substitution_var_by_parameters
    typedCaptureEnvironment [.atom ⟨"argument", none, 40⟩]
    [typedCaptureTree] [("argument", typedCaptureTree)] ["argument"]
    rfl rfl (typedSubstitutionSlots [.boolean] typedCaptureStep.substitution)
    (.cons rfl rfl .nil) "argument" typedCaptureTree rfl
    typedCaptureStep.substitution rfl
    (NLisp.TypedExpansion.Var.zero :
      NLisp.TypedExpansion.Var [.boolean] .boolean) rfl

example :
    typedTwoSlotInterface.holeContracts.map HoleContract.slot = [0, 1] ∧
      typedTwoSlotInterface.holeContracts.map HoleContract.type =
        [.integer, .list .integer] ∧
      orderedMatchHoles.map Prod.fst = ["x", "y"] ∧
      orderedMatchHoles.map Prod.snd = orderedMatchArguments := by
  apply BindingInterface.abstractMatch_aligns_typed_contract_slots
    typedTwoSlotInterface typedTwoSlotContract orderedMatchParameters
    orderedMatchArguments orderedMatchHoles ["x", "y"]
  · decide
  · rfl
  · rfl

example (code : BindingCode) (rule input : AbstractTree) :
    NLisp.CExpansion.matchRule (instantiateTree code rule)
        (instantiateTree code input) =
      ((fun result =>
        (instantiateAbstractHoles code result.1,
          instantiateTree code result.2)) <$> abstractMatchRule rule input) :=
  matchRule_instantiation code rule input

example (first second : BindingCode) (rule input : AbstractTree) :
    (NLisp.CExpansion.matchRule (instantiateTree first rule)
        (instantiateTree first input)).isSome =
      (NLisp.CExpansion.matchRule (instantiateTree second rule)
        (instantiateTree second input)).isSome :=
  matchRule_success_cross_instantiations first second rule input

example (code : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree code literalStepRule)] 0 2 9 9
      (instantiateTree code literalStepRule)
      (instantiateTree code literalStepInput)
      (.atom {instantiateAtom code literalStepBody with origin := some 0}) = true :=
  checkStep_literal_body_instantiation code

example (first second : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree first literalStepRule)] 0 2 9 9
      (instantiateTree first literalStepRule)
      (instantiateTree first literalStepInput)
      (.atom {instantiateAtom first literalStepBody with origin := some 0}) =
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree second literalStepRule)] 0 2 9 9
      (instantiateTree second literalStepRule)
      (instantiateTree second literalStepInput)
      (.atom {instantiateAtom second literalStepBody with origin := some 0}) :=
  checkStep_literal_body_cross_instantiations first second

example (code : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree code holeStepRule)] 0 2 9 9
      (instantiateTree code holeStepRule) (instantiateTree code holeStepInput)
      (instantiateTree code (.atom holeStepArgument)) = true :=
  checkStep_hole_body_instantiation code

example (first second : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree first holeStepRule)] 0 2 9 9
      (instantiateTree first holeStepRule) (instantiateTree first holeStepInput)
      (instantiateTree first (.atom holeStepArgument)) =
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree second holeStepRule)] 0 2 9 9
      (instantiateTree second holeStepRule) (instantiateTree second holeStepInput)
      (instantiateTree second (.atom holeStepArgument)) :=
  checkStep_hole_body_cross_instantiations first second

example (code : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree code twoHoleStepRule)] 0 5 9 9
      (instantiateTree code twoHoleStepRule)
      (instantiateTree code twoHoleStepInput)
      (instantiateTree code twoHoleStepOutput) = true :=
  checkStep_two_hole_body_instantiation code

example (first second : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree first twoHoleStepRule)] 0 5 9 9
      (instantiateTree first twoHoleStepRule)
      (instantiateTree first twoHoleStepInput)
      (instantiateTree first twoHoleStepOutput) =
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateTree second twoHoleStepRule)] 0 5 9 9
      (instantiateTree second twoHoleStepRule)
      (instantiateTree second twoHoleStepInput)
      (instantiateTree second twoHoleStepOutput) :=
  checkStep_two_hole_body_cross_instantiations first second

example (code : BindingCode) :
    NLisp.CExpansion.Expands [(0, instantiateTree code twoHoleStepRule)]
      (instantiateTree code twoHoleStepInput)
      (instantiateTree code twoHoleStepOutput) :=
  expands_two_hole_body_instantiation code

example (first second : BindingCode) :
    NLisp.CExpansion.Expands [(0, instantiateTree first twoHoleStepRule)]
        (instantiateTree first twoHoleStepInput)
        (instantiateTree first twoHoleStepOutput) ∧
      NLisp.CExpansion.Expands [(0, instantiateTree second twoHoleStepRule)]
        (instantiateTree second twoHoleStepInput)
        (instantiateTree second twoHoleStepOutput) :=
  expands_two_hole_body_under_two_instantiations first second

example (code : BindingCode) :
    NLisp.ExpansionCertificate.checkStep
      [(0, instantiateCapturedListRule code [])]
      0 2 9 9
      (instantiateCapturedListRule code [])
      (instantiateCapturedListInput code [])
      (instantiateCapturedListOutput code []) = true := by
  apply checkStep_captured_list_body_instantiation code []
  · intro pair member
    simp at member
  · simp [NLisp.CMacroCopy.counterNeutralListHead, NLisp.CMacroCopy.macroNames,
      instantiateCapturedListRule, instantiateAtom]

example (code : BindingCode) :
    NLisp.CExpansion.Expands [(0, instantiateCapturedListRule code [])]
      (instantiateCapturedListInput code []) (instantiateCapturedListOutput code []) := by
  apply expands_captured_list_body_instantiation code []
  · intro pair member
    simp at member
  · simp [NLisp.CMacroCopy.counterNeutralListHead, NLisp.CMacroCopy.macroNames,
      instantiateCapturedListRule, instantiateAtom]

example (code : BindingCode) :
    NLisp.CExpansion.Expands [(0, instantiateTree code holeStepRule)]
      (instantiateTree code holeStepInput)
      (instantiateTree code (.atom holeStepArgument)) :=
  expands_hole_body_instantiation code

example (first second : BindingCode) :
    NLisp.CExpansion.Expands [(0, instantiateTree first holeStepRule)]
        (instantiateTree first holeStepInput)
        (instantiateTree first (.atom holeStepArgument)) ∧
      NLisp.CExpansion.Expands [(0, instantiateTree second holeStepRule)]
        (instantiateTree second holeStepInput)
        (instantiateTree second (.atom holeStepArgument)) :=
  expands_hole_body_under_two_instantiations first second

example (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : List (String × AbstractTree)) (parameter : AbstractAtom)
    (argument : AbstractTree)
    (holeFound : NLisp.CMacroCopy.lookup parameter.name
      (instantiateAbstractHoles code holes) = some (instantiateTree code argument)) :
    NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin
      (instantiateAbstractHoles code holes) [] fresh
      (.atom (instantiateAtom code parameter)) =
        some (instantiateTree code argument, fresh) :=
  copyWithMacros_hole_atom_instantiation code macros fuel origin fresh
    holes parameter argument holeFound

example (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : List (String × AbstractTree)) (renames : NLisp.CMacroCopy.Renames)
    (atom : AbstractAtom)
    (notHole : (NLisp.CMacroCopy.lookup atom.name
      (instantiateAbstractHoles code holes)).isNone = true)
    (notRenamed : NLisp.CMacroCopy.lookup atom.name renames = none) :
    NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin
      (instantiateAbstractHoles code holes) renames fresh
      (.atom (instantiateAtom code atom)) =
        some (.atom { instantiateAtom code atom with origin := some origin }, fresh) :=
  copyWithMacros_literal_atom_instantiation code macros fuel origin fresh
    holes renames atom notHole notRenamed

example (holes : NLisp.CMacroCopy.Holes) (renames : NLisp.CMacroCopy.Renames)
    (fresh : Nat) (tree copied : NLisp.CMacroCopy.Tree)
    (names : NLisp.CMacroCopy.Renames) (final : Nat)
    (accepted : NLisp.CMacroCopy.binder holes renames fresh tree =
      some (copied, names, final)) :
    ∃ atom, copied = .atom atom ∧ final = fresh + 1 ∧
      atom.token = instantiateGeneratedToken fresh 0 :=
  binder_success_generated_offset_zero holes renames fresh tree copied names final accepted

example (code : BindingCode) (macros : List String) (fuel origin fresh : Nat)
    (holes : NLisp.CMacroCopy.Holes) (renames : NLisp.CMacroCopy.Renames)
    (reference : AbstractAtom) (renamed : NLisp.CMacroCopy.Atom)
    (renameFound : NLisp.CMacroCopy.lookup reference.name renames = some renamed) :
    NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.atom (instantiateAtom code reference)) =
        some (.atom ⟨renamed.name, reference.origin, renamed.token⟩, fresh) :=
  copyWithMacros_renamed_atom_identity code macros fuel origin fresh holes
    renames reference renamed renameFound

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom, NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames
        fresh [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.lookup source.name finalRenames = some atom ∧
      atom.token = instantiateGeneratedToken fresh 0 ∧ final = fresh + 1 :=
  copyPatternWithMacros_singleton_lookup_offset macros fuel holes renames fresh
    source copied finalRenames final binderAccepted

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (reference : NLisp.CMacroCopy.Atom) (sameName : reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin holes finalRenames
        (fresh + 1) (.atom reference) =
          some (.atom ⟨atom.name, reference.origin, atom.token⟩, fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 :=
  copyPatternWithMacros_singleton_body_reference macros fuel holes renames fresh
    origin source copied finalRenames final reference sameName binderAccepted

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (references : List NLisp.CMacroCopy.Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references → reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom, ∃ witness : BindingWitness instantiation atom.token,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.copyWithMacros macros (references.length + 2) origin holes
        finalRenames (fresh + 1) (.list (references.map NLisp.CMacroCopy.Tree.atom)) =
          some (.list (references.map fun reference =>
            .atom ⟨atom.name, reference.origin, atom.token⟩), fresh + 1) ∧
      witness.1 = .generated 0 ∧
      ∀ reference, reference ∈ references →
        (abstractAtomUsing instantiation
          ⟨atom.name, reference.origin, atom.token⟩ witness).binding = .generated 0 :=
  singleton_binder_body_reference_list_abstract_bindings instantiation macros fuel
    holes renames fresh origin source copied finalRenames final references
    baseMatches headSafe sameName binderAccepted

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (references : List NLisp.CMacroCopy.Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references → reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom, ∃ witness : BindingWitness instantiation atom.token,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      (∀ depth,
        NLisp.CMacroCopy.copyWithMacros macros
          (references.length + 2 + 2 * depth) origin holes finalRenames
          (fresh + 1) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references (fun _ => atom),
              fresh + 1)) ∧
      witness.1 = .generated 0 ∧
      ∀ reference, reference ∈ references →
        (abstractAtomUsing instantiation
          ⟨atom.name, reference.origin, atom.token⟩ witness).binding = .generated 0 :=
  singleton_binder_nested_body_reference_depth_abstract instantiation macros fuel
    holes renames fresh origin source copied finalRenames final references
    baseMatches headSafe sameName binderAccepted

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (reference : NLisp.CMacroCopy.Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (sameName : reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom, ∃ witness : BindingWitness instantiation atom.token,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin holes finalRenames
        (fresh + 1) (.atom reference) =
          some (.atom ⟨atom.name, reference.origin, atom.token⟩, fresh + 1) ∧
      witness.1 = .generated 0 ∧
      (abstractAtomUsing instantiation atom witness).binding =
        (abstractAtomUsing instantiation
          ⟨atom.name, reference.origin, atom.token⟩ witness).binding :=
  singleton_binder_body_reference_same_abstract_binding instantiation macros fuel
    holes renames fresh origin source copied finalRenames final reference
    baseMatches sameName binderAccepted

example (macros : List String) (fuel : Nat)
    (holes : NLisp.CMacroCopy.Holes) (renames : NLisp.CMacroCopy.Renames)
    (fresh : Nat) (pattern copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros fuel holes renames
      fresh pattern = some (copied, finalRenames, final)) :
    NLisp.CMacroCopy.patternTokens copied =
      (sequentialBinderOffsets pattern.length).map (instantiateGeneratedToken fresh) :=
  copyPatternWithMacros_profile_offsets macros fuel holes renames fresh pattern
    copied finalRenames final accepted

#print axioms holeEntries_instantiation
#print axioms abstractHoleEntries_preserves_order
#print axioms BindingInterface.checkedRuleMatch_preserves_typed_captures
#print axioms lookupTyped_typedParameterEnvironment
#print axioms NamedParameterVar.of_firstParameterIndex
#print axioms readTyped_parameter_atom
#print axioms readTyped_typedRuleParameter
#print axioms readTyped_typedRuleParameter_atIndex
#print axioms TypedCaptureReads.typedRuleTemplateAtom_matches_invocation
#print axioms readTyped_parameter_add
#print axioms BindingInterface.abstractMatch_aligns_typed_contract_slots
#print axioms BindingInterface.matchedCaptures_preserve_typed_argument_reads
#print axioms typedSubstitutionSlots_types
#print axioms holeEntries_preserves_argument_order
#print axioms TypedCaptureReads.lookup_typed_capture_slot
#print axioms TypedCaptureReads.lookup_typed_capture_slot_index
#print axioms BindingInterface.matchedCaptures_correspond_to_typed_substitution
#print axioms BindingInterface.cTypedStep_preserves_interface_output_type
#print axioms matchRule_instantiation
#print axioms matchRule_success_cross_instantiations
#print axioms checkStep_literal_body_instantiation
#print axioms checkStep_literal_body_cross_instantiations
#print axioms checkStep_hole_body_instantiation
#print axioms checkStep_hole_body_cross_instantiations
#print axioms expands_hole_body_instantiation
#print axioms expands_hole_body_under_two_instantiations
#print axioms copyWithMacros_hole_lookup_atom
#print axioms copyManyWithMacros_hole_atom_pairs
#print axioms checkStep_two_hole_body_instantiation
#print axioms checkStep_two_hole_body_cross_instantiations
#print axioms expands_two_hole_body_instantiation
#print axioms expands_two_hole_body_under_two_instantiations
#print axioms checkStep_captured_list_body_instantiation
#print axioms expands_captured_list_body_instantiation
#print axioms copyWithMacros_hole_atom_instantiation
#print axioms copyWithMacros_literal_atom_instantiation
#print axioms binder_success_generated_offset_zero
#print axioms copyWithMacros_renamed_atom_identity
#print axioms copyPatternWithMacros_singleton_lookup_offset
#print axioms copyPatternWithMacros_singleton_body_reference
#print axioms singleton_binder_body_reference_same_abstract_binding
#print axioms singleton_binder_body_reference_list_abstract_bindings
#print axioms singleton_binder_nested_body_reference_depth_abstract
#print axioms copyPatternWithMacros_profile_offsets
#print axioms copyWithMacros_singleton_list_renamed_reference
#print axioms copyManyWithMacros_renamed_references
#print axioms copyWithMacros_renamed_reference_list
#print axioms copyPatternWithMacros_singleton_body_reference_list
#print axioms copyWithMacros_nested_renamed_reference_list
#print axioms copyPatternWithMacros_singleton_nested_body_reference_list
#print axioms copyWithMacros_nested_reference_depth
#print axioms copyPatternWithMacros_singleton_nested_body_reference_depth
#print axioms copyPatternWithMacros_cons_parts_succ
#print axioms copyPatternWithMacros_cons_build_succ
#print axioms copyPatternWithMacros_two_binder_lookup
#print axioms copyPatternWithMacros_two_binder_nested_body_depth
#print axioms two_binder_nested_body_depth_abstract
#print axioms copyPatternWithMacros_atom_environment
#print axioms lookup_patternBinderRenamePairs_eq
#print axioms patternBinderRenamePairs_lookup_none_of_absent
#print axioms copyPatternWithMacros_atom_environment_lookup
#print axioms patternBinderCopyLookup_some_of_name_mem
#print axioms copyPatternWithMacros_atom_environment_body_references
#print axioms copyPatternWithMacros_atom_environment_nested_body_depth

example (macros : List String) (fuel origin fresh : Nat)
    (holes : NLisp.CMacroCopy.Holes) (renames : NLisp.CMacroCopy.Renames)
    (reference renamed : NLisp.CMacroCopy.Atom)
    (notMacro : macros.contains reference.name = false)
    (renameFound : NLisp.CMacroCopy.lookup reference.name renames = some renamed)
    (notLet : reference.name ≠ "let") (notLambda : reference.name ≠ "lambda")
    (notMatch : reference.name ≠ "match") :
    NLisp.CMacroCopy.copyWithMacros macros (fuel + 3) origin holes renames fresh
      (.list [.atom reference]) =
        some (.list [.atom ⟨renamed.name, reference.origin, renamed.token⟩], fresh) :=
  copyWithMacros_singleton_list_renamed_reference macros fuel origin fresh holes
    renames reference renamed notMacro renameFound notLet notLambda notMatch

example (macros : List String) (origin fresh : Nat)
    (holes : NLisp.CMacroCopy.Holes) (renames : NLisp.CMacroCopy.Renames)
    (references : List NLisp.CMacroCopy.Atom)
    (renamed : NLisp.CMacroCopy.Atom → NLisp.CMacroCopy.Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (renameFound : ∀ reference, reference ∈ references →
      NLisp.CMacroCopy.lookup reference.name renames = some (renamed reference)) :
    NLisp.CMacroCopy.copyWithMacros macros (references.length + 2) origin holes
      renames fresh (.list (references.map NLisp.CMacroCopy.Tree.atom)) =
        some (.list (references.map fun reference =>
          NLisp.CMacroCopy.Tree.atom ⟨(renamed reference).name, reference.origin,
            (renamed reference).token⟩), fresh) :=
  copyWithMacros_renamed_reference_list macros origin fresh holes renames
    references renamed headSafe renameFound

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (references : List NLisp.CMacroCopy.Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references → reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.copyWithMacros macros (references.length + 2) origin holes
        finalRenames (fresh + 1) (.list (references.map NLisp.CMacroCopy.Tree.atom)) =
          some (.list (references.map fun reference =>
            .atom ⟨atom.name, reference.origin, atom.token⟩), fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 :=
  copyPatternWithMacros_singleton_body_reference_list macros fuel holes renames
    fresh origin source copied finalRenames final references headSafe sameName
    binderAccepted

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (references : List NLisp.CMacroCopy.Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (sameName : ∀ reference, reference ∈ references → reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh
      (.atom source) = some (copied, finalRenames, final)) :
    ∃ atom,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.copyWithMacros macros (references.length + 4) origin holes
        finalRenames (fresh + 1)
        (.list [.list (references.map NLisp.CMacroCopy.Tree.atom)]) =
          some (.list [.list (references.map fun reference =>
            .atom ⟨atom.name, reference.origin, atom.token⟩)], fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 :=
  copyPatternWithMacros_singleton_nested_body_reference_list macros fuel holes
    renames fresh origin source copied finalRenames final references headSafe sameName
    binderAccepted

example (macros : List String) (origin fresh : Nat)
    (holes : NLisp.CMacroCopy.Holes) (renames : NLisp.CMacroCopy.Renames)
    (references : List NLisp.CMacroCopy.Atom)
    (renamed : NLisp.CMacroCopy.Atom → NLisp.CMacroCopy.Atom)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (renameFound : ∀ reference, reference ∈ references →
      NLisp.CMacroCopy.lookup reference.name renames = some (renamed reference)) :
    ∀ depth,
      NLisp.CMacroCopy.copyWithMacros macros (references.length + 2 + 2 * depth)
        origin holes renames fresh (nestedReferenceList depth references) =
          some (nestedRenamedReferenceList depth references renamed, fresh) :=
  copyWithMacros_nested_reference_depth macros origin fresh holes renames
    references renamed headSafe renameFound

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh : Nat) (head : NLisp.CMacroCopy.Tree)
    (tail copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 1) holes
      renames fresh (head :: tail) = some (copied, finalRenames, final)) :
    ∃ headCopied tailCopied names middle,
      NLisp.CMacroCopy.binder holes renames fresh head =
        some (headCopied, names, middle) ∧
      NLisp.CMacroCopy.copyPatternWithMacros macros fuel holes names middle tail =
        some (tailCopied, finalRenames, final) ∧
      copied = headCopied :: tailCopied :=
  copyPatternWithMacros_cons_parts_succ macros fuel holes renames fresh head tail
    copied finalRenames final accepted

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (first second : NLisp.CMacroCopy.Atom) (copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (references : List NLisp.CMacroCopy.Atom)
    (distinct : first.name ≠ second.name)
    (nameCases : ∀ reference, reference ∈ references →
      reference.name = first.name ∨ reference.name = second.name)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 3) holes
      renames fresh [.atom first, .atom second] = some (copied, finalRenames, final)) :
    ∃ firstCopied secondCopied,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 3) holes renames fresh
        [.atom first, .atom second] =
          some ([.atom firstCopied, .atom secondCopied], finalRenames, fresh + 2) ∧
      (∀ depth,
        NLisp.CMacroCopy.copyWithMacros macros (references.length + 2 + 2 * depth)
          origin holes finalRenames (fresh + 2) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references
              (fun reference => if reference.name = first.name then
                firstCopied else secondCopied), fresh + 2)) :=
  copyPatternWithMacros_two_binder_nested_body_depth macros fuel holes renames
    fresh origin first second copied finalRenames final references distinct
    nameCases headSafe accepted

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (first second : NLisp.CMacroCopy.Atom) (copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (references : List NLisp.CMacroCopy.Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (distinct : first.name ≠ second.name)
    (nameCases : ∀ reference, reference ∈ references →
      reference.name = first.name ∨ reference.name = second.name)
    (headSafe : NLisp.CMacroCopy.counterNeutralListHead macros
      (references.map NLisp.CMacroCopy.Tree.atom) = true)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 3) holes
      renames fresh [.atom first, .atom second] =
        some (copied, finalRenames, final)) :
    ∃ firstCopied, ∃ secondCopied,
      ∃ firstWitness : BindingWitness instantiation firstCopied.token,
      ∃ secondWitness : BindingWitness instantiation secondCopied.token,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 3) holes renames fresh
        [.atom first, .atom second] =
          some ([.atom firstCopied, .atom secondCopied], finalRenames, fresh + 2) ∧
      (∀ depth,
        NLisp.CMacroCopy.copyWithMacros macros (references.length + 2 + 2 * depth)
          origin holes finalRenames (fresh + 2) (nestedReferenceList depth references) =
            some (nestedRenamedReferenceList depth references
              (fun reference => if reference.name = first.name then
                firstCopied else secondCopied), fresh + 2)) ∧
      firstWitness.1 = .generated 0 ∧
      secondWitness.1 = .generated 1 ∧
      ∀ reference, reference ∈ references →
        (if reference.name = first.name then
          (abstractAtomUsing instantiation
            ⟨firstCopied.name, reference.origin, firstCopied.token⟩ firstWitness).binding =
              .generated 0
        else
          (abstractAtomUsing instantiation
            ⟨secondCopied.name, reference.origin, secondCopied.token⟩ secondWitness).binding =
              .generated 1) :=
  two_binder_nested_body_depth_abstract instantiation macros fuel holes renames
    fresh origin first second copied finalRenames final references baseMatches
    distinct nameCases headSafe accepted

example (macros : List String) (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh : Nat)
    (sources : List NLisp.CMacroCopy.Atom) (copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros fuel holes renames
      fresh (sources.map NLisp.CMacroCopy.Tree.atom) =
        some (copied, finalRenames, final)) :
    ∃ copiedAtoms,
      copied = copiedAtoms.map NLisp.CMacroCopy.Tree.atom ∧
      finalRenames = patternBinderRenamePairs sources copiedAtoms ++ renames ∧
      copiedAtoms.length = sources.length ∧
      final = fresh + sources.length :=
  copyPatternWithMacros_atom_environment macros fuel holes renames fresh
    sources copied finalRenames final accepted

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel origin fresh : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames)
    (reference renamed : NLisp.CMacroCopy.Atom)
    (witness : BindingWitness instantiation reference.token)
    (renameFound : NLisp.CMacroCopy.lookup reference.name renames = some renamed)
    (sameName : renamed.name = reference.name)
    (sameToken : renamed.token = reference.token) :
    NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.atom reference) =
      some (.atom (realizeAtom instantiation
        (abstractAtomUsing instantiation reference witness)), fresh) :=
  copyWithMacros_renamed_atom_binding_witness instantiation macros fuel origin
    fresh holes renames reference renamed witness renameFound sameName sameToken

#print axioms copyWithMacros_renamed_atom_abstract_identity
#print axioms copyWithMacros_renamed_atom_binding_witness

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel origin fresh : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames)
    (reference renamed : NLisp.CMacroCopy.Atom) (binding : AbstractBinding)
    (bindingRealized : instantiation.realize binding = renamed.token)
    (renameFound : NLisp.CMacroCopy.lookup reference.name renames = some renamed) :
    NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin holes renames fresh
      (.atom reference) =
      some (.atom (realizeAtom instantiation
        ⟨renamed.name, reference.origin, binding⟩), fresh) :=
  copyWithMacros_renamed_reference_realizes_binding instantiation macros fuel
    origin fresh holes renames reference renamed binding bindingRealized renameFound

example (instantiation : BindingInstantiation) (macros : List String)
    (fuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (source : NLisp.CMacroCopy.Atom) (copied : NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (reference : NLisp.CMacroCopy.Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (sameName : reference.name = source.name)
    (binderAccepted : NLisp.CMacroCopy.binder holes renames fresh (.atom source) =
      some (copied, finalRenames, final)) :
    ∃ atom,
      NLisp.CMacroCopy.copyPatternWithMacros macros (fuel + 2) holes renames fresh
        [.atom source] = some ([.atom atom], finalRenames, final) ∧
      NLisp.CMacroCopy.copyWithMacros macros (fuel + 1) origin holes finalRenames
        (fresh + 1) (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨atom.name, reference.origin, .generated 0⟩), fresh + 1) ∧
      atom.token = instantiateGeneratedToken fresh 0 :=
  copyPatternWithMacros_singleton_body_reference_realizes_generated instantiation
    macros fuel holes renames fresh origin source copied finalRenames final reference
    baseMatches sameName binderAccepted

#print axioms copyWithMacros_renamed_reference_realizes_binding
#print axioms copyPatternWithMacros_singleton_body_reference_realizes_generated

example (instantiation : BindingInstantiation) (macros : List String)
    (patternFuel bodyFuel : Nat) (holes : NLisp.CMacroCopy.Holes)
    (renames : NLisp.CMacroCopy.Renames) (fresh origin : Nat)
    (sources : List NLisp.CMacroCopy.Atom) (copied : List NLisp.CMacroCopy.Tree)
    (finalRenames : NLisp.CMacroCopy.Renames) (final : Nat)
    (reference : NLisp.CMacroCopy.Atom)
    (baseMatches : instantiation.freshBase = fresh)
    (distinct : NLisp.Lexical.distinctNames
      (sources.map NLisp.CMacroCopy.Atom.name) = true)
    (accepted : NLisp.CMacroCopy.copyPatternWithMacros macros patternFuel holes
      renames fresh (sources.map NLisp.CMacroCopy.Tree.atom) =
        some (copied, finalRenames, final))
    (nameMember : reference.name ∈ sources.map NLisp.CMacroCopy.Atom.name) :
    ∃ binder offset,
      NLisp.CMacroCopy.lookup reference.name finalRenames = some binder ∧
      offset < sources.length ∧
      binder.token = instantiateGeneratedToken fresh offset ∧
      final = fresh + sources.length ∧
      NLisp.CMacroCopy.copyWithMacros macros (bodyFuel + 1) origin holes
        finalRenames final (.atom reference) =
        some (.atom (realizeAtom instantiation
          ⟨binder.name, reference.origin, .generated offset⟩), final) :=
  copyPatternWithMacros_atom_environment_reference_realizes_generated
    instantiation macros patternFuel bodyFuel holes renames fresh origin sources
    copied finalRenames final reference baseMatches distinct accepted nameMember

#print axioms patternBinderCopyLookup_token_offset
#print axioms copyPatternWithMacros_atom_environment_generated_lookup
#print axioms copyPatternWithMacros_atom_environment_reference_realizes_generated

example : ∃ generated : NLisp.CMacroCopy.Atom,
    NLisp.CMacroCopy.Tree.atom ⟨"#%nlisp31", some 2, 95⟩ =
        NLisp.CMacroCopy.Tree.atom generated ∧
      NLisp.CMacroCopy.lookup "x" [("x", ⟨"#%nlisp31", some 2, 95⟩)] = some generated ∧
      31 = 30 + 1 := by
  obtain ⟨generated, shape, names, counter⟩ :=
    NLisp.CMacroCopy.binder_atom_success_records_lookup [] [] 30
    ⟨"x", some 2, 7⟩ (.atom ⟨"#%nlisp31", some 2, 95⟩)
    [("x", ⟨"#%nlisp31", some 2, 95⟩)] 31 (by decide)
  refine ⟨generated, shape, ?_, counter⟩
  rw [names]
  simp [NLisp.CMacroCopy.lookup]

#print axioms NLisp.CMacroCopy.binder_atom_success_records_lookup
#print axioms typedSubstitutionSlots_get_var
#print axioms TypedCaptureReads.lookup_matches_substitution_var
#print axioms holeEntries_preserves_parameter_names
#print axioms lookupTypedCaptureSlotIndex_firstParameterIndex
#print axioms TypedCaptureReads.lookup_matches_substitution_var_by_parameters
#print axioms readTyped_parameter_add
#print axioms NamedParameterVar.index_eq_firstParameterIndex
#print axioms twoHoleIntegerBinary_copy_matches_substitution
#print axioms nestedAddMulThreeHole_copy_matches_substitution
#print axioms IntegerTemplateSyntax.source_typed_template_substitution
#print axioms IntegerTemplateSyntax.copy_substitutes
#print axioms IntegerTemplateSyntax.entries_imply_resolver_matches
#print axioms IntegerTemplateSyntax.entries_imply_table_resolver_matches
#print axioms integerParameterOccurrence_of_rule_capture
#print axioms parseIntegerTemplateFuel
#print axioms parseIntegerTemplate?
#print axioms parseIntegerTemplateFuel_sound
#print axioms parseIntegerTemplate?_sound
#print axioms checkedIntegerTemplate?_sound
#print axioms NamedParameterVar.of_typed_row_mem
#print axioms IntegerTemplateSyntax.leaf_has_typed_integer_variable
#print axioms integerParameterOccurrence_of_checked_leaf
#print axioms integerParameterOccurrence_of_checked_leaf_from_matcher
#print axioms checkedIntegerTemplate_occurrence_table
#print axioms checkedIntegerTemplate_copy_substitutes
#print axioms checkedIntegerRule_copy_substitutes
#print axioms TypedArgumentReads.toCaptures
#print axioms TypedArgumentReads.get?_read
#print axioms TypedArgumentReads.get?_variable_read
#print axioms checkedIntegerRule_copy_substitutes_of_typed_arguments
#print axioms classifyIntegerBinary
#print axioms integerSyntaxSourceTree_classifier_agrees
#print axioms integerSyntaxResolverMatches_name_of_mem
#print axioms integerSyntaxRepresentsTree_classifier_agrees
#print axioms RootExpansionEvidence.integerSyntax_copy_substitutes
#print axioms rootExpansion_typedIntegerCopy_substitutes
#print axioms RootExpansionEvidence.matched_rule_parts
#print axioms RootExpansionEvidence.checkedIntegerRule_copy_substitutes
#print axioms typedRuleContractInfo?_retains_rule_fields
#print axioms cParameterNames_eq_source
#print axioms RootExpansionEvidence.checkedRuleAST_copy_substitutes
#print axioms RootExpansionEvidence.checkedRuleAST_copy_substitutes_interface
#print axioms patternBinderStackLookup_name_at_offset
#print axioms patternBinderStackLookup_materialized_typed_descriptor
#print axioms materializedCheckedMatch_descriptor_at_index
#print axioms patternBinderStackLookup_checkedMatch_typed_descriptor
#print axioms extractTypedMatchCaseBinderNames_case_row
#print axioms copyCasesWithMacros_profile_extract_case_names_match
#print axioms copyCasesWithMacros_profile_selected_body_token_typed_descriptor

private def duplicatePatternSources : List NLisp.CMacroCopy.Atom :=
  [⟨"x", none, 1⟩, ⟨"x", none, 2⟩]

private def duplicatePatternCopies : List NLisp.CMacroCopy.Atom :=
  [⟨"#%nlispA", none, 5⟩, ⟨"#%nlispB", none, 8⟩]

private def duplicatePatternMetadata : List GeneratedBindingMetadata :=
  [⟨"x", .integer, [0]⟩, ⟨"x", .boolean, [1]⟩]

private def duplicatePatternDescriptors : List GeneratedBinding :=
  [⟨0, "x", .integer, [0]⟩, ⟨1, "x", .boolean, [1]⟩]

example : ∃ descriptor item,
    duplicatePatternDescriptors.get? 1 = some descriptor ∧
    duplicatePatternMetadata.get? 1 = some item ∧
    descriptor.offset = 1 ∧ descriptor.name = "x" ∧
    descriptor.type = .boolean ∧ descriptor.scopePath = [1] := by
  obtain ⟨descriptor, item, descriptorAt, itemAt, offsetEq, nameEq,
      typeEq, scopeEq⟩ := patternBinderStackLookup_materialized_typed_descriptor
    duplicatePatternSources duplicatePatternCopies "x" ⟨"#%nlispB", none, 8⟩ 1
    duplicatePatternMetadata duplicatePatternDescriptors (by decide) (by rfl) (by decide)
  refine ⟨descriptor, item, descriptorAt, itemAt, offsetEq, nameEq, ?_, ?_⟩
  · have fieldsEq := Option.some.inj (by simpa [duplicatePatternMetadata] using itemAt)
    have descriptorTyped := typeEq.trans
      (congrArg GeneratedBindingMetadata.type fieldsEq.symm)
    simpa [duplicatePatternMetadata] using descriptorTyped
  · have fieldsEq := Option.some.inj (by simpa [duplicatePatternMetadata] using itemAt)
    have descriptorScope := scopeEq.trans
      (congrArg GeneratedBindingMetadata.scopePath fieldsEq.symm)
    simpa [duplicatePatternMetadata] using descriptorScope

example :
    NLisp.MacroContractPreservation.classifyRecursiveMacroCopy [] []
      (.list [.atom ⟨"+", none, 0⟩,
        .atom ⟨"left", none, 1⟩, .atom ⟨"right", none, 2⟩]) =
      some (.list [.literal ⟨"+", none, 0⟩,
        .literal ⟨"left", none, 1⟩, .literal ⟨"right", none, 2⟩]) := by
  have bridge := classifyIntegerBinary [] [] ⟨"+", none, 0⟩
      (.atom ⟨"left", none, 1⟩) (.atom ⟨"right", none, 2⟩)
      (.literal ⟨"left", none, 1⟩) (.literal ⟨"right", none, 2⟩)
      (by decide) (by simp [NLisp.CMacroCopy.lookup])
      (by simp [NLisp.CMacroCopy.lookup])
      (by simp [NLisp.MacroContractPreservation.classifyRecursiveMacroCopy,
        NLisp.CMacroCopy.lookup])
      (by simp [NLisp.MacroContractPreservation.classifyRecursiveMacroCopy,
        NLisp.CMacroCopy.lookup])
  simpa using bridge

private def checkedTwoConsCases : List Tree :=
  [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"x", none, 1⟩,
      .atom ⟨"xs", none, 1⟩], .atom ⟨"first", none, 1⟩],
    .list [.list [.atom ⟨"Cons", none, 2⟩, .atom ⟨"y", none, 2⟩,
      .atom ⟨"ys", none, 2⟩], .atom ⟨"ys", none, 2⟩]]

private def checkedTwoConsSchedule : CheckedMatchCaseSchedule [] [] checkedTwoConsCases :=
  (deriveMatchCaseSchedule [] [] checkedTwoConsCases).get (by decide)

private def checkedTwoConsMetadata : List GeneratedBindingMetadata :=
  [⟨"x", .integer, [0]⟩, ⟨"xs", .list .integer, [0]⟩,
    ⟨"y", .integer, [1]⟩, ⟨"ys", .list .integer, [1]⟩]

private def checkedTwoConsInstantiation : BindingInstantiation where
  freshBase := 4
  externalIdentity := fun slot => 3 * slot + 1
  rigidIdentities := []
  external_injective := by
    intro left right equal
    change 3 * left + 1 = 3 * right + 1 at equal
    omega
  external_source_class := by
    intro slot
    change (3 * slot + 1) % 3 = 1
    omega
  rigid_source_class := by
    intro identity member
    simp at member
  external_rigid_disjoint := by
    intro slot identity member
    simp at member

private def checkedTwoConsInterface : BindingInterface where
  ruleDependencies := []
  holeContracts := []
  externalBindings := []
  rigidBindings := []
  generated := ⟨0, []⟩
  inputTypes := []
  outputType := .integer

private def checkedTwoConsMaterialized : BindingInterface :=
  (materializeCheckedMatchBindingInterface checkedTwoConsInterface
    checkedTwoConsSchedule (.list .integer) []).get (by decide)

private def checkedTwoConsCopied : List Tree × Nat :=
  (copyCasesWithMacros [] 24 0 [] [] 4 checkedTwoConsCases).getD ([], 0)

example : ∃ pattern body,
    checkedTwoConsCases.get? 1 = some (.list [.list pattern, body]) ∧
    patternNames (pattern.drop 1) = some ["y", "ys"] := by
  have namesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checkedTwoConsSchedule.sources 1 = some ["y", "ys"] := by decide
  exact extractTypedMatchCaseBinderNames_case_row checkedTwoConsSchedule.sources
    1 ["y", "ys"] namesExtracted

example : ∃ (constructor : Tree) (parameters : List Tree) (body : Tree)
    (copiedParameters : List Tree) (copiedBody : Tree)
    (patternAtoms copiedAtoms : List Atom),
    checkedTwoConsCases.get? 1 =
      some (.list [.list (constructor :: parameters), body]) ∧
    checkedTwoConsCopied.1.get? 1 =
      some (.list [.list (constructor :: copiedParameters), copiedBody]) ∧
    2 = parameters.length ∧
    parameters = patternAtoms.map Tree.atom ∧
    copiedParameters = copiedAtoms.map Tree.atom ∧
    ["y", "ys"] = patternAtoms.map Atom.name := by
  have copied : copyCasesWithMacros [] 24 0 [] [] 4 checkedTwoConsCases =
      some (checkedTwoConsCopied.1, checkedTwoConsCopied.2) := by decide
  have namesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checkedTwoConsSchedule.sources 1 = some ["y", "ys"] := by decide
  exact copyCasesWithMacros_profile_extract_case_names_match
    checkedTwoConsSchedule.sources 22 0 4 8 [] checkedTwoConsCopied.1 1 2 2
    copied (by decide) (by decide) (by decide) ["y", "ys"] namesExtracted

example : checkedTwoConsCopied.1 =
    [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"#%nlisp5", none, 17⟩,
        .atom ⟨"#%nlisp6", none, 20⟩], .atom ⟨"first", some 0, 1⟩],
      .list [.list [.atom ⟨"Cons", none, 2⟩, .atom ⟨"#%nlisp7", none, 23⟩,
        .atom ⟨"#%nlisp8", none, 26⟩], .atom ⟨"#%nlisp8", none, 26⟩]] := by
  decide

example : ∃ item,
    checkedTwoConsMetadata.get? 3 = some item ∧
    (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).offset = 3 ∧
    (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).name = "ys" ∧
    (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).type = item.type ∧
    (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).scopePath = item.scopePath := by
  have metadataExtracted : extractTypedMatchMetadataFromSources (.list .integer) []
      checkedTwoConsSchedule.sources 0 = some checkedTwoConsMetadata := rfl
  have materialized : materializeCheckedMatchBindingInterface checkedTwoConsInterface
      checkedTwoConsSchedule (.list .integer) [] = some checkedTwoConsMaterialized := by
    simp [checkedTwoConsMaterialized]
  have copied : copyCasesWithMacros [] 24 0 [] [] 4 checkedTwoConsCases =
      some (checkedTwoConsCopied.1, checkedTwoConsCopied.2) := by
    decide
  obtain ⟨copiedConstructor, copiedParameters, copiedBody, patternFuel,
      localRenames, copiedParameterTrees, afterPattern, copiedCaseBody, afterBody,
      patternAtoms, copiedAtoms, sourceCaseAt, outputCaseAt, patternLengthEq,
      sourceAtomShape, copiedAtomShape, patternNamesAccepted, renameShape,
      copiedLength, patternCounter, extractedPattern, extractedBody⟩ :=
    copyCasesWithMacros_profile_extract_bound_pattern_atoms checkedTwoConsSchedule.sources
      22 0 4 8 [] checkedTwoConsCopied.1 1 2 2 copied (by decide) (by decide) (by decide)
  have sourceAtomsExact : patternAtoms =
      [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
    have h := sourceCaseAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom patternAtoms =
        List.map Tree.atom [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
      rw [← sourceAtomShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have outputValue : checkedTwoConsCopied.1 =
      [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"#%nlisp5", none, 17⟩,
          .atom ⟨"#%nlisp6", none, 20⟩], .atom ⟨"first", some 0, 1⟩],
        .list [.list [.atom ⟨"Cons", none, 2⟩, .atom ⟨"#%nlisp7", none, 23⟩,
          .atom ⟨"#%nlisp8", none, 26⟩], .atom ⟨"#%nlisp8", none, 26⟩]] := by
    decide
  have copiedAtomsExact : copiedAtoms =
      [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] := by
    have h := outputCaseAt
    rw [outputValue] at h
    simp at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom copiedAtoms =
        List.map Tree.atom [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] := by
      rw [← copiedAtomShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  subst patternAtoms
  subst copiedAtoms
  have afterPatternEq : afterPattern = 8 := by
    simpa using patternCounter
  have sourceBodyExact : copiedBody = .atom ⟨"ys", none, 2⟩ := by
    have h := sourceCaseAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨_, bodyAt⟩
    exact bodyAt.symm
  obtain ⟨profileConstructor, profileParameters, profileBody, profileCopiedParameters,
      profileAfterPattern, profileCopiedBody, profileAfterBody, profilePatternAtoms,
      profileCopiedAtoms, profileCaseAt, profileOutputAt, profilePatternShape,
      profileCopiedShape, profileCounter, profileToken⟩ :=
    copyCasesWithMacros_profile_selected_body_atom_token
      checkedTwoConsSchedule.sources 22 0 4 8 [] checkedTwoConsCopied.1 1 2 2 copied
      (by decide) (by decide) (by decide)
  have profileSourcesExact : profilePatternAtoms =
      [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
    have h := profileCaseAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom profilePatternAtoms =
        List.map Tree.atom [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
      rw [← profilePatternShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have profileCopiesExact : profileCopiedAtoms =
      [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] := by
    have h := profileOutputAt
    rw [outputValue] at h
    simp at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom profileCopiedAtoms =
        List.map Tree.atom [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] := by
      rw [← profileCopiedShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have profileBodyExact : profileBody = .atom ⟨"ys", none, 2⟩ := by
    have h := profileCaseAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨_, bodyAt⟩
    exact bodyAt.symm
  have profileSelected : patternBinderStackLookup "ys" profilePatternAtoms
      profileCopiedAtoms = some (⟨"#%nlisp8", none, 26⟩, 1) := by
    rw [profileSourcesExact, profileCopiesExact]
    decide
  have profileActualBodyToken := profileToken "ys" ⟨"#%nlisp8", none, 26⟩
      ⟨"ys", none, 2⟩ 1 3 profileSelected rfl (by decide) profileBodyExact
  have _profileActualBodyToken : profileCopiedBody =
      .atom ⟨"#%nlisp8", none, 26⟩ := profileActualBodyToken.1
  have shiftedBody : ∃ shiftedCopy,
      copyWithMacros [] (referenceTreeFuel (.atom (⟨"ys", none, 2⟩ : Atom)))
        0 [] localRenames 8 (.atom ⟨"ys", none, 2⟩) = some (shiftedCopy, 8) ∧
      shiftedCopy = .atom ⟨"#%nlisp8", none, 26⟩ := by
    have acceptedPattern := extractedPattern
    rw [sourceAtomShape, copiedAtomShape, afterPatternEq] at acceptedPattern
    have selectedPattern : patternBinderStackLookup "ys"
        [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩]
        [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] =
          some (⟨"#%nlisp8", none, 26⟩, 1) := by decide
    exact copyPatternWithMacros_atom_case_body_reference_shifted_token
      [] patternFuel [] [] 4 2 0 [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩]
      [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩]
      ([.atom ⟨"#%nlisp7", none, 23⟩, .atom ⟨"#%nlisp8", none, 26⟩])
      localRenames "ys" ⟨"#%nlisp8", none, 26⟩ 1 ⟨"ys", none, 2⟩
      selectedPattern rfl acceptedPattern rfl 3 (by decide)
  obtain ⟨shiftedCopy, shiftedBodyAccepted, shiftedBodyShape⟩ := shiftedBody
  have positivePatternFuel : 1 ≤ patternFuel := by
    cases patternFuel with
    | zero => simp [copyPatternWithMacros, operations] at extractedPattern
    | succ fuel => omega
  have sameAtomBodyFuel := copyWithMacros_atom_fuel_irrelevant [] patternFuel
    (referenceTreeFuel (.atom (⟨"ys", none, 2⟩ : Atom))) 0 [] localRenames 8
    ⟨"ys", none, 2⟩ positivePatternFuel (by simp [referenceTreeFuel, treeNodeCount])
  have extractedBodyAt : copyWithMacros [] patternFuel 0 [] localRenames 8
      (.atom ⟨"ys", none, 2⟩) = some (copiedCaseBody, afterBody) := by
    rw [sourceBodyExact, afterPatternEq] at extractedBody
    exact extractedBody
  have acceptedPatternForGeneralization := extractedPattern
  rw [sourceAtomShape, copiedAtomShape, afterPatternEq] at acceptedPatternForGeneralization
  have generalizedFuelToken :=
    copyPatternWithMacros_atom_case_body_reference_shifted_token_at_fuel
      [] patternFuel [] [] 4 2 0 [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩]
      [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩]
      ([.atom ⟨"#%nlisp7", none, 23⟩, .atom ⟨"#%nlisp8", none, 26⟩])
      localRenames "ys" ⟨"#%nlisp8", none, 26⟩ 1 ⟨"ys", none, 2⟩
      (by decide) rfl acceptedPatternForGeneralization rfl 3 (by decide)
      patternFuel copiedCaseBody afterBody positivePatternFuel extractedBodyAt
  have _generalizedToken : copiedCaseBody =
      .atom ⟨"#%nlisp8", none, 26⟩ := generalizedFuelToken.1
  rw [sameAtomBodyFuel] at extractedBodyAt
  have extractedOutputEq : (copiedCaseBody, afterBody) = (shiftedCopy, 8) :=
    Option.some.inj (extractedBodyAt.symm.trans shiftedBodyAccepted)
  have _actualBodyToken : copiedCaseBody =
      .atom ⟨"#%nlisp8", none, 26⟩ := by
    calc
      copiedCaseBody = shiftedCopy := congrArg Prod.fst extractedOutputEq
      _ = .atom ⟨"#%nlisp8", none, 26⟩ := shiftedBodyShape
  have selected : patternBinderStackLookup "ys"
      [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩]
      [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] =
      some (⟨"#%nlisp8", none, 26⟩, 1) := by decide
  have binderAt : checkedTwoConsMaterialized.generated.binders.get? 3 =
      some ⟨3, "ys", .list .integer, [1]⟩ := by
    decide
  have caseBinderNames : extractTypedMatchCaseBinderNamesFromSources
      checkedTwoConsSchedule.sources 1 = some ["y", "ys"] := by decide
  obtain ⟨profileCtor, profileParams, profileCaseBody, profileCopiedParams,
      profileCopiedCaseBody, profileNameAtoms, profileNameCopies, profileNameCaseAt,
      profileNameOutputAt, profileNameLength, profileNameSourceShape, profileNameCopyShape,
      namesMatchProfile⟩ := copyCasesWithMacros_profile_extract_case_names_match
    checkedTwoConsSchedule.sources 22 0 4 8 [] checkedTwoConsCopied.1 1 2 2
    copied (by decide) (by decide) (by decide) ["y", "ys"] caseBinderNames
  have profileNameAtomsExact : profileNameAtoms =
      [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
    have h := profileNameCaseAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom profileNameAtoms =
        List.map Tree.atom [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
      rw [← profileNameSourceShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have caseNamesMatchFromProfile : ["y", "ys"] =
      [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩].map Atom.name := by
    rw [← profileNameAtomsExact]
    exact namesMatchProfile
  exact patternBinderStackLookup_checkedMatch_typed_descriptor
    checkedTwoConsInterface checkedTwoConsMaterialized checkedTwoConsSchedule
    (.list .integer) [] [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩]
    [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩]
    checkedTwoConsMetadata ["x", "xs", "y", "ys"] ["y", "ys"]
    1 2 2 2 metadataExtracted (by rfl) (by rfl) caseNamesMatchFromProfile (by rfl)
    (by rfl) (by rfl) (by rfl) materialized copied "ys" ⟨"#%nlisp8", none, 26⟩ 1
    selected ⟨3, "ys", .list .integer, [1]⟩ binderAt

example : ∃ (body copiedBody : Tree) (patternAtoms copiedAtoms : List Atom),
    body = .atom ⟨"ys", none, 2⟩ ∧
    copiedBody = .atom ⟨"#%nlisp8", none, 26⟩ ∧
    patternBinderStackLookup "ys" patternAtoms copiedAtoms =
      some (⟨"#%nlisp8", none, 26⟩, 1) ∧
    (∃ item, checkedTwoConsMetadata.get? 3 = some item ∧
      (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).offset = 3 ∧
      (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).name = "ys" ∧
      (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).type = item.type ∧
      (⟨3, "ys", .list .integer, [1]⟩ : GeneratedBinding).scopePath = item.scopePath ∧
      checkTypedBindingUseAtScopedVar checkedTwoConsMaterialized
        checkedTwoConsInstantiation
        ⟨.generated 3, "ys", item.type, none, item.scopePath⟩
        ([⟨instantiateGeneratedToken 4 3, item.type⟩] :
          NLisp.ScopedSyntax.Scope) .zero = true) := by
  have copied : copyCasesWithMacros [] 24 0 [] [] 4 checkedTwoConsCases =
      some (checkedTwoConsCopied.1, checkedTwoConsCopied.2) := by decide
  have metadataExtracted : extractTypedMatchMetadataFromSources (.list .integer) []
      checkedTwoConsSchedule.sources 0 = some checkedTwoConsMetadata := rfl
  have sourceNamesExtracted : extractTypedMatchBinderNamesFromSources
      checkedTwoConsSchedule.sources 0 = some ["x", "xs", "y", "ys"] := by decide
  have caseNamesExtracted : extractTypedMatchCaseBinderNamesFromSources
      checkedTwoConsSchedule.sources 1 = some ["y", "ys"] := by decide
  have materialized : materializeCheckedMatchBindingInterface checkedTwoConsInterface
      checkedTwoConsSchedule (.list .integer) [] = some checkedTwoConsMaterialized := by
    simp [checkedTwoConsMaterialized]
  obtain ⟨constructor, parameters, body, copiedParameters, copiedBody,
      patternAtoms, copiedAtoms, sourceAt, outputAt, sourceShape, copiedShape,
      selectedResults⟩ :=
    copyCasesWithMacros_profile_selected_body_token_typed_descriptor
      checkedTwoConsInterface checkedTwoConsMaterialized checkedTwoConsSchedule
      (.list .integer) [] checkedTwoConsMetadata ["x", "xs", "y", "ys"]
      ["y", "ys"] 1 2 2 2 metadataExtracted sourceNamesExtracted
      caseNamesExtracted (by decide) (by decide) (by decide) materialized
      22 0 4 checkedTwoConsCopied.2 [] copied (by decide) "ys"
      ⟨"ys", none, 2⟩ rfl
  have sourceAtomsExact : patternAtoms =
      [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
    have h := sourceAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom patternAtoms =
        List.map Tree.atom [⟨"y", none, 2⟩, ⟨"ys", none, 2⟩] := by
      rw [← sourceShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have copiedAtomsExact : copiedAtoms =
      [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] := by
    have h := outputAt
    have outputValue : checkedTwoConsCopied.1 =
        [.list [.list [.atom ⟨"Cons", none, 1⟩, .atom ⟨"#%nlisp5", none, 17⟩,
            .atom ⟨"#%nlisp6", none, 20⟩], .atom ⟨"first", some 0, 1⟩],
          .list [.list [.atom ⟨"Cons", none, 2⟩, .atom ⟨"#%nlisp7", none, 23⟩,
            .atom ⟨"#%nlisp8", none, 26⟩], .atom ⟨"#%nlisp8", none, 26⟩]] := by decide
    rw [outputValue] at h
    simp at h
    rcases h with ⟨⟨_, parametersAt⟩, _⟩
    have mapAt : List.map Tree.atom copiedAtoms =
        List.map Tree.atom [⟨"#%nlisp7", none, 23⟩, ⟨"#%nlisp8", none, 26⟩] := by
      rw [← copiedShape]
      exact parametersAt.symm
    exact treeAtomList_injective mapAt
  have selected : patternBinderStackLookup "ys" patternAtoms copiedAtoms =
      some (⟨"#%nlisp8", none, 26⟩, 1) := by
    rw [sourceAtomsExact, copiedAtomsExact]
    decide
  have binderAt : checkedTwoConsMaterialized.generated.binders.get? 3 =
      some ⟨3, "ys", .list .integer, [1]⟩ := by decide
  obtain ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, bodyToken⟩ :=
    selectedResults ⟨"#%nlisp8", none, 26⟩ 1
      ⟨3, "ys", .list .integer, [1]⟩ selected binderAt
  have bodyExact : body = .atom ⟨"ys", none, 2⟩ := by
    have h := sourceAt
    simp [checkedTwoConsCases] at h
    rcases h with ⟨_, bodyAt⟩
    exact bodyAt.symm
  have tokenExact := bodyToken bodyExact
  have selectedUseTransport := copyCasesWithMacros_profile_selected_descriptor_typed_use
    checkedTwoConsMaterialized checkedTwoConsInstantiation 4 "ys" none
    patternAtoms copiedAtoms checkedTwoConsMetadata 2 2 rfl (by
      intro selectedAtom localIndex binder selected binderAt
      obtain ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, _bodyToken⟩ :=
        selectedResults selectedAtom localIndex binder selected binderAt
      exact ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq⟩)
  obtain ⟨typedItem, typedItemAt, _typedOffsetEq, _typedNameEq, _typedTypeEq,
      _typedScopeEq, typedUseAccepted⟩ := selectedUseTransport
    ⟨"#%nlisp8", none, 26⟩ 1 ⟨3, "ys", .list .integer, [1]⟩ selected binderAt
  have sameItem : typedItem = item := Option.some.inj (typedItemAt.symm.trans itemAt)
  subst typedItem
  exact ⟨body, copiedBody, patternAtoms, copiedAtoms, bodyExact, tokenExact,
    selected, ⟨item, itemAt, offsetEq, nameEq, typeEq, scopeEq, typedUseAccepted⟩⟩
