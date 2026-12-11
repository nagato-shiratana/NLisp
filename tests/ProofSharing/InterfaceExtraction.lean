import NLisp.ProofSharing.InterfaceExtraction

open NLisp.CMacroCopy NLisp.ExpansionCertificate NLisp.ProofSharing
open NLisp.TypedExpansion

def metadataRule : Tree :=
  .list [.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 1⟩],
         .list [], .list [], .list []]

example : ruleDependencyMetadata? metadataRule = some ("m", 1) := rfl

def typedMetadataRule : Tree :=
  .list [.list [.atom ⟨"m", none, 10⟩, .atom ⟨"x", none, 11⟩],
    .list [.list [.atom ⟨"x", none, 12⟩,
      .list [.atom ⟨"Syntax", none, 13⟩, .atom ⟨"Integer", none, 14⟩]]],
    .list [.atom ⟨"Syntax", none, 15⟩, .atom ⟨"Integer", none, 16⟩],
    .atom ⟨"x", none, 17⟩]

example : typedRuleContractInfo? typedMetadataRule = some
    ⟨"m", ["x"], [("x", .integer)], ["x"], [.integer], .integer,
      .atom ⟨"x", none, 17⟩, rfl, rfl, rfl, rfl⟩ := rfl

def typedWrongNameRule : Tree :=
  .list [.list [.atom ⟨"m", none, 10⟩, .atom ⟨"x", none, 11⟩],
    .list [.list [.atom ⟨"y", none, 12⟩,
      .list [.atom ⟨"Syntax", none, 13⟩, .atom ⟨"Integer", none, 14⟩]]],
    .list [.atom ⟨"Syntax", none, 15⟩, .atom ⟨"Integer", none, 16⟩],
    .atom ⟨"x", none, 17⟩]

example : typedRuleContractInfo? typedWrongNameRule = none := rfl

def duplicateParameterRule : Tree :=
  .list [.list [.atom ⟨"m", none, 0⟩, .atom ⟨"x", none, 1⟩,
      .atom ⟨"x", none, 2⟩],
    .list [], .list [], .list []]

example : ruleDependencyMetadata? duplicateParameterRule = none := rfl

example : ∃ names,
    ruleDependencyParameterNames? metadataRule = some names ∧
      distinctKeys id names = true ∧ names.length = 1 := by
  obtain ⟨names, namesEq, namesDistinct, nameCount⟩ :=
    ruleDependencyMetadata?_parameter_names (rule := metadataRule)
      (name := "m") (arity := 1) rfl
  exact ⟨names, namesEq, namesDistinct, nameCount⟩

def metadataDependency : RuleDependency := ⟨7, "m", 1, metadataRule⟩

example : checkRuleDependencyRecord metadataDependency = true := rfl

def wrongArityDependency : RuleDependency := ⟨7, "m", 2, metadataRule⟩

example : checkRuleDependencyRecord wrongArityDependency = false := rfl

example : extractRuleDependency 7 metadataRule = some metadataDependency := rfl

def oneRuleCertificate : Certificate :=
  .macroStep 7 0 0 0 metadataRule (.atom ⟨"m", none, 0⟩) (.atom ⟨"m", none, 0⟩)

example : extractRuleDependencies oneRuleCertificate = [(7, metadataRule)] := rfl

example : extractCertificateRuleDependencies oneRuleCertificate =
    some [metadataDependency] := rfl

example (keys : List (Nat × Tree)) (dependencies : List RuleDependency)
    (extracted : extractRuleDependencyRecords keys = some dependencies) :
    ruleDependencyKeys dependencies = keys :=
  extractRuleDependencyRecords_keys keys dependencies extracted

def exactOneRuleFootprint : List RuleDependency := [metadataDependency]

def oneRuleInterface : BindingInterface :=
  { ruleDependencies := exactOneRuleFootprint
    holeContracts := []
    externalBindings := []
    rigidBindings := []
    generated := ⟨0, []⟩
    inputTypes := []
    outputType := .integer }

example : checkHoleContractsAgainstInputs [⟨0, .integer⟩] [.integer] = true := by
  decide

example : checkHoleContractsAgainstInputs [⟨0, .integer⟩] [.boolean] = false := by
  decide

example : checkHoleContractsAgainstInputs [⟨1, .integer⟩] [.integer] = false := by
  decide

example : checkInterfaceStructure
    { oneRuleInterface with holeContracts := [⟨0, .integer⟩], inputTypes := [.integer] } = true := by
  decide

example : checkInterfaceStructure
    { oneRuleInterface with holeContracts := [⟨0, .integer⟩], inputTypes := [.boolean] } = false := by
  decide

example (contracts : List HoleContract) (inputTypes : List NLisp.TypedExpansion.Ty)
    (accepted : checkHoleContractsAgainstInputs contracts inputTypes = true) :
    contracts.map HoleContract.slot = List.range inputTypes.length ∧
      contracts.map HoleContract.type = inputTypes :=
  checkHoleContractsAgainstInputs_sound contracts inputTypes accepted

def integerHoleTypedInterface : BindingInterface :=
  { oneRuleInterface with
    holeContracts := [⟨0, .integer⟩]
    inputTypes := [.integer]
    outputType := .integer }

def integerIdentityContract : MacroContract [.integer] .integer :=
  ⟨.var .zero⟩

def typedMetadataDependency : RuleDependency :=
  ⟨7, "m", 1, typedMetadataRule⟩

def typedMetadataInterface : BindingInterface :=
  { oneRuleInterface with
    ruleDependencies := [typedMetadataDependency]
    holeContracts := [⟨0, .integer⟩]
    inputTypes := [.integer]
    outputType := .integer }

example : typedMetadataInterface.checkMacroContractAgainstRule
    typedMetadataDependency integerIdentityContract = true := by decide

def booleanIdentityContract : MacroContract [.boolean] .boolean :=
  ⟨.var .zero⟩

example : typedMetadataInterface.checkMacroContractAgainstRule
    typedMetadataDependency booleanIdentityContract = false := by decide

example : integerHoleTypedInterface.checkMacroContract integerIdentityContract = true := by
  decide

example :
    ({ integerHoleTypedInterface with outputType := .boolean }).checkMacroContract
      integerIdentityContract = false := by
  decide

example : HasType []
    (integerIdentityContract.instantiate
      (singleHoleSub (.int 42 : Expr [] .integer))).erase .integer := by
  apply BindingInterface.macroContractInstantiation_hasType integerHoleTypedInterface
    integerIdentityContract (singleHoleSub (.int 42 : Expr [] .integer))
  decide

example : checkRuleDependencyFootprint [(7, metadataRule)] oneRuleCertificate
    exactOneRuleFootprint = true := by decide

def repeatedOneRuleCertificate : Certificate :=
  .trans oneRuleCertificate oneRuleCertificate

example : extractRuleDependencies repeatedOneRuleCertificate =
    [(7, metadataRule), (7, metadataRule)] := rfl

/-- An interface stores a dependency once even when its derivation reuses the
same rule more than once. -/
example : checkRuleDependencyFootprint [(7, metadataRule)]
    repeatedOneRuleCertificate exactOneRuleFootprint = true := by decide

example : checkInterfaceStructure
    { oneRuleInterface with ruleDependencies := [metadataDependency, metadataDependency] } =
    false := by decide

example : checkRuleDependencyFootprint [(7, metadataRule)] oneRuleCertificate
    [wrongArityDependency] = false := by decide

example : checkRuleDependencyFootprint [] oneRuleCertificate
    exactOneRuleFootprint = false := by decide

example : (7, metadataRule) ∈ [(7, metadataRule)] := by
  apply BindingInterface.ruleDependency_mem_of_checked_footprint
    [(7, metadataRule)] oneRuleCertificate oneRuleInterface metadataDependency
  · decide
  · simp [oneRuleInterface, exactOneRuleFootprint]

example : ∃ names,
    ruleDependencyParameterNames? metadataRule = some names ∧
      distinctKeys id names = true := by
  apply BindingInterface.ruleDependency_parameter_names_unique_of_checked_footprint
    [(7, metadataRule)] oneRuleCertificate oneRuleInterface metadataDependency
  · decide
  · simp [oneRuleInterface, exactOneRuleFootprint]

example (rules : List (Nat × Tree)) (certificate : Certificate)
    (dependencies : List RuleDependency)
    (accepted : checkRuleDependencyFootprint rules certificate dependencies = true) :
    (∀ key, key ∈ extractRuleDependencies certificate →
        key ∈ ruleDependencyKeys dependencies) ∧
      (∀ dependency, dependency ∈ dependencies →
        (dependency.origin, dependency.rule) ∈ extractRuleDependencies certificate) ∧
      ∀ dependency, dependency ∈ dependencies →
        checkRuleDependencyRecord dependency = true ∧
          (dependency.origin, dependency.rule) ∈ rules :=
  checkRuleDependencyFootprint_sound rules certificate dependencies accepted

example (rules : List (Nat × Tree)) (certificate : Certificate)
    (dependencies : List RuleDependency)
    (coversUses : ∀ key, key ∈ extractRuleDependencies certificate →
      key ∈ ruleDependencyKeys dependencies)
    (noUnused : ∀ dependency, dependency ∈ dependencies →
      (dependency.origin, dependency.rule) ∈ extractRuleDependencies certificate)
    (metadataValid : ∀ dependency, dependency ∈ dependencies →
      checkRuleDependencyRecord dependency = true)
    (declared : ∀ dependency, dependency ∈ dependencies →
      (dependency.origin, dependency.rule) ∈ rules) :
    checkRuleDependencyFootprint rules certificate dependencies = true :=
  checkRuleDependencyFootprint_complete rules certificate dependencies
    coversUses noUnused metadataValid declared

example : (extractRuleDependencies oneRuleCertificate).length =
    macroStepCount oneRuleCertificate := rfl

example (certificate : Certificate) :
    (extractRuleDependencies certificate).length = macroStepCount certificate :=
  extractRuleDependencies_length certificate

example (origin : Nat) (rule : Tree) (dependency : RuleDependency)
    (extracted : extractRuleDependency origin rule = some dependency) :
    dependency.origin = origin ∧
      ruleDependencyMetadata? dependency.rule = some (dependency.macroName, dependency.arity) :=
  extractRuleDependency_consistent origin rule dependency extracted

example (certificate : Certificate) (key : Nat × Tree)
    (used : UsesRule certificate key) :
    key ∈ extractRuleDependencies certificate :=
  usesRule_mem_extract certificate key used

example (rules : List (Nat × Tree)) (certificate : Certificate)
    (accepted : NLisp.ExpansionCertificate.check rules certificate = true)
    (key : Nat × Tree) (member : key ∈ extractRuleDependencies certificate) :
    key ∈ rules :=
  extracted_rule_dependencies_are_declared rules certificate accepted key member

#print axioms usesRule_mem_extract
#print axioms extracted_rule_dependencies_are_declared
#print axioms extractRuleDependencies_length
#print axioms checkRuleDependencyRecord_sound
#print axioms extractRuleDependency_consistent
#print axioms checkRuleDependencyFootprint_sound
#print axioms checkRuleDependencyFootprint_complete
#print axioms BindingInterface.ruleDependency_mem_of_checked_footprint
#print axioms checkHoleContractsAgainstInputs_sound
#print axioms BindingInterface.checkMacroContract_sound
#print axioms BindingInterface.macroContractInstantiation_hasType
#print axioms extractRuleDependencyRecords_keys
#print axioms ruleDependencyMetadata?_parameter_names
#print axioms
  BindingInterface.ruleDependency_parameter_names_unique_of_checked_footprint
#print axioms
  BindingInterface.checkMacroContractAgainstRule_sound
