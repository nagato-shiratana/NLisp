import NLisp.ProofSharing.SharedInterfaceExtraction

open NLisp.CMacroCopy NLisp.ProofSharing

def sharedInterfaceRule : Tree :=
  .list [.list [.atom ⟨"m", none, 10⟩, .atom ⟨"x", none, 11⟩],
    .list [.list [.atom ⟨"x", none, 12⟩,
      .list [.atom ⟨"Syntax", none, 13⟩, .atom ⟨"Integer", none, 14⟩]]],
    .list [.atom ⟨"Syntax", none, 15⟩, .atom ⟨"Integer", none, 16⟩],
    .atom ⟨"x", none, 17⟩]

def sharedInterfaceArgument : Tree := .atom ⟨"value", none, 30⟩
def sharedInterfaceInput : Tree :=
  .list [.atom ⟨"m", none, 29⟩, sharedInterfaceArgument]

def sharedInterfaceRules : List (Nat × Tree) := [(7, sharedInterfaceRule)]
def sharedInterfaceDependency : RuleDependency :=
  ⟨7, "m", 1, sharedInterfaceRule⟩

def untypedSharedRule : Tree :=
  .list [.list [.atom ⟨"u", none, 40⟩], .list [], .list [],
    .atom ⟨"literal", none, 41⟩]
def untypedSharedDependency : RuleDependency :=
  ⟨8, "u", 0, untypedSharedRule⟩
def untypedSharedDAG : SharedDAGCertificate :=
  ⟨[.macroStep 8 2 0 0 untypedSharedRule
      (.list [.atom ⟨"u", none, 42⟩]) (.atom ⟨"literal", none, 41⟩)]⟩

def repeatedSharedMacroDAG : SharedDAGCertificate :=
  ⟨[.macroStep 7 2 0 0 sharedInterfaceRule sharedInterfaceInput
        sharedInterfaceArgument,
    .macroStep 7 2 0 0 sharedInterfaceRule sharedInterfaceInput
        sharedInterfaceArgument]⟩

def sharedMacroInterface : BindingInterface :=
  { ruleDependencies := [sharedInterfaceDependency]
    holeContracts := [⟨0, .integer⟩]
    externalBindings := []
    rigidBindings := []
    generated := ⟨0, []⟩
    inputTypes := [.integer]
    outputType := .integer }

example : checkSharedDAG sharedInterfaceRules repeatedSharedMacroDAG = true := by
  decide

example : extractSharedDAGRuleUses repeatedSharedMacroDAG.entries =
    [(7, sharedInterfaceRule), (7, sharedInterfaceRule)] := rfl

/-- An accepted DAG with source-valid rule metadata can reconstruct its
ordered dependency records automatically, preserving repeated rows. -/
example : ∃ dependencies,
    extractRuleDependencyRecords
        (extractSharedDAGRuleUses repeatedSharedMacroDAG.entries) = some dependencies ∧
      ruleDependencyKeys dependencies =
        extractSharedDAGRuleUses repeatedSharedMacroDAG.entries := by
  apply extractAcceptedSharedDAGRuleDependencies sharedInterfaceRules
    repeatedSharedMacroDAG (by decide)
  intro origin rule member
  simp [sharedInterfaceRules] at member
  rcases member with ⟨rfl, rfl⟩
  exact ⟨("m", 1), rfl⟩

/-- For a typed source rule, extraction also certifies that every reconstructed
dependency decodes to the same typed macro name and arity. -/
example : ∃ dependencies,
    extractRuleDependencyRecords
        (extractSharedDAGRuleUses repeatedSharedMacroDAG.entries) = some dependencies ∧
      ruleDependencyKeys dependencies =
        extractSharedDAGRuleUses repeatedSharedMacroDAG.entries ∧
      ∀ dependency, dependency ∈ dependencies →
        ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity := by
  apply extractAcceptedTypedSharedDAGRuleDependencies sharedInterfaceRules
    repeatedSharedMacroDAG (by decide)
  intro origin rule member
  simp [sharedInterfaceRules] at member
  rcases member with ⟨rfl, rfl⟩
  obtain ⟨info, decoded, _, _⟩ :=
    checkTypedRuleDependencyRecord_sound sharedInterfaceDependency (by decide)
  exact ⟨info, decoded⟩

/-- The automatically reconstructed typed dependency list satisfies the
production shared-DAG rule-footprint gate. -/
example : ∃ dependencies,
    extractRuleDependencyRecords
        (extractSharedDAGRuleUses repeatedSharedMacroDAG.entries) = some dependencies ∧
      checkSharedDAGRuleFootprint sharedInterfaceRules repeatedSharedMacroDAG
        dependencies = true := by
  apply extractAcceptedTypedSharedDAGRuleDependencies_pass_footprint
    sharedInterfaceRules repeatedSharedMacroDAG (by decide)
  intro origin rule member
  simp [sharedInterfaceRules] at member
  rcases member with ⟨rfl, rfl⟩
  obtain ⟨info, decoded, _, _⟩ :=
    checkTypedRuleDependencyRecord_sound sharedInterfaceDependency (by decide)
  exact ⟨info, decoded⟩

/-- An already checked footprint can be used to reconstruct dependencies
without validating unrelated rules in the environment. -/
example : ∃ dependencies,
    extractRuleDependencyRecords
        (extractSharedDAGRuleUses repeatedSharedMacroDAG.entries) = some dependencies ∧
      ruleDependencyKeys dependencies =
        extractSharedDAGRuleUses repeatedSharedMacroDAG.entries ∧
      ∀ dependency, dependency ∈ dependencies →
        (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
          info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity) ∧
        (dependency.origin, dependency.rule) ∈ sharedInterfaceRules :=
  extractSharedDAGRuleDependencies_of_checkedFootprint sharedInterfaceRules
    repeatedSharedMacroDAG [sharedInterfaceDependency] (by decide)

example : checkInterfaceStructure sharedMacroInterface = true := by decide

/-- A dependency with only the untyped four-field matcher shape is rejected by
the shared-DAG interface gate. -/
example : checkSharedDAGRuleFootprint [(8, untypedSharedRule)] untypedSharedDAG
    [untypedSharedDependency] = false := by decide

/-- The producer-free checker still rejects a syntactically extractable rule
that does not decode as a typed macro contract. -/
example : checkSharedDAGWithExtractedRuleFootprintFresh
    [(8, untypedSharedRule)] untypedSharedDAG = false := by decide

/-- Repeated macro rows in a checked shared DAG are covered by one unique
interface dependency record. -/
example : checkSharedDAGWithRuleInterface sharedInterfaceRules
    repeatedSharedMacroDAG sharedMacroInterface = true := by decide

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (interface : BindingInterface)
    (accepted : checkSharedDAGWithRuleInterface rules certificate interface = true) :
    checkSharedDAG rules certificate = true ∧
      interface.StructurallyWellFormed ∧
      (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
          key ∈ ruleDependencyKeys interface.ruleDependencies) ∧
      (∀ dependency, dependency ∈ interface.ruleDependencies →
          (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) ∧
      (∀ dependency, dependency ∈ interface.ruleDependencies →
          (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
            info.macroName = dependency.macroName ∧
            info.parameterNames.length = dependency.arity) ∧
          (dependency.origin, dependency.rule) ∈ rules) :=
  checkSharedDAGWithRuleInterface_sound rules certificate interface accepted

example (rules : List (Nat × Tree)) (certificate : SharedDAGCertificate)
    (dependencies : List RuleDependency)
    (accepted : checkSharedDAGWithRuleFootprintFresh rules certificate dependencies = true) :
    checkSharedDAG rules certificate = true ∧
      NLisp.CExpansion.disjointIntervals certificate.freshIntervals = true ∧
      (∀ key, key ∈ extractSharedDAGRuleUses certificate.entries →
          key ∈ ruleDependencyKeys dependencies) ∧
      (∀ dependency, dependency ∈ dependencies →
          (dependency.origin, dependency.rule) ∈ extractSharedDAGRuleUses certificate.entries) ∧
      (∀ dependency, dependency ∈ dependencies →
          (∃ info, typedRuleContractInfo? dependency.rule = some info ∧
            info.macroName = dependency.macroName ∧
            info.parameterNames.length = dependency.arity) ∧
          (dependency.origin, dependency.rule) ∈ rules) :=
  checkSharedDAGWithRuleFootprintFresh_sound rules certificate dependencies accepted

#print axioms checkSharedDAGRuleFootprint_sound
#print axioms checkSharedDAGWithRuleFootprintFresh_sound
#print axioms checkSharedDAGWithRuleInterface_sound
#print axioms typedRuleContractInfo_metadata_agrees_any
#print axioms extractAcceptedSharedDAGRuleDependencies
#print axioms extractAcceptedTypedSharedDAGRuleDependencies
#print axioms extractAcceptedTypedSharedDAGRuleDependencies_pass_footprint
#print axioms extractSharedDAGRuleDependencies_of_checkedFootprint
