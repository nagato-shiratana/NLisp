import NLisp.ProofSharing.BindingInterface
import NLisp.ExpansionCertificate
import NLisp.MacroContractPreservation

/-! # Rule-dependency extraction from checked tree certificates

This module extracts the exact `(origin, rule)` payloads occurring at macro
steps. It does not yet extract hole contracts, binding visibility, generated
binder descriptors, or type boundaries, so the result is a rule-dependency
footprint rather than a complete `BindingInterface`.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.ExpansionCertificate

/-- Parameter names accepted by the source rule shape: every positional
parameter must be an atom. -/
def cParameterNames? : List Tree → Option (List String)
  | [] => some []
  | .atom parameter :: parameters => do
      return parameter.name :: (← cParameterNames? parameters)
  | _ => none

/-- Name and ordered parameter list carried by a well-shaped rule AST. -/
def ruleDependencyParameterInfo? (rule : Tree) : Option (String × List String) :=
  match rule with
  | .list [.list (.atom pattern :: parameters), _, _, _] =>
      (cParameterNames? parameters).map (fun names => (pattern.name, names))
  | _ => none

/-- The parameter names of a rule that has the shape consumed by
`CExpansion.matchRule`. -/
def ruleDependencyParameterNames? (rule : Tree) : Option (List String) :=
  (ruleDependencyParameterInfo? rule).map Prod.snd

/-- Decode the ordered `(parameter name, Syntax type)` rows stored in a typed
macro rule. -/
def cTypedInputContracts? : List Tree →
    Option (List (String × NLisp.TypedExpansion.Ty))
  | [] => some []
  | .list [.atom name, .list [.atom syntaxHead, typeTree]] :: contracts => do
      if syntaxHead.name == "Syntax" then
        let inputType ← NLisp.MacroContractPreservation.readType typeTree
        let tail ← cTypedInputContracts? contracts
        return (name.name, inputType) :: tail
      else none
  | _ => none

structure TypedRuleContractInfo where
  macroName : String
  parameterNames : List String
  inputContracts : List (String × NLisp.TypedExpansion.Ty)
  inputNames : List String
  inputTypes : List NLisp.TypedExpansion.Ty
  outputType : NLisp.TypedExpansion.Ty
  templateBody : Tree
  inputNamesFromContracts : inputNames = inputContracts.map Prod.fst
  inputTypesFromContracts : inputTypes = inputContracts.map Prod.snd
  inputNamesAgree : inputNames = parameterNames
  parameterNamesUnique : distinctKeys id parameterNames = true
  deriving Repr

/-- Convert an ordered rule input-type vector to zero-based hole slots. -/
def typedRuleHoleContractsFrom (nextSlot : Nat) :
    List NLisp.TypedExpansion.Ty → List HoleContract
  | [] => []
  | inputType :: rest =>
      ⟨nextSlot, inputType⟩ :: typedRuleHoleContractsFrom (nextSlot + 1) rest

/-- The typed macro-rule decoder exposes its input types as explicit,
zero-based hole contracts. -/
def TypedRuleContractInfo.holeContracts (info : TypedRuleContractInfo) :
    List HoleContract := typedRuleHoleContractsFrom 0 info.inputTypes

/-- Proposition-level description of a consecutively numbered slot vector. -/
def SequentialHoleSlotsFrom (nextSlot : Nat) : List Nat → Prop
  | [] => True
  | slot :: rest => slot = nextSlot ∧ SequentialHoleSlotsFrom (nextSlot + 1) rest

theorem typedRuleHoleContractsFrom_slotsSequential (nextSlot : Nat)
    (types : List NLisp.TypedExpansion.Ty) :
    SequentialHoleSlotsFrom nextSlot
      ((typedRuleHoleContractsFrom nextSlot types).map HoleContract.slot) := by
  induction types generalizing nextSlot with
  | nil => simp [typedRuleHoleContractsFrom, SequentialHoleSlotsFrom]
  | cons head tail ih =>
      simp [typedRuleHoleContractsFrom, SequentialHoleSlotsFrom, ih]

theorem typedRuleHoleContractsFrom_types (nextSlot : Nat)
    (types : List NLisp.TypedExpansion.Ty) :
    (typedRuleHoleContractsFrom nextSlot types).map HoleContract.type = types := by
  induction types generalizing nextSlot with
  | nil => rfl
  | cons head tail ih =>
      simp [typedRuleHoleContractsFrom, ih]

theorem TypedRuleContractInfo.holeContracts_types (info : TypedRuleContractInfo) :
    info.holeContracts.map HoleContract.type = info.inputTypes := by
  exact typedRuleHoleContractsFrom_types 0 info.inputTypes

theorem TypedRuleContractInfo.holeContracts_slotsSequential
    (info : TypedRuleContractInfo) :
    SequentialHoleSlotsFrom 0 (info.holeContracts.map HoleContract.slot) := by
  simpa [TypedRuleContractInfo.holeContracts] using
    typedRuleHoleContractsFrom_slotsSequential 0 info.inputTypes

/-- The retained typed input rows simultaneously determine the ordered rule
names and the macro-contract context types. -/
theorem TypedRuleContractInfo.inputContracts_aligned
    (info : TypedRuleContractInfo) :
    info.inputContracts.map Prod.fst = info.parameterNames ∧
      info.inputContracts.map Prod.snd = info.inputTypes := by
  constructor
  · rw [← info.inputNamesFromContracts]
    exact info.inputNamesAgree
  · exact info.inputTypesFromContracts.symm

/-- Decode a complete typed rule contract, accepting it only when the input
contract rows follow the pattern parameter order and parameter names are
unique. -/
def typedRuleContractInfo? (rule : Tree) : Option TypedRuleContractInfo :=
  match rule with
  | .list [.list (.atom pattern :: parameters), .list contracts,
      .list [.atom outputConstructor, outputType], templateBody] => do
      let parameterNames ← cParameterNames? parameters
      let inputContracts ← cTypedInputContracts? contracts
      let resultType ← NLisp.MacroContractPreservation.readType outputType
      let inputNames := inputContracts.map Prod.fst
      let inputTypes := inputContracts.map Prod.snd
      if outputConstructor.name = "Syntax" then
        if namesAgree : inputNames = parameterNames then
          if namesUnique : distinctKeys id parameterNames = true then
            return {
              macroName := pattern.name
              parameterNames := parameterNames
              inputContracts := inputContracts
              inputNames := inputNames
              inputTypes := inputTypes
              outputType := resultType
              templateBody := templateBody
              inputNamesFromContracts := rfl
              inputTypesFromContracts := rfl
              inputNamesAgree := namesAgree
              parameterNamesUnique := namesUnique
            }
          else none
        else none
      else none
  | _ => none

/-- Successful typed-rule decoding preserves the source rule's head, ordered
parameter names, and exact body. These projections let downstream proofs
reuse the decoded contract without separately asserting which AST fields it
came from. -/
theorem typedRuleContractInfo?_retains_rule_fields
    (pattern : Atom) (parameters contracts : List Tree)
    (outputConstructor : Atom) (outputType body : Tree)
    (info : TypedRuleContractInfo)
    (decoded : typedRuleContractInfo?
      (.list [.list (.atom pattern :: parameters), .list contracts,
        .list [.atom outputConstructor, outputType], body]) = some info) :
    info.macroName = pattern.name ∧
      cParameterNames? parameters = some info.parameterNames ∧
      info.templateBody = body := by
  cases parameterNames : cParameterNames? parameters with
  | none => simp [typedRuleContractInfo?, parameterNames] at decoded
  | some names =>
      cases inputContracts : cTypedInputContracts? contracts with
      | none => simp [typedRuleContractInfo?, parameterNames, inputContracts] at decoded
      | some rows =>
          cases resultType : NLisp.MacroContractPreservation.readType outputType with
          | none =>
              simp [typedRuleContractInfo?, parameterNames, inputContracts,
                resultType] at decoded
          | some outputTy =>
              by_cases isSyntax : outputConstructor.name = "Syntax"
              · by_cases namesAgree : rows.map Prod.fst = names
                · by_cases namesUnique : distinctKeys id names = true
                  · simp [typedRuleContractInfo?, parameterNames, inputContracts,
                      resultType, isSyntax, namesAgree, namesUnique] at decoded
                    have infoEq := decoded
                    rw [← infoEq]
                    exact ⟨rfl, by simp [parameterNames], rfl⟩
                  · simp [typedRuleContractInfo?, parameterNames, inputContracts,
                      resultType, isSyntax, namesAgree, namesUnique] at decoded
                · simp [typedRuleContractInfo?, parameterNames, inputContracts,
                    resultType, isSyntax, namesAgree] at decoded
              · simp [typedRuleContractInfo?, parameterNames, inputContracts,
                  resultType, isSyntax] at decoded

/-- Metadata that `CExpansion.matchRule` reads from a syntax-rules rule. The
interface footprint accepts only source-valid parameter lists: the C parser
rejects duplicate macro parameter identifiers before expansion. -/
def ruleDependencyMetadata? (rule : Tree) : Option (String × Nat) :=
  match ruleDependencyParameterInfo? rule with
  | some (name, parameters) =>
      if distinctKeys id parameters then some (name, parameters.length) else none
  | none => none

theorem ruleDependencyMetadata?_parameter_names
    {rule : Tree} {name : String} {arity : Nat}
    (metadata : ruleDependencyMetadata? rule = some (name, arity)) :
    ∃ parameters, ruleDependencyParameterNames? rule = some parameters ∧
      distinctKeys id parameters = true ∧ parameters.length = arity := by
  unfold ruleDependencyMetadata? at metadata
  cases infoEq : ruleDependencyParameterInfo? rule with
  | none => simp [infoEq] at metadata
  | some info =>
      rcases info with ⟨macroName, parameters⟩
      simp only [infoEq] at metadata
      split at metadata
      · simp only [Option.some.injEq, Prod.mk.injEq] at metadata
        rcases metadata with ⟨rfl, arityEq⟩
        refine ⟨parameters, ?_, ?_, ?_⟩
        · simp [ruleDependencyParameterNames?, infoEq]
        · assumption
        · exact arityEq
      · simp at metadata

/-- Build the cached name/arity fields from the retained rule tree. -/
def extractRuleDependency (origin : Nat) (rule : Tree) : Option RuleDependency :=
  (ruleDependencyMetadata? rule).map fun metadata =>
    ⟨origin, metadata.1, metadata.2, rule⟩

def checkRuleDependencyRecord (dependency : RuleDependency) : Bool :=
  ruleDependencyMetadata? dependency.rule == some (dependency.macroName, dependency.arity)

theorem checkRuleDependencyRecord_sound (dependency : RuleDependency)
    (accepted : checkRuleDependencyRecord dependency = true) :
    ruleDependencyMetadata? dependency.rule = some (dependency.macroName, dependency.arity) := by
  unfold checkRuleDependencyRecord at accepted
  cases metadata : ruleDependencyMetadata? dependency.rule with
  | none => simp [metadata] at accepted
  | some pair =>
      cases pair with
      | mk name arity =>
          simp [metadata] at accepted
          rcases accepted with ⟨nameEq, arityEq⟩
          subst name arity
          simpa [metadata]

theorem extractRuleDependency_consistent (origin : Nat) (rule : Tree)
    (dependency : RuleDependency) (extracted : extractRuleDependency origin rule = some dependency) :
    dependency.origin = origin ∧
      ruleDependencyMetadata? dependency.rule = some (dependency.macroName, dependency.arity) := by
  unfold extractRuleDependency at extracted
  cases metadata : ruleDependencyMetadata? rule with
  | none => simp [metadata] at extracted
  | some pair =>
      cases pair with
      | mk name arity =>
          simp [metadata] at extracted
          cases extracted
          exact ⟨rfl, by simpa [metadata]⟩

def extractRuleDependencies : Certificate → List (Nat × Tree)
  | .refl _ => []
  | .congList _ _ child => extractRuleDependencies child
  | .macroStep origin _ _ _ rule _ _ => [(origin, rule)]
  | .trans first second =>
      extractRuleDependencies first ++ extractRuleDependencies second

/-- Number of rule applications in a tree derivation. This count tracks
repeated uses, unlike a set-valued footprint. -/
def macroStepCount : Certificate → Nat
  | .refl _ => 0
  | .congList _ _ child => macroStepCount child
  | .macroStep _ _ _ _ _ _ _ => 1
  | .trans first second => macroStepCount first + macroStepCount second

theorem extractRuleDependencies_length (certificate : Certificate) :
    (extractRuleDependencies certificate).length = macroStepCount certificate := by
  induction certificate with
  | refl tree => rfl
  | congList pre suffix child ih => simpa [extractRuleDependencies, macroStepCount] using ih
  | macroStep origin fuel fresh final rule input output => rfl
  | trans first second ihFirst ihSecond =>
      simp [extractRuleDependencies, macroStepCount, ihFirst, ihSecond]

private theorem mem_append_iff {α : Type} (left right : List α) (value : α) :
    value ∈ left ++ right ↔ value ∈ left ∨ value ∈ right := by
  induction left with
  | nil => simp
  | cons head tail ih => simp [ih, or_assoc]

inductive UsesRule : Certificate → Nat × Tree → Prop where
  | macroStep (origin fuel fresh final rule input output) :
      UsesRule (.macroStep origin fuel fresh final rule input output) (origin, rule)
  | congList (pre suffix child key) :
      UsesRule child key → UsesRule (.congList pre suffix child) key
  | transLeft (first second key) :
      UsesRule first key → UsesRule (.trans first second) key
  | transRight (first second key) :
      UsesRule second key → UsesRule (.trans first second) key

theorem usesRule_mem_extract (certificate : Certificate) (key : Nat × Tree)
    (used : UsesRule certificate key) : key ∈ extractRuleDependencies certificate := by
  induction used with
  | macroStep origin fuel fresh final rule input output =>
      simp [extractRuleDependencies]
  | congList pre suffix child key used ih =>
      simpa [extractRuleDependencies] using ih
  | transLeft first second key used ih =>
      exact mem_append_iff _ _ _ |>.2 (Or.inl ih)
  | transRight first second key used ih =>
      exact mem_append_iff _ _ _ |>.2 (Or.inr ih)

theorem extracted_rule_dependencies_are_declared
    (rules : List (Nat × Tree)) (certificate : Certificate)
    (accepted : ExpansionCertificate.check rules certificate = true) :
    ∀ key ∈ extractRuleDependencies certificate, key ∈ rules := by
  intro key member
  induction certificate with
  | refl tree => simp [extractRuleDependencies] at member
  | congList pre suffix child ih =>
      have childAccepted : ExpansionCertificate.check rules child = true := by
        simpa [ExpansionCertificate.check] using accepted
      exact ih childAccepted (by simpa [extractRuleDependencies] using member)
  | macroStep origin fuel fresh final rule input output =>
      simp [extractRuleDependencies] at member
      subst key
      have stepAccepted :
          ExpansionCertificate.checkStep rules origin fuel fresh final rule input output = true := by
        simpa [ExpansionCertificate.check] using accepted
      obtain ⟨_, _, declared, _, _⟩ := ExpansionCertificate.checkStep_sound stepAccepted
      exact declared
  | trans first second ihFirst ihSecond =>
      simp only [ExpansionCertificate.check, Bool.and_eq_true] at accepted
      change key ∈ extractRuleDependencies first ++ extractRuleDependencies second at member
      rw [mem_append_iff] at member
      rcases member with firstMember | secondMember
      · exact ihFirst accepted.1.1 firstMember
      · exact ihSecond accepted.1.2 secondMember

/-- The rule portion of a claimed binding interface must cover exactly the
certificate's set of used rules. Repeated uses in the derivation do not require
duplicate interface rows. Each retained record is checked against its
AST-derived macro name/arity and the declared environment. This checker covers
only rule dependencies, not bindings, freshness, or type contracts. -/
def ruleDependencyKeys (dependencies : List RuleDependency) : List (Nat × Tree) :=
  dependencies.map fun dependency => (dependency.origin, dependency.rule)

/-- Reconstruct the rule-dependency records from a checked tree derivation.
Malformed rule shapes fail explicitly; names and arities are copied from the
retained AST rather than accepted as producer-supplied claims. -/
def extractRuleDependencyRecords : List (Nat × Tree) → Option (List RuleDependency)
  | [] => some []
  | (origin, rule) :: tail => do
      let head ← extractRuleDependency origin rule
      let rest ← extractRuleDependencyRecords tail
      pure (head :: rest)

def extractCertificateRuleDependencies (certificate : Certificate) :
    Option (List RuleDependency) :=
  extractRuleDependencyRecords (extractRuleDependencies certificate)

theorem extractRuleDependencyRecords_keys (keys : List (Nat × Tree))
    (dependencies : List RuleDependency)
    (extracted : extractRuleDependencyRecords keys = some dependencies) :
    ruleDependencyKeys dependencies = keys := by
  induction keys generalizing dependencies with
  | nil => simp [extractRuleDependencyRecords] at extracted; subst dependencies; rfl
  | cons key tail ih =>
      cases key with
      | mk origin rule =>
          simp only [extractRuleDependencyRecords, Option.bind_eq_bind, Option.bind_some]
            at extracted
          cases headResult : extractRuleDependency origin rule with
          | none => simp [headResult] at extracted
          | some head =>
              simp only [headResult, Option.some_bind] at extracted
              cases tailResult : extractRuleDependencyRecords tail with
              | none => simp [tailResult] at extracted
              | some rest =>
                  simp only [tailResult, Option.some_bind, Option.pure_def,
                    Option.some.injEq] at extracted
                  cases extracted
                  cases metadata : ruleDependencyMetadata? rule with
                  | none => simp [extractRuleDependency, metadata] at headResult
                  | some pair =>
                      cases pair with
                      | mk name arity =>
                          simp [extractRuleDependency, metadata] at headResult
                          cases headResult
                          have tailKeys : ruleDependencyKeys rest = tail :=
                            ih rest tailResult
                          change (origin, rule) :: ruleDependencyKeys rest =
                            (origin, rule) :: tail
                          rw [tailKeys]

noncomputable def ruleDependencyFootprintAgrees (certificate : Certificate)
    (dependencies : List RuleDependency) : Bool :=
  (extractRuleDependencies certificate).all
      (fun key => decide (key ∈ ruleDependencyKeys dependencies)) &&
    dependencies.all (fun dependency =>
      decide ((dependency.origin, dependency.rule) ∈ extractRuleDependencies certificate))

/-- Check the set-valued rule footprint of a derivation. A derivation may use
one rule many times while its interface records that rule only once. -/
noncomputable def checkRuleDependencyFootprint (rules : List (Nat × Tree))
    (certificate : Certificate) (dependencies : List RuleDependency) : Bool :=
  ruleDependencyFootprintAgrees certificate dependencies &&
    dependencies.all (fun dependency =>
      checkRuleDependencyRecord dependency &&
        decide ((dependency.origin, dependency.rule) ∈ rules))

theorem checkRuleDependencyFootprint_sound
    (rules : List (Nat × Tree)) (certificate : Certificate)
    (dependencies : List RuleDependency)
    (accepted : checkRuleDependencyFootprint rules certificate dependencies = true) :
    (∀ key, key ∈ extractRuleDependencies certificate →
        key ∈ ruleDependencyKeys dependencies) ∧
      (∀ dependency, dependency ∈ dependencies →
        (dependency.origin, dependency.rule) ∈ extractRuleDependencies certificate) ∧
      ∀ dependency, dependency ∈ dependencies →
        checkRuleDependencyRecord dependency = true ∧
          (dependency.origin, dependency.rule) ∈ rules := by
  simp only [checkRuleDependencyFootprint, Bool.and_eq_true] at accepted
  rcases accepted with ⟨footprintAgree, allValid⟩
  simp only [ruleDependencyFootprintAgrees, Bool.and_eq_true] at footprintAgree
  have coversUses : ∀ key, key ∈ extractRuleDependencies certificate →
      key ∈ ruleDependencyKeys dependencies := by
    have each := List.all_eq_true.mp footprintAgree.1
    intro key member
    exact of_decide_eq_true (each key member)
  have noUnused : ∀ dependency, dependency ∈ dependencies →
      (dependency.origin, dependency.rule) ∈ extractRuleDependencies certificate := by
    have each := List.all_eq_true.mp footprintAgree.2
    intro dependency member
    exact of_decide_eq_true (each dependency member)
  have eachValid := List.all_eq_true.mp allValid
  refine ⟨coversUses, noUnused, ?_⟩
  intro dependency member
  have valid := eachValid dependency member
  rcases (show checkRuleDependencyRecord dependency = true ∧
      decide ((dependency.origin, dependency.rule) ∈ rules) = true by
        simpa only [Bool.and_eq_true] using valid) with ⟨metadata, declared⟩
  exact ⟨metadata, of_decide_eq_true declared⟩

/-- The checked rule-dependency footprint in a `BindingInterface` supplies the
selected-rule membership premise needed by a transported `checkStep`. This is
stronger than `checkInterfaceStructure`, which only validates duplicate keys
and generated offsets. -/
theorem BindingInterface.ruleDependency_mem_of_checked_footprint
    (rules : List (Nat × Tree)) (certificate : Certificate)
    (interface : BindingInterface) (dependency : RuleDependency)
    (accepted : checkRuleDependencyFootprint rules certificate
      interface.ruleDependencies = true)
    (member : dependency ∈ interface.ruleDependencies) :
    (dependency.origin, dependency.rule) ∈ rules :=
  ((checkRuleDependencyFootprint_sound rules certificate interface.ruleDependencies
    accepted).2.2 dependency member).2

/-- A checked interface footprint carries a source-shaped, duplicate-free
ordered parameter-name list for each declared rule dependency. This excludes
the manually constructible but source-parser-invalid duplicate-name case. -/
theorem BindingInterface.ruleDependency_parameter_names_unique_of_checked_footprint
    (rules : List (Nat × Tree)) (certificate : Certificate)
    (interface : BindingInterface) (dependency : RuleDependency)
    (accepted : checkRuleDependencyFootprint rules certificate
      interface.ruleDependencies = true)
    (member : dependency ∈ interface.ruleDependencies) :
    ∃ names, ruleDependencyParameterNames? dependency.rule = some names ∧
      distinctKeys id names = true := by
  have recordAccepted :=
    (checkRuleDependencyFootprint_sound rules certificate interface.ruleDependencies
      accepted).2.2 dependency member |>.1
  obtain ⟨names, namesMatch, namesUnique, _arity⟩ :=
    ruleDependencyMetadata?_parameter_names
      (checkRuleDependencyRecord_sound dependency recordAccepted)
  exact ⟨names, namesMatch, namesUnique⟩

/-- Check that one selected rule's ordered typed input/output contract agrees
with the typed contract and interface boundary. `typedRuleContractInfo?`
also checks input-name order and parameter-name uniqueness. -/
def BindingInterface.checkMacroContractAgainstRule
    (interface : BindingInterface) (dependency : RuleDependency)
    (contract : NLisp.TypedExpansion.MacroContract arguments result) : Bool :=
  interface.checkMacroContract contract &&
    match typedRuleContractInfo? dependency.rule with
    | none => false
    | some info => decide
        (info.macroName = dependency.macroName ∧
          info.parameterNames.length = dependency.arity ∧
          info.inputTypes = arguments ∧ info.outputType = result)

/-- A successful rule/typed-contract check recovers the exact ordered type
boundary from the rule AST and preserves the interface result boundary. -/
theorem BindingInterface.checkMacroContractAgainstRule_sound
    (interface : BindingInterface) (dependency : RuleDependency)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (accepted : interface.checkMacroContractAgainstRule dependency contract = true) :
    interface.inputTypes = arguments ∧ interface.outputType = result ∧
      ∃ info, typedRuleContractInfo? dependency.rule = some info ∧
        info.macroName = dependency.macroName ∧
        info.parameterNames.length = dependency.arity ∧
        info.inputTypes = arguments ∧ info.outputType = result := by
  unfold BindingInterface.checkMacroContractAgainstRule at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨interfaceAccepted, ruleAccepted⟩ := accepted
  have boundary := interface.checkMacroContract_sound contract interfaceAccepted
  cases ruleInfo : typedRuleContractInfo? dependency.rule with
  | none => simp [ruleInfo] at ruleAccepted
  | some info =>
      simp only [ruleInfo] at ruleAccepted
      rcases of_decide_eq_true ruleAccepted with
        ⟨nameEq, arityEq, inputsEq, outputEq⟩
      rcases boundary with ⟨_, inputsBoundary, outputBoundary⟩
      exact ⟨inputsBoundary, outputBoundary, info, rfl,
        nameEq, arityEq, inputsEq, outputEq⟩

theorem checkRuleDependencyFootprint_complete
    (rules : List (Nat × Tree)) (certificate : Certificate)
    (dependencies : List RuleDependency)
    (coversUses : ∀ key, key ∈ extractRuleDependencies certificate →
      key ∈ ruleDependencyKeys dependencies)
    (noUnused : ∀ dependency, dependency ∈ dependencies →
      (dependency.origin, dependency.rule) ∈ extractRuleDependencies certificate)
    (metadataValid : ∀ dependency, dependency ∈ dependencies →
      checkRuleDependencyRecord dependency = true)
    (declared : ∀ dependency, dependency ∈ dependencies →
      (dependency.origin, dependency.rule) ∈ rules) :
    checkRuleDependencyFootprint rules certificate dependencies = true := by
  simp only [checkRuleDependencyFootprint, Bool.and_eq_true]
  constructor
  · simp only [ruleDependencyFootprintAgrees, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro key member
      exact decide_eq_true (coversUses key member)
    · apply List.all_eq_true.mpr
      intro dependency member
      exact decide_eq_true (noUnused dependency member)
  · apply List.all_eq_true.mpr
    intro dependency member
    simp only [Bool.and_eq_true]
    exact ⟨metadataValid dependency member, decide_eq_true (declared dependency member)⟩

end NLisp.ProofSharing
