import NLisp.ProofSharing.AbstractSyntax
import NLisp.TypedExpansion

/-! # Candidate boundary data for reusable derivations

This file defines the certificate schema and a structural well-formedness
check only. It deliberately does not call the check `checkInterface`: rule
selection, external binding realization, visibility, and semantic
compatibility are Phase 2 obligations and are not discharged by shape checks.
-/

namespace NLisp.ProofSharing

open NLisp.CMacroCopy NLisp.TypedExpansion

structure RuleDependency where
  origin : Nat
  macroName : String
  arity : Nat
  rule : Tree
  deriving Repr

structure HoleContract where
  slot : Nat
  type : Ty
  deriving DecidableEq, Repr

/-- An external binding is addressed by an abstract slot. Visibility records
the lexical boundary at which the slot is available; it is not inferred from
the printed name. -/
structure ExternalBinding where
  slot : Nat
  name : String
  type : Ty
  origin : Option Nat
  visibleAt : List Nat
  deriving DecidableEq, Repr

/-- Rigid entries retain concrete identities and definition origins. They
cannot be changed by an instantiation. -/
structure RigidBinding where
  identity : Nat
  name : String
  type : Ty
  origin : Option Nat
  deriving DecidableEq, Repr

/-- Generated binders are represented by relative counter offsets. `scopePath`
records their lexical introduction boundary; freshness and cross-child
disjointness are checked by later instantiation rules. -/
structure GeneratedBinding where
  offset : Nat
  name : String
  type : Ty
  scopePath : List Nat
  deriving DecidableEq, Repr

structure FreshProfile where
  count : Nat
  binders : List GeneratedBinding
  deriving Repr

structure BindingInterface where
  ruleDependencies : List RuleDependency
  holeContracts : List HoleContract
  externalBindings : List ExternalBinding
  rigidBindings : List RigidBinding
  generated : FreshProfile
  inputTypes : List Ty
  outputType : Ty
  deriving Repr

/-- A lexical declaration path is visible from the same path or any nested
path. Paths are constructor indices from the typed syntax traversal. -/
inductive ScopePathPrefix : List Nat → List Nat → Prop where
  | nil (path : List Nat) : ScopePathPrefix [] path
  | cons {declPath path index} : ScopePathPrefix declPath path →
      ScopePathPrefix (index :: declPath) (index :: path)

/-- Executable prefix test used by interface visibility checks. -/
def scopePathPrefixBool : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | head :: declPath, otherHead :: path =>
      decide (head = otherHead) && scopePathPrefixBool declPath path

theorem scopePathPrefixBool_eq_true_iff (declPath path : List Nat) :
    scopePathPrefixBool declPath path = true ↔ ScopePathPrefix declPath path := by
  induction declPath generalizing path with
  | nil => simp [scopePathPrefixBool, ScopePathPrefix.nil]
  | cons head tail ih =>
      cases path with
      | nil =>
          simp [scopePathPrefixBool]
          intro prefixProof
          cases prefixProof
      | cons otherHead rest =>
          simp only [scopePathPrefixBool, Bool.and_eq_true,
            decide_eq_true_eq]
          constructor
          · rintro ⟨sameHead, tailPrefix⟩
            cases sameHead
            exact ScopePathPrefix.cons ((ih rest).mp tailPrefix)
          · intro prefixProof
            cases prefixProof with
            | cons tailProof => exact ⟨rfl, (ih rest).mpr tailProof⟩

instance (declPath path : List Nat) : Decidable (ScopePathPrefix declPath path) :=
  decidable_of_iff (scopePathPrefixBool declPath path = true)
    (scopePathPrefixBool_eq_true_iff declPath path)

theorem scopePathPrefix_refl (path : List Nat) : ScopePathPrefix path path := by
  induction path with
  | nil => exact .nil []
  | cons index tail ih => exact .cons ih

theorem scopePathPrefix_trans {ancestor descendant nested : List Nat}
    (ancestorOfDescendant : ScopePathPrefix ancestor descendant)
    (descendantOfNested : ScopePathPrefix descendant nested) :
    ScopePathPrefix ancestor nested := by
  induction ancestorOfDescendant generalizing nested with
  | nil path => exact .nil nested
  | cons ancestorStep ih =>
      cases descendantOfNested with
      | cons childStep => exact .cons (ih childStep)

/-- Typed, scope-indexed evidence about one occurrence of a binding in an
abstract expansion. This is the input boundary for checking interface
visibility; extraction of these records from the typed expansion derivation
is a separate proof obligation. -/
structure TypedBindingUse where
  binding : AbstractBinding
  name : String
  type : Ty
  origin : Option Nat
  scopePath : List Nat
  deriving Repr

/-- Proposition-level interpretation of whether one occurrence is admitted
by an interface's external, rigid, or generated binding declarations. -/
def BindingInterface.AdmitsTypedBindingUse
    (interface : BindingInterface) (use : TypedBindingUse) : Prop :=
  match use.binding with
  | .builtin _ => True
  | .rigid identity =>
      ∃ entry, entry ∈ interface.rigidBindings ∧
        entry.identity = identity ∧ entry.name = use.name ∧
        entry.type = use.type ∧ entry.origin = use.origin
  | .external slot =>
      ∃ entry, entry ∈ interface.externalBindings ∧
        entry.slot = slot ∧ entry.name = use.name ∧
        entry.type = use.type ∧ entry.origin = use.origin ∧
        ScopePathPrefix entry.visibleAt use.scopePath
  | .generated offset =>
      ∃ entry, entry ∈ interface.generated.binders ∧
        entry.offset = offset ∧ entry.name = use.name ∧
        entry.type = use.type ∧ ScopePathPrefix entry.scopePath use.scopePath

instance (interface : BindingInterface) (use : TypedBindingUse) :
    Decidable (interface.AdmitsTypedBindingUse use) := by
  cases binding : use.binding <;>
    simp only [BindingInterface.AdmitsTypedBindingUse, binding] <;> infer_instance

/-- Executable typed binding use check, including lexical visibility. -/
def checkTypedBindingUse (interface : BindingInterface)
    (use : TypedBindingUse) : Bool :=
  decide (interface.AdmitsTypedBindingUse use)

theorem checkTypedBindingUse_sound (interface : BindingInterface)
    (use : TypedBindingUse) (accepted : checkTypedBindingUse interface use = true) :
    interface.AdmitsTypedBindingUse use := by
  exact of_decide_eq_true accepted

theorem checkTypedBindingUse_complete (interface : BindingInterface)
    (use : TypedBindingUse) (admitted : interface.AdmitsTypedBindingUse use) :
    checkTypedBindingUse interface use = true := by
  exact decide_eq_true admitted

theorem checkTypedBindingUse_eq_true_iff (interface : BindingInterface)
    (use : TypedBindingUse) :
    checkTypedBindingUse interface use = true ↔
      interface.AdmitsTypedBindingUse use := by
  constructor
  · exact checkTypedBindingUse_sound interface use
  · exact checkTypedBindingUse_complete interface use

/-- Check that the interface's typed hole contracts form exactly the ordered
input boundary: slots are `0 .. n-1`, and the slot types equal `inputTypes`.
This validates internal schema consistency; it does not prove that a concrete
macro invocation's captured terms have these types. -/
def checkHoleContractsAgainstInputs (contracts : List HoleContract)
    (inputTypes : List Ty) : Bool :=
  decide (contracts.map HoleContract.slot = List.range inputTypes.length) &&
    decide (contracts.map HoleContract.type = inputTypes)

theorem checkHoleContractsAgainstInputs_sound
    (contracts : List HoleContract) (inputTypes : List Ty)
    (accepted : checkHoleContractsAgainstInputs contracts inputTypes = true) :
    contracts.map HoleContract.slot = List.range inputTypes.length ∧
      contracts.map HoleContract.type = inputTypes := by
  simp only [checkHoleContractsAgainstInputs, Bool.and_eq_true] at accepted
  exact ⟨of_decide_eq_true accepted.1, of_decide_eq_true accepted.2⟩

theorem checkHoleContractsAgainstInputs_eq_true_iff
    (contracts : List HoleContract) (inputTypes : List Ty) :
    checkHoleContractsAgainstInputs contracts inputTypes = true ↔
      contracts.map HoleContract.slot = List.range inputTypes.length ∧
        contracts.map HoleContract.type = inputTypes := by
  constructor
  · exact checkHoleContractsAgainstInputs_sound contracts inputTypes
  · rintro ⟨slotsAgree, typesAgree⟩
    simp [checkHoleContractsAgainstInputs, slotsAgree, typesAgree]

def BindingInterface.inputContractsWellFormedBool (interface : BindingInterface) : Bool :=
  checkHoleContractsAgainstInputs interface.holeContracts interface.inputTypes

/-- Check that an interface's ordered input and output types agree with a
typed macro contract, while also validating the slot-to-input schema. -/
def BindingInterface.checkMacroContract (interface : BindingInterface)
    (contract : MacroContract arguments result) : Bool :=
  interface.inputContractsWellFormedBool &&
    decide (interface.inputTypes = arguments) &&
    decide (interface.outputType = result)

theorem BindingInterface.checkMacroContract_sound
    (interface : BindingInterface) (contract : MacroContract arguments result)
    (accepted : interface.checkMacroContract contract = true) :
    interface.inputContractsWellFormedBool = true ∧
      interface.inputTypes = arguments ∧ interface.outputType = result := by
  simp only [checkMacroContract, Bool.and_eq_true] at accepted
  rcases accepted with ⟨schemaAndInput, outputTypeAgrees⟩
  rcases schemaAndInput with ⟨schema, inputTypesAgree⟩
  exact ⟨schema, of_decide_eq_true inputTypesAgree,
    of_decide_eq_true outputTypeAgrees⟩

theorem BindingInterface.checkMacroContract_eq_true_iff
    (interface : BindingInterface) (contract : MacroContract arguments result) :
    interface.checkMacroContract contract = true ↔
      interface.inputContractsWellFormedBool = true ∧
        interface.inputTypes = arguments ∧ interface.outputType = result := by
  constructor
  · exact interface.checkMacroContract_sound contract
  · rintro ⟨schema, inputTypesAgree, outputTypeAgree⟩
    simp [checkMacroContract, schema, inputTypesAgree, outputTypeAgree]

/-- A checked interface/contract boundary lets the typed contract substitution
theorem conclude the result at the interface's declared output type. -/
theorem BindingInterface.macroContractInstantiation_hasType
    (interface : BindingInterface) (contract : MacroContract arguments result)
    (substitution : Sub arguments Γ)
    (accepted : interface.checkMacroContract contract = true) :
    HasType Γ (contract.instantiate substitution).erase interface.outputType := by
  have outputType := interface.checkMacroContract_sound contract accepted |>.2.2
  rw [outputType]
  exact contract.instantiate_hasType substitution

def distinctKeys {α β : Type} [DecidableEq β] (key : α → β) : List α → Bool
  | [] => true
  | head :: tail => tail.all (fun other => key head != key other) && distinctKeys key tail

theorem distinctKeys_map {α β : Type} [DecidableEq β] (key : α → β)
    (values : List α) :
    distinctKeys key values = distinctKeys id (values.map key) := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      have allMap (items : List α) :
          items.all (fun other => key head != key other) =
            (items.map key).all (fun other => key head != other) := by
        induction items with
        | nil => rfl
        | cons item rest restIH => simp [restIH]
      simp only [distinctKeys, ih]
      rw [allMap]
      rfl

/-- Structural admissibility for the interface payload. This is intentionally
weaker than semantic compatibility: it checks duplicate abstract slots and
offset bounds, not whether the rules, types, identities, or visibility agree
with a concrete expansion environment. -/
def BindingInterface.nonGeneratedStructureWellFormedBool
    (interface : BindingInterface) : Bool :=
  distinctKeys (fun dependency =>
      (dependency.origin, dependency.macroName, dependency.arity))
      interface.ruleDependencies &&
  distinctKeys HoleContract.slot interface.holeContracts &&
  distinctKeys ExternalBinding.slot interface.externalBindings &&
  distinctKeys RigidBinding.identity interface.rigidBindings &&
  interface.inputContractsWellFormedBool

def FreshProfile.structurallyWellFormedBool (profile : FreshProfile) : Bool :=
  distinctKeys GeneratedBinding.offset profile.binders &&
  profile.binders.all (fun binder => decide (binder.offset < profile.count))

def BindingInterface.structurallyWellFormedBool (interface : BindingInterface) : Bool :=
  interface.nonGeneratedStructureWellFormedBool &&
    interface.generated.structurallyWellFormedBool

def BindingInterface.StructurallyWellFormed (interface : BindingInterface) : Prop :=
  interface.structurallyWellFormedBool = true

def checkInterfaceStructure (interface : BindingInterface) : Bool :=
  interface.structurallyWellFormedBool

theorem checkInterfaceStructure_sound (interface : BindingInterface)
    (accepted : checkInterfaceStructure interface = true) :
    interface.StructurallyWellFormed := accepted

end NLisp.ProofSharing
