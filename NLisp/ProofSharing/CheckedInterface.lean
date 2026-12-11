import NLisp.ProofSharing.Instantiation

/-! # Combined executable interface validation

This boundary composes structural schema checks, a typed macro contract,
scope-indexed binding-use checks, and abstract-tree reference coverage. The
typed-use list is explicit evidence supplied by extraction; proving that an
extractor returns every occurrence remains a separate obligation.
-/

namespace NLisp.ProofSharing

def checkTypedBindingUses (interface : BindingInterface) :
    List TypedBindingUse → Bool
  | [] => true
  | use :: rest => checkTypedBindingUse interface use &&
      checkTypedBindingUses interface rest

def TypedBindingUsesAdmitted (interface : BindingInterface)
    (uses : List TypedBindingUse) : Prop :=
  ∀ use, use ∈ uses → interface.AdmitsTypedBindingUse use

theorem checkTypedBindingUses_eq_true_iff (interface : BindingInterface)
    (uses : List TypedBindingUse) :
    checkTypedBindingUses interface uses = true ↔
      TypedBindingUsesAdmitted interface uses := by
  induction uses with
  | nil => simp [checkTypedBindingUses, TypedBindingUsesAdmitted]
  | cons head tail ih =>
      simp only [checkTypedBindingUses, Bool.and_eq_true,
        TypedBindingUsesAdmitted, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨headAccepted, tailAccepted⟩
        constructor
        · exact (checkTypedBindingUse_eq_true_iff interface head).mp headAccepted
        · exact ih.mp tailAccepted
      · rintro ⟨headAdmitted, tailAdmitted⟩
        constructor
        · exact (checkTypedBindingUse_eq_true_iff interface head).mpr headAdmitted
        · exact ih.mpr tailAdmitted

/-- Full boundary checker for one typed abstract derivation payload. It
requires a structurally valid interface, matching macro input/output types,
admission of every supplied scope-indexed typed binding use, and declaration
of every external/generated reference found in the abstract tree. -/
def checkInterfaceForTypedTree (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (uses : List TypedBindingUse) (tree : AbstractTree) : Bool :=
  checkInterfaceStructure interface &&
    interface.checkMacroContract contract &&
    checkTypedBindingUses interface uses &&
    checkInterfaceTreeBindingCoverage interface tree

theorem checkInterfaceForTypedTree_eq_true_iff (interface : BindingInterface)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (uses : List TypedBindingUse) (tree : AbstractTree) :
    checkInterfaceForTypedTree interface contract uses tree = true ↔
      checkInterfaceStructure interface = true ∧
      (interface.inputContractsWellFormedBool = true ∧
        interface.inputTypes = arguments ∧ interface.outputType = result) ∧
      TypedBindingUsesAdmitted interface uses ∧
      interfaceCoversAbstractTreeBindings interface tree := by
  simp only [checkInterfaceForTypedTree, Bool.and_eq_true, and_assoc,
    BindingInterface.checkMacroContract_eq_true_iff,
    checkTypedBindingUses_eq_true_iff,
    checkInterfaceTreeBindingCoverage_eq_true_iff]

def ScopedTypedBindingUsesValid (interface : BindingInterface)
    (instantiation : BindingInstantiation) (uses : List TypedScopedBindingUse) : Prop :=
  ∀ occurrence, occurrence ∈ uses →
    interface.AdmitsTypedBindingUse occurrence.use ∧
      (∃ binding, instantiation.Valid binding ∧
        instantiation.realize binding =
          NLisp.ScopedSyntax.bindingId occurrence.scope occurrence.value ∧
        binding = occurrence.use.binding) ∧
      (resolveScopedVariable occurrence.scope occurrence.value).type =
        occurrence.use.type

theorem checkTypedScopedBindingUses_eq_true_iff (interface : BindingInterface)
    (instantiation : BindingInstantiation) (uses : List TypedScopedBindingUse) :
    checkTypedScopedBindingUses interface instantiation uses = true ↔
      ScopedTypedBindingUsesValid interface instantiation uses := by
  constructor
  · intro accepted occurrence member
    exact checkTypedScopedBindingUses_sound interface instantiation uses
      occurrence member accepted
  · intro valid
    apply checkTypedScopedBindingUses_complete
    intro occurrence member
    obtain ⟨admitted, ⟨binding, bindingValid, realizes, bindingEq⟩, typeEq⟩ :=
      valid occurrence member
    exact checkTypedBindingUseAtIdentity_complete interface instantiation
      occurrence.use (NLisp.ScopedSyntax.bindingId occurrence.scope occurrence.value) admitted
      ⟨binding, bindingValid, realizes, bindingEq⟩

/-- Stronger combined boundary checker. Every typed use is tied to a real
de Bruijn variable, its interface type/scope admission, and the concrete
identity selected by the supplied instantiation. -/
def checkInterfaceForResolvedTypedTree (interface : BindingInterface)
    (instantiation : BindingInstantiation)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (uses : List TypedScopedBindingUse) (tree : AbstractTree) : Bool :=
  (checkInterfaceStructure interface && interface.checkMacroContract contract) &&
    (checkTypedScopedBindingUses interface instantiation uses &&
      checkInterfaceTreeBindingCoverage interface tree)

theorem checkInterfaceForResolvedTypedTree_eq_true_iff
    (interface : BindingInterface) (instantiation : BindingInstantiation)
    (contract : NLisp.TypedExpansion.MacroContract arguments result)
    (uses : List TypedScopedBindingUse) (tree : AbstractTree) :
    checkInterfaceForResolvedTypedTree interface instantiation contract uses tree = true ↔
      checkInterfaceStructure interface = true ∧
      (interface.inputContractsWellFormedBool = true ∧
        interface.inputTypes = arguments ∧ interface.outputType = result) ∧
      ScopedTypedBindingUsesValid interface instantiation uses ∧
      interfaceCoversAbstractTreeBindings interface tree := by
  simp only [checkInterfaceForResolvedTypedTree, Bool.and_eq_true, and_assoc,
    BindingInterface.checkMacroContract_eq_true_iff,
    checkTypedScopedBindingUses_eq_true_iff,
    checkInterfaceTreeBindingCoverage_eq_true_iff]

end NLisp.ProofSharing
