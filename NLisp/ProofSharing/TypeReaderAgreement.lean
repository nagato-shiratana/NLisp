import NLisp.ExpansionLowering
import NLisp.MacroContractPreservation

/-! # Type-reader agreement for binding metadata

The source checker and typed macro reader use different type languages.
This module makes the conversion partial: source-level type variables have no
runtime representation in `TypedExpansion.Ty`. -/

namespace NLisp.ProofSharing

open NLisp.CBindingWalk

mutual
  /-- Convert a closed source type to its typed-expansion runtime type.
  N-ary source function types become curried typed arrows. -/
  def surfaceTyToTyped? : NLisp.Surface.Ty → Option NLisp.TypedExpansion.Ty
    | .boolean => some .boolean
    | .integer => some .integer
    | .float => some .floating
    | .string => some .string
    | .character => some .character
    | .unit => some .unit
    | .var _ => none
    | .list element => surfaceTyToTyped? element |>.map NLisp.TypedExpansion.Ty.list
    | .option element => surfaceTyToTyped? element |>.map NLisp.TypedExpansion.Ty.option
    | .fn arguments result => do
        let arguments ← surfaceTysToTyped? arguments
        let result ← surfaceTyToTyped? result
        pure (arguments.foldr NLisp.TypedExpansion.Ty.fn result)
  termination_by type => sizeOf type
  decreasing_by all_goals simp_wf; omega

  def surfaceTysToTyped? : List NLisp.Surface.Ty → Option (List NLisp.TypedExpansion.Ty)
    | [] => some []
    | head :: tail => do
        let head ← surfaceTyToTyped? head
        let tail ← surfaceTysToTyped? tail
        pure (head :: tail)
  termination_by types => sizeOf types
  decreasing_by all_goals simp_wf; omega
end

/-- On atomic closed type names, the fuel-indexed source checker and the
unbounded typed metadata reader produce the same runtime type after erasing
the binding walk's selected-identity annotation. -/
theorem sourceTypeAtom_macroTypeReader_agree
    (fuel : Nat) (atom : NLisp.CMacroCopy.Atom) (selected : Nat)
    (type : NLisp.Surface.Ty)
    (sourceRead : NLisp.ExpansionLowering.readType (fuel + 1) []
      (.atom atom selected) = some type) :
    NLisp.MacroContractPreservation.readType
      (Node.erase (.atom atom selected)) = surfaceTyToTyped? type := by
  simp only [NLisp.ExpansionLowering.readType, NLisp.ExpansionLowering.indexOf,
    List.nil, ↓reduceIte] at sourceRead
  cases atom with
  | mk name identity =>
    simp [NLisp.MacroContractPreservation.readType, Node.erase,
      surfaceTyToTyped?] at sourceRead ⊢
    split at sourceRead <;> split <;> simp_all <;>
      first | (subst type; rfl) | contradiction

mutual
  theorem sourceType_macroTypeReader_agree
      (fuel : Nat) (node : Node) (type : NLisp.Surface.Ty)
      (sourceRead : NLisp.ExpansionLowering.readType fuel [] node = some type) :
      NLisp.MacroContractPreservation.readType (Node.erase node) =
        surfaceTyToTyped? type := by
    cases fuel with
    | zero =>
        simp [ExpansionLowering.readType] at sourceRead
    | succ fuel =>
        cases node with
        | atom atom selected =>
            exact sourceTypeAtom_macroTypeReader_agree fuel atom selected type sourceRead
        | list nodes =>
            cases nodes with
            | nil => simp [ExpansionLowering.readType] at sourceRead
            | cons head rest =>
                cases rest with
                | nil => simp [ExpansionLowering.readType] at sourceRead
                | cons element rest2 =>
                    cases rest2 with
                    | nil =>
                        cases elementRead : ExpansionLowering.readType fuel [] element with
                        | none => simp [ExpansionLowering.readType, elementRead] at sourceRead
                        | some elementType =>
                            have childAgree :=
                              sourceType_macroTypeReader_agree fuel element elementType
                                (by simpa [elementRead])
                            cases headName : ExpansionLowering.name head with
                            | none => simp [ExpansionLowering.readType, headName, elementRead] at sourceRead
                            | some constructor =>
                                by_cases hList : constructor = "List"
                                · subst constructor
                                  simp [ExpansionLowering.readType, headName, elementRead] at sourceRead
                                  subst type
                                  cases head with
                                  | atom headAtom selected =>
                                      have headSpelling : headAtom.name = "List" := by
                                        simpa [ExpansionLowering.name] using headName
                                      rw [CBindingWalk.erase_list_eq_map]
                                      change MacroContractPreservation.readType
                                        (.list [.atom headAtom, Node.erase element]) = _
                                      simp only [surfaceTyToTyped?]
                                      rw [← childAgree]
                                      cases read : MacroContractPreservation.readType
                                          (Node.erase element) <;>
                                        simp [MacroContractPreservation.readType,
                                          headSpelling, surfaceTyToTyped?, read]
                                  | list headNodes =>
                                      simp [ExpansionLowering.name] at headName
                                · by_cases hOption : constructor = "Option"
                                  · subst constructor
                                    simp [ExpansionLowering.readType, headName, elementRead] at sourceRead
                                    simp [hList] at sourceRead
                                    have typeEq : type = .option elementType := sourceRead.symm
                                    subst type
                                    cases head with
                                    | atom headAtom selected =>
                                        have headSpelling : headAtom.name = "Option" := by
                                          simpa [ExpansionLowering.name] using headName
                                        rw [CBindingWalk.erase_list_eq_map]
                                        change MacroContractPreservation.readType
                                          (.list [.atom headAtom, Node.erase element]) = _
                                        simp only [surfaceTyToTyped?]
                                        rw [← childAgree]
                                        have namesDiffer : ("Option" : String) ≠ "List" := by decide
                                        cases read : MacroContractPreservation.readType
                                            (Node.erase element) <;>
                                          simp [MacroContractPreservation.readType,
                                            headSpelling, surfaceTyToTyped?, namesDiffer, read]
                                    | list headNodes =>
                                        simp [ExpansionLowering.name] at headName
                                  · simp [ExpansionLowering.readType, headName,
                                      hList, hOption, elementRead] at sourceRead
                    | cons result final =>
                        cases final with
                        | nil =>
                            cases headName : ExpansionLowering.name head with
                            | none =>
                                cases head with
                                | atom atom selected =>
                                    simp [ExpansionLowering.name] at headName
                                | list nodes =>
                                    cases element with
                                    | atom elementAtom elementSelected =>
                                        simp [ExpansionLowering.readType] at sourceRead
                                    | list args =>
                                        simp [ExpansionLowering.readType,
                                          ExpansionLowering.name, headName] at sourceRead
                            | some constructor =>
                                by_cases hFunction : constructor = "Function"
                                · subst constructor
                                  cases element with
                                  | atom atom selected =>
                                      simp_all [ExpansionLowering.readType,
                                        ExpansionLowering.name]
                                  | list args =>
                                      cases resultRead :
                                          ExpansionLowering.readType fuel [] result with
                                      | none =>
                                          simp [ExpansionLowering.readType,
                                            headName, resultRead] at sourceRead
                                      | some resultType =>
                                          cases argsRead :
                                              ExpansionLowering.readTypes fuel [] args with
                                          | none =>
                                              simp [ExpansionLowering.readType,
                                                headName, resultRead, argsRead] at sourceRead
                                          | some argumentTypes =>
                                              have resultAgree :=
                                                sourceType_macroTypeReader_agree fuel result resultType
                                                  (by simpa [resultRead])
                                              have argsAgree :=
                                                sourceTypes_macroTypeReader_agree fuel args argumentTypes
                                                  (by simpa [argsRead])
                                              simp [ExpansionLowering.readType,
                                                headName, resultRead, argsRead] at sourceRead
                                              subst type
                                              cases head with
                                              | atom headAtom selected =>
                                                  have headSpelling : headAtom.name = "Function" := by
                                                    simpa [ExpansionLowering.name] using headName
                                                  rw [CBindingWalk.erase_list_eq_map]
                                                  simp only [List.map_cons, List.map_nil]
                                                  rw [CBindingWalk.erase_list_eq_map]
                                                  change MacroContractPreservation.readType
                                                    (.list [.atom headAtom,
                                                      .list (args.map Node.erase),
                                                      Node.erase result]) = _
                                                  simp only [surfaceTyToTyped?]
                                                  rw [← argsAgree, ← resultAgree]
                                                  simp [MacroContractPreservation.readType,
                                                    MacroContractPreservation.readTypes,
                                                    headSpelling, surfaceTyToTyped?,
                                                    surfaceTysToTyped?]
                                              | list headNodes =>
                                                  simp [ExpansionLowering.name] at headName
                                · have hNone : ExpansionLowering.readType
                                      (fuel + 1) [] (.list [head, element, result]) = none := by
                                    cases element with
                                    | atom atom selected =>
                                        simp [ExpansionLowering.readType]
                                    | list args =>
                                        simp [ExpansionLowering.readType,
                                          headName, hFunction]
                                  rw [hNone] at sourceRead
                                  cases sourceRead
                        | cons extra extraTail =>
                            have hNone : ExpansionLowering.readType
                                (fuel + 1) []
                                  (.list (head :: element :: result :: extra :: extraTail)) = none := by
                              simp [ExpansionLowering.readType]
                            rw [hNone] at sourceRead
                            cases sourceRead

  theorem sourceTypes_macroTypeReader_agree
      (fuel : Nat) (nodes : List Node) (types : List NLisp.Surface.Ty)
      (sourceRead : NLisp.ExpansionLowering.readTypes fuel [] nodes = some types) :
      NLisp.MacroContractPreservation.readTypes (nodes.map Node.erase) =
        surfaceTysToTyped? types := by
    cases fuel with
    | zero =>
        simp [NLisp.ExpansionLowering.readTypes] at sourceRead
    | succ fuel =>
        cases nodes with
        | nil =>
            simp [NLisp.ExpansionLowering.readTypes] at sourceRead
            subst types
            simp [NLisp.MacroContractPreservation.readTypes, surfaceTysToTyped?]
        | cons head tail =>
            cases headRead : NLisp.ExpansionLowering.readType fuel [] head with
            | none =>
                simp [NLisp.ExpansionLowering.readTypes, headRead] at sourceRead
            | some headType =>
                cases tailRead : NLisp.ExpansionLowering.readTypes fuel [] tail with
                | none =>
                    simp [NLisp.ExpansionLowering.readTypes, headRead, tailRead] at sourceRead
                | some tailTypes =>
                    have headAgree :=
                      sourceType_macroTypeReader_agree fuel head headType
                        (by simpa [headRead])
                    have tailAgree :=
                      sourceTypes_macroTypeReader_agree fuel tail tailTypes
                        (by simpa [tailRead])
                    simp [NLisp.ExpansionLowering.readTypes, headRead, tailRead] at sourceRead
                    subst types
                    simp [List.map_cons, NLisp.MacroContractPreservation.readTypes,
                      headAgree, tailAgree, surfaceTysToTyped?]

theorem readBindings_get?_typeReaders_agree
    {fuel index : Nat} {bindings : List Node}
    {parameters : List (Nat × NLisp.Surface.Ty)} {values : List Node}
    (parsed : NLisp.ExpansionLowering.readBindings
      (fuel + index + 1) [] bindings = some (parameters, values))
    (identity : Nat) (type : NLisp.Surface.Ty) (value : Node)
    (parameterAt : parameters.get? index = some (identity, type))
    (valueAt : values.get? index = some value) :
    ∃ binderNode typeNode,
      bindings.get? index = some (.list [.list [binderNode, typeNode], value]) ∧
      NLisp.ExpansionLowering.binder binderNode = some identity ∧
      NLisp.ExpansionLowering.readType fuel [] typeNode = some type ∧
      NLisp.MacroContractPreservation.readType (Node.erase typeNode) =
        surfaceTyToTyped? type := by
  obtain ⟨binderNode, typeNode, rowAt, binderAt, sourceTypeRead⟩ :=
    NLisp.ExpansionLowering.readBindings_get?_typed_row
      (variables := []) parsed identity type value parameterAt valueAt
  exact ⟨binderNode, typeNode, rowAt, binderAt, sourceTypeRead,
    sourceType_macroTypeReader_agree fuel typeNode type sourceTypeRead⟩
end

end NLisp.ProofSharing
