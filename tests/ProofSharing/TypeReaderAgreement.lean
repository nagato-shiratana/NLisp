import NLisp.ProofSharing.TypeReaderAgreement
import NLisp.ProofSharing.TypedLetMetadataAgreement

open NLisp

def integerValueNode : CBindingWalk.Node :=
  .atom ⟨"12", none, 0⟩ 0

def integerBindingRow : CBindingWalk.Node :=
  .list [.list [.atom ⟨"x", none, 7⟩ 7, .atom ⟨"Integer", none, 1⟩ 1],
    integerValueNode]

example :
    MacroContractPreservation.readType
      (CBindingWalk.Node.erase (.atom ⟨"Integer", none, 0⟩ 0)) =
      ProofSharing.surfaceTyToTyped? .integer := by
  apply ProofSharing.sourceTypeAtom_macroTypeReader_agree (fuel := 0)
  rfl

example :
    MacroContractPreservation.readType
      (CBindingWalk.Node.erase (.list
        [.atom ⟨"List", none, 1⟩ 1, .atom ⟨"Integer", none, 2⟩ 2])) =
      ProofSharing.surfaceTyToTyped? (Surface.Ty.list .integer) := by
  exact ProofSharing.sourceType_macroTypeReader_agree 2
    (.list [.atom ⟨"List", none, 1⟩ 1, .atom ⟨"Integer", none, 2⟩ 2])
    (Surface.Ty.list .integer) rfl

example :
    MacroContractPreservation.readType
      (CBindingWalk.Node.erase (.list
        [.atom ⟨"Option", none, 1⟩ 1, .atom ⟨"Boolean", none, 2⟩ 2])) =
      ProofSharing.surfaceTyToTyped? (Surface.Ty.option .boolean) := by
  exact ProofSharing.sourceType_macroTypeReader_agree 2
    (.list [.atom ⟨"Option", none, 1⟩ 1, .atom ⟨"Boolean", none, 2⟩ 2])
    (Surface.Ty.option .boolean) rfl

example :
    MacroContractPreservation.readType
      (CBindingWalk.Node.erase (.list
        [.atom ⟨"Function", none, 1⟩ 1,
         .list [.atom ⟨"Integer", none, 2⟩ 2, .atom ⟨"Boolean", none, 3⟩ 3],
         .atom ⟨"Float", none, 4⟩ 4])) =
      ProofSharing.surfaceTyToTyped?
        (Surface.Ty.fn [.integer, .boolean] .float) := by
  exact ProofSharing.sourceType_macroTypeReader_agree 4
    (.list [.atom ⟨"Function", none, 1⟩ 1,
      .list [.atom ⟨"Integer", none, 2⟩ 2, .atom ⟨"Boolean", none, 3⟩ 3],
      .atom ⟨"Float", none, 4⟩ 4])
    (Surface.Ty.fn [.integer, .boolean] .float) rfl

example :
    MacroContractPreservation.readTypes
      (List.map CBindingWalk.Node.erase
        ([.atom ⟨"Integer", none, 1⟩ 1,
        .list [.atom ⟨"List", none, 2⟩ 2, .atom ⟨"Boolean", none, 3⟩ 3]] :
          List CBindingWalk.Node)) =
      ProofSharing.surfaceTysToTyped? [.integer, .list .boolean] := by
  exact ProofSharing.sourceTypes_macroTypeReader_agree 4
    ([.atom ⟨"Integer", none, 1⟩ 1,
      .list [.atom ⟨"List", none, 2⟩ 2, .atom ⟨"Boolean", none, 3⟩ 3]] :
        List CBindingWalk.Node)
    [.integer, .list .boolean] rfl

example : ProofSharing.surfaceTyToTyped? (.var 0) = none := rfl

example :
    ∃ binderNode typeNode,
      [integerBindingRow].get? 0 =
        some (.list [.list [binderNode, typeNode], integerValueNode]) ∧
      ExpansionLowering.binder binderNode = some 7 ∧
      ExpansionLowering.readType 1 [] typeNode = some .integer ∧
      MacroContractPreservation.readType (CBindingWalk.Node.erase typeNode) =
        ProofSharing.surfaceTyToTyped? .integer := by
  exact ProofSharing.readBindings_get?_typeReaders_agree
    (fuel := 1) (index := 0) (bindings := [integerBindingRow])
    (parameters := [(7, .integer)]) (values := [integerValueNode])
    (parsed := by
      simp [integerBindingRow, integerValueNode, ExpansionLowering.readBindings,
        ExpansionLowering.binder, ExpansionLowering.readType,
        ExpansionLowering.indexOf, Lexical.identifier]
      all_goals decide)
    (identity := 7) (type := .integer)
    (value := integerValueNode) (parameterAt := by rfl) (valueAt := by rfl)

example :
    NLisp.ProofSharing.extractLetBindingMetadata []
      [CBindingWalk.Node.erase
        (.list [.list [.atom ⟨"x", none, 7⟩ 7,
          .atom ⟨"Integer", none, 1⟩ 1], integerValueNode])] =
      some [⟨"x", TypedExpansion.Ty.integer, []⟩] := by
  exact (ProofSharing.extractLetBindingMetadata_single_row_type_agree
    0 [] ⟨"x", none, 7⟩ 7
    (.atom ⟨"Integer", none, 1⟩ 1) integerValueNode .integer
    .integer rfl rfl).1

#print axioms ProofSharing.sourceTypeAtom_macroTypeReader_agree
#print axioms ProofSharing.sourceType_macroTypeReader_agree
#print axioms ProofSharing.sourceTypes_macroTypeReader_agree
#print axioms ProofSharing.readBindings_get?_typeReaders_agree
#print axioms ProofSharing.extractLetBindingMetadata_single_row_type_agree
