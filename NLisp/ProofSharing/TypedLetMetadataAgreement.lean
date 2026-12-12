import NLisp.ProofSharing.TypeReaderAgreement
import NLisp.ProofSharing.Instantiation

/-! # Source and generated typed-let metadata agreement -/

namespace NLisp.ProofSharing

open NLisp.CBindingWalk

/-- For a source let row whose binder is an atom, the generated metadata
extractor reads the same erased type node as the fuel-indexed source reader.
The premise records the successful metadata read so the conclusion also ties
its `TypedExpansion.Ty` to the partial translation of the source type. -/
theorem extractLetBindingMetadata_single_row_type_agree
    (fuel : Nat) (scopePath : List Nat)
    (binderAtom : NLisp.CMacroCopy.Atom) (binderSelected : Nat)
    (typeNode initializer : Node) (sourceType : NLisp.Surface.Ty)
    (metadataType : NLisp.TypedExpansion.Ty)
    (sourceRead : NLisp.ExpansionLowering.readType (fuel + 1) [] typeNode =
      some sourceType)
    (metadataRead : NLisp.MacroContractPreservation.readType
      (Node.erase typeNode) = some metadataType) :
    NLisp.ProofSharing.extractLetBindingMetadata scopePath
      [Node.erase (.list
        [.list [.atom binderAtom binderSelected, typeNode], initializer])] =
        some [⟨binderAtom.name, metadataType, scopePath⟩] ∧
      some metadataType = surfaceTyToTyped? sourceType := by
  have readersAgree := sourceType_macroTypeReader_agree (fuel + 1) typeNode
    sourceType sourceRead
  rw [metadataRead] at readersAgree
  have rowErasure : Node.erase
      (.list [.list [.atom binderAtom binderSelected, typeNode], initializer]) =
      .list [.list [.atom binderAtom, Node.erase typeNode], Node.erase initializer] := by
    rw [CBindingWalk.erase_list_eq_map]
    simp only [List.map_cons, List.map_nil]
    rw [CBindingWalk.erase_list_eq_map]
    simp only [List.map_cons, List.map_nil]
    change CMacroCopy.Tree.list
      [.list [.atom binderAtom, Node.erase typeNode], Node.erase initializer] = _
    rfl
  constructor
  · rw [rowErasure]
    simp [NLisp.ProofSharing.extractLetBindingMetadata, metadataRead]
  · exact readersAgree

end NLisp.ProofSharing
