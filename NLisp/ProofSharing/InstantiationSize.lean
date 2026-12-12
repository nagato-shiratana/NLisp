import NLisp.ProofSharing.Instantiation
import NLisp.ProofSharing.InterfaceSize

/-! # Encoded size of a finite instantiation witness

`BindingInstantiation.externalIdentity` is an arbitrary function, so it has
no finite encoding in general. A certificate only needs its values at the
external slots named by the interface. This module charges those finite values,
the rigid identity table, and the generated-token base explicitly.
-/

namespace NLisp.ProofSharing

open NLisp.CertificateSize

/-- External slots actually used by an interface, paired with their concrete
identities under an instantiation. -/
def instantiatedExternalTable (interface : BindingInterface)
    (instantiation : BindingInstantiation) : List (Nat × Nat) :=
  interface.externalBindings.map fun binding =>
    (binding.slot, instantiation.externalIdentity binding.slot)

def externalInstantiationTableBits (table : List (Nat × Nat)) : Nat :=
  interfaceListBits (fun entry => naturalBits entry.1 + naturalBits entry.2) table

private theorem interfaceListBits_length_le {α : Type} (size : α → Nat)
    (values : List α) (itemPositive : ∀ value, 1 ≤ size value) :
    values.length ≤ interfaceListBits size values := by
  have foldLower : values.length + 1 ≤
      values.foldr (fun value rest => size value + rest) 1 := by
    induction values with
    | nil => simp
    | cons head tail ih =>
        simp only [List.length_cons, List.foldr]
        have positive := itemPositive head
        omega
  unfold interfaceListBits
  omega

/-- Size of the finite part of an instantiation needed by this interface.
The interface itself is charged separately by `bindingInterfaceBits`. -/
def bindingInstantiationBits (interface : BindingInterface)
    (instantiation : BindingInstantiation) : Nat :=
  1 + naturalBits instantiation.freshBase +
    externalInstantiationTableBits (instantiatedExternalTable interface instantiation) +
    interfaceListBits naturalBits instantiation.rigidIdentities

theorem bindingInstantiationBits_positive (interface : BindingInterface)
    (instantiation : BindingInstantiation) :
    0 < bindingInstantiationBits interface instantiation := by
  unfold bindingInstantiationBits
  omega

theorem instantiatedExternalTable_length (interface : BindingInterface)
    (instantiation : BindingInstantiation) :
    (instantiatedExternalTable interface instantiation).length =
      interface.externalBindings.length := by
  simp [instantiatedExternalTable]

theorem bindingInstantiationBits_at_least_external_slots
    (interface : BindingInterface) (instantiation : BindingInstantiation) :
    interface.externalBindings.length ≤ bindingInstantiationBits interface instantiation := by
  have tableLen := instantiatedExternalTable_length interface instantiation
  have listLower := interfaceListBits_length_le
    (fun entry : Nat × Nat => naturalBits entry.1 + naturalBits entry.2)
    (instantiatedExternalTable interface instantiation) (by
      intro entry
      have leftLower : 1 ≤ naturalBits entry.1 := by
        unfold naturalBits
        have nonnegative : 0 ≤ Nat.log2 (entry.1 + 1) := Nat.zero_le _
        omega
      exact Nat.le_trans leftLower (Nat.le_add_right _ _))
  calc
    interface.externalBindings.length =
        (instantiatedExternalTable interface instantiation).length := tableLen.symm
    _ ≤ interfaceListBits (fun entry => naturalBits entry.1 + naturalBits entry.2)
        (instantiatedExternalTable interface instantiation) := listLower
    _ ≤ bindingInstantiationBits interface instantiation := by
      unfold bindingInstantiationBits externalInstantiationTableBits
      omega

end NLisp.ProofSharing
