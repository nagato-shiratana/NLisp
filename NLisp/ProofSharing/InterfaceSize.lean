import NLisp.ProofSharing.BindingInterface
import NLisp.CertificateSize

/-! # Encoded size of binding interfaces

This is a prefix-coded bit measure for every field in `BindingInterface`.
Natural numbers use the repository's self-delimiting code, strings include
their UTF-8 byte payload, trees use `CertificateSize.treeBits`, and lists carry
length and terminator costs. -/

namespace NLisp.ProofSharing

open NLisp.TypedExpansion
open NLisp.CertificateSize

def interfaceTyBits : Ty → Nat
  | .boolean | .integer | .unit | .floating | .string | .character => 4
  | .fn argument result => 4 + interfaceTyBits argument + interfaceTyBits result
  | .list element => 4 + interfaceTyBits element
  | .option element => 4 + interfaceTyBits element

def interfaceListBits {α : Type} (size : α → Nat) (values : List α) : Nat :=
  naturalBits values.length + values.foldr (fun value rest => size value + rest) 1

def interfaceTypeListBits (types : List Ty) : Nat :=
  interfaceListBits interfaceTyBits types

def interfaceOptionalOriginBits : Option Nat → Nat
  | none => 1
  | some origin => 1 + naturalBits origin

noncomputable def ruleDependencyInterfaceBits (dependency : RuleDependency) : Nat :=
  3 + naturalBits dependency.origin + byteStringBits dependency.macroName +
    naturalBits dependency.arity + treeBits dependency.rule

def holeContractInterfaceBits (contract : HoleContract) : Nat :=
  1 + naturalBits contract.slot + interfaceTyBits contract.type

def externalBindingInterfaceBits (binding : ExternalBinding) : Nat :=
  1 + naturalBits binding.slot + byteStringBits binding.name +
    interfaceTyBits binding.type + interfaceOptionalOriginBits binding.origin +
    interfaceListBits naturalBits binding.visibleAt

def rigidBindingInterfaceBits (binding : RigidBinding) : Nat :=
  1 + naturalBits binding.identity + byteStringBits binding.name +
    interfaceTyBits binding.type + interfaceOptionalOriginBits binding.origin

def generatedBindingInterfaceBits (binding : GeneratedBinding) : Nat :=
  1 + naturalBits binding.offset + byteStringBits binding.name +
    interfaceTyBits binding.type + interfaceListBits naturalBits binding.scopePath

def freshProfileInterfaceBits (profile : FreshProfile) : Nat :=
  1 + naturalBits profile.count +
    interfaceListBits generatedBindingInterfaceBits profile.binders

/-- Encoded size of all interface data, including list framing and every
field needed by the current interface schema. -/
noncomputable def bindingInterfaceBits (interface : BindingInterface) : Nat :=
  1 + interfaceListBits ruleDependencyInterfaceBits interface.ruleDependencies +
    interfaceListBits holeContractInterfaceBits interface.holeContracts +
    interfaceListBits externalBindingInterfaceBits interface.externalBindings +
    interfaceListBits rigidBindingInterfaceBits interface.rigidBindings +
    freshProfileInterfaceBits interface.generated +
    interfaceTypeListBits interface.inputTypes + interfaceTyBits interface.outputType

theorem bindingInterfaceBits_positive (interface : BindingInterface) :
    0 < bindingInterfaceBits interface := by
  simp only [bindingInterfaceBits]
  omega

end NLisp.ProofSharing
