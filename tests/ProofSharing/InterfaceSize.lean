import NLisp.ProofSharing.InterfaceSize

open NLisp.ProofSharing NLisp.TypedExpansion

private def minimalInterface : BindingInterface where
  ruleDependencies := []
  holeContracts := []
  externalBindings := []
  rigidBindings := []
  generated := ⟨0, []⟩
  inputTypes := []
  outputType := .integer

example : interfaceTyBits (.fn .integer (.option .boolean)) = 16 := by decide

example : 0 < bindingInterfaceBits minimalInterface :=
  bindingInterfaceBits_positive minimalInterface

#print axioms bindingInterfaceBits_positive
