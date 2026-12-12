import NLisp.ProofSharing.InstantiationSize

open NLisp.ProofSharing

example (interface : BindingInterface) (instantiation : BindingInstantiation) :
    0 < bindingInstantiationBits interface instantiation :=
  bindingInstantiationBits_positive interface instantiation

example (interface : BindingInterface) (instantiation : BindingInstantiation) :
    interface.externalBindings.length ≤ bindingInstantiationBits interface instantiation :=
  bindingInstantiationBits_at_least_external_slots interface instantiation

#print axioms bindingInstantiationBits_positive
#print axioms bindingInstantiationBits_at_least_external_slots
