import NLisp.ProofSharing.ReuseCertificateSize

open NLisp.ProofSharing

example (certificate : SharedDAGCertificate) (interface : BindingInterface)
    (instantiation : BindingInstantiation) :
    sharedDAGBits certificate ≤
      sharedDAGBitsWithReuseData certificate interface instantiation :=
  sharedDAGBitsWithReuseData_ge_sharedDAG certificate interface instantiation

example (certificate : SharedDAGCertificate) (interface : BindingInterface)
    (instantiation : BindingInstantiation) (treeBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeBits) :
    sharedDAGBitsWithReuseData certificate interface instantiation < treeBits ↔
      bindingInterfaceBits interface + bindingInstantiationBits interface instantiation <
        treeBits - sharedDAGBits certificate :=
  sharedDAGBitsWithReuseData_lt_tree_iff certificate interface instantiation treeBits baseLe

#print axioms sharedDAGBitsWithReuseData_lt_tree_iff
