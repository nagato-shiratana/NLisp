import NLisp.ProofSharing.CertificateSize
import NLisp.ProofSharing.InstantiationSize

/-! # Combined size model for a reusable shared certificate

The current shared-DAG wire format does not carry a binding interface. This
module gives the exact accounting expression for an extension that carries
the interface and its finite instantiation witness alongside the DAG.
-/

namespace NLisp.ProofSharing

noncomputable def sharedDAGBitsWithReuseData (certificate : SharedDAGCertificate)
    (interface : BindingInterface) (instantiation : BindingInstantiation) : Nat :=
  sharedDAGBits certificate + bindingInterfaceBits interface +
    bindingInstantiationBits interface instantiation

theorem sharedDAGBitsWithReuseData_ge_sharedDAG
    (certificate : SharedDAGCertificate) (interface : BindingInterface)
    (instantiation : BindingInstantiation) :
    sharedDAGBits certificate ≤
      sharedDAGBitsWithReuseData certificate interface instantiation := by
  unfold sharedDAGBitsWithReuseData
  omega

theorem sharedDAGBitsWithReuseData_lt_tree_iff
    (certificate : SharedDAGCertificate) (interface : BindingInterface)
    (instantiation : BindingInstantiation) (treeBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeBits) :
    sharedDAGBitsWithReuseData certificate interface instantiation < treeBits ↔
      bindingInterfaceBits interface + bindingInstantiationBits interface instantiation <
        treeBits - sharedDAGBits certificate := by
  unfold sharedDAGBitsWithReuseData
  omega

theorem sharedDAGBitsWithReuseData_ge_tree_of_overhead
    (certificate : SharedDAGCertificate) (interface : BindingInterface)
    (instantiation : BindingInstantiation) (treeBits : Nat)
    (baseLe : sharedDAGBits certificate ≤ treeBits)
    (overhead : treeBits - sharedDAGBits certificate ≤
      bindingInterfaceBits interface + bindingInstantiationBits interface instantiation) :
    treeBits ≤ sharedDAGBitsWithReuseData certificate interface instantiation := by
  unfold sharedDAGBitsWithReuseData
  omega

end NLisp.ProofSharing
