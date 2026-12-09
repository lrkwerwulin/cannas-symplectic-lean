import CannasHarness.CodexAIGCChapter27ZeroFieldPairingDerivative

set_option autoImplicit false
open Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch27ZeroFieldHessianKernel

open Ch27ZeroFieldPairingDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nondegenerate local contraction identifies the actual Hessian
kernel at a field zero, with no skew-adjointness premise. The sign
of the convention may be included in the pairing itself. -/
theorem hessian_pairing_and_kernel_of_signed_local_contraction
    {g : E → ℝ} {v : E → E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}
    {A : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hv : HasFDerivAt v A p) (hΩ : HasFDerivAt Ω Q p) (hz : v p = 0)
    (hnd : Function.Injective (Ω p))
    (hm : fderiv ℝ g =ᶠ[𝓝 p] fun x ↦ Ω x (v x)) :
    (fderiv ℝ (fderiv ℝ g) p).ker = A.ker := by
  rw [hessian_eq_pairing_linearized_field hv hΩ hz hm]
  ext x
  change Ω p (A x) = 0 ↔ A x = 0
  constructor
  · intro h
    exact hnd (h.trans (map_zero (Ω p)).symm)
  · intro h
    rw [h, map_zero]

end CannasHarness.Smooth.Ch27ZeroFieldHessianKernel
