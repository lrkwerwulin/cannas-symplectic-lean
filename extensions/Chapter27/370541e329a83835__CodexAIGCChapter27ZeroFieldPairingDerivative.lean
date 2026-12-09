import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
open Filter
open scoped Topology

namespace CannasHarness.Smooth.Ch27ZeroFieldPairingDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Hessian of a scalar whose differential is locally given by a
pairing with a field is the pairing with the linearized field at a zero.
The derivative of the varying pairing contributes zero. -/
theorem hessian_eq_pairing_linearized_field
    {g : E → ℝ} {v : E → E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ} {p : E}
    {A : E →L[ℝ] E} {Q : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hv : HasFDerivAt v A p) (hΩ : HasFDerivAt Ω Q p) (hz : v p = 0)
    (hm : fderiv ℝ g =ᶠ[𝓝 p] fun x ↦ Ω x (v x)) :
    fderiv ℝ (fderiv ℝ g) p = (Ω p).comp A := by
  have hd := (hΩ.clm_apply hv).congr_of_eventuallyEq hm
  rw [hd.fderiv]
  ext x y
  simp [hz]

end CannasHarness.Smooth.Ch27ZeroFieldPairingDerivative
