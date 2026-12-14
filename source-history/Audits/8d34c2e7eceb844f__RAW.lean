import CannasHarness.HW23ExteriorDerivativeModelConstituent

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
namespace HW23Raw
open CannasHarness.HW23

theorem derivative_of_scalar_times_actual_pure_cotangent_exterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (f : E → ℝ) (p : E) (hf : DifferentiableAt ℝ f p)
    (a : ⋀[ℝ]^n (Module.Dual ℝ E)) :
    extDeriv (fun q => exteriorTupleContinuous n (f q • a.val)) p =
      exteriorTupleContinuous (n+1) (ι ℝ (fderiv ℝ f p).toLinearMap * a.val) := by
  have h := chartExteriorD_const_smul n f hf a.prop
  unfold chartExteriorD at h
  rw [← h,exteriorTupleContinuous_realize]

#print axioms derivative_of_scalar_times_actual_pure_cotangent_exterior
end HW23Raw
