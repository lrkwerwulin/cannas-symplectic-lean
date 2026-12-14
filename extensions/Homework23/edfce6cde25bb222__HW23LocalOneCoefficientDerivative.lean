import CannasHarness.HW23DegreeTwoSeparation

/-! Compute d of a genuine one-form by the exterior differentials of
its actual coefficient functions. The formula is a true equality in
the exterior algebra and does not require a supplied Leibniz law. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type*} [Fintype J]

theorem localOneD_coefficients
    (e : J → E) (ε : J → E →L[ℝ] ℝ)
    (he : ∀ v : E, ∑ i, ε i v • e i = v)
    (w : E → E →L[ℝ] ℝ) (p : E) (hw : DifferentiableAt ℝ w p) :
    localOneD e ε w p =
      ∑ i, ι ℝ (fderiv ℝ (fun q => w q (e i)) p).toLinearMap *
        ι ℝ (ε i).toLinearMap := by
  have h1 (u : Module.Dual ℝ E) : ι ℝ u ∈ ⋀[ℝ]^1 (Module.Dual ℝ E) := by
    unfold exteriorPower
    rw [pow_one]
    exact ⟨u,rfl⟩
  apply evaluateTwo_separates e ε he (localOneD_degree e ε w p)
    (Submodule.sum_mem _ fun i _ => fibre_wedge (h1 _) (h1 _))
  intro u v
  rw [localOneD_eval e ε he,map_sum]
  have eval_deriv (q : E) : fderiv ℝ (fun y => w y q) p =
      (ContinuousLinearMap.apply ℝ ℝ q).comp (fderiv ℝ w p) :=
    ((ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp p hw.hasFDerivAt).fderiv
  simp only [evaluateTwo_wedge,ContinuousLinearMap.coe_coe,Finset.sum_sub_distrib,eval_deriv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  have hsum (a b : E) : ∑ i, ((fderiv ℝ w p) a) (e i) * ε i b = (fderiv ℝ w p) a b := by
    conv_lhs =>
      enter [2,i]
      rw [mul_comm,← smul_eq_mul,← map_smul]
    rw [← map_sum,he]
  rw [hsum,hsum]

#print axioms localOneD_coefficients
end CannasHarness.HW23
