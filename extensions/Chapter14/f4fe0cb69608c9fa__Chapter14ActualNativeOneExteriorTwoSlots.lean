import CannasHarness.Chapter14ActualNativeRealOneChart
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The actual native exterior in degree one on two true real tangent slots

The signed finite expression of the original intrinsic exterior
reduces to two real derivatives in a genuine chart. The fixed
slot is read as the actual norm-smooth continuous linear functional.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open ChartedSpace Module
open scoped Manifold ContDiff TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section FixedSlot
variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem cx_actual_one_fixed_clm_eval_fderiv {A : U → V →L[ℝ] W} {x : U}
    (h : DifferentiableAt ℝ A x) (u : U) (v : V) :
    fderiv ℝ (fun y => A y v) x u = fderiv ℝ A x u v := by
  have H := (ContinuousLinearMap.apply ℝ W v).hasFDerivAt.comp x h.hasFDerivAt
  exact DFunLike.congr_fun H.fderiv u

end FixedSlot

section Chart
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_native_d_one_chart_two_slots (B : Basis κ ℝ E)
    (a : M) (w : cxNativeCoeffSections E M ∞ 1) (z : E)
    (hz : z ∈ (chartAt E a).target) (v : Fin 2 → E) :
    let D := fderiv ℝ (cxActualRealLiftOneChart E M B a w.val) z
    cxActualAtlasFormInChart E M a (cxActualNativeSmoothExterior E M w).val z
      (fun i => realLift E (v i)) = D (v 0) (v 1) - D (v 1) (v 0) := by
  let α := cxActualRealLiftOneChart E M B a w.val
  have hd : DifferentiableAt ℝ α z :=
    ((cx_actual_real_lift_one_chart_norm_smooth E M B a w.val w.property).contDiffAt
      ((chartAt E a).open_target.mem_nhds hz)).differentiableAt (by simp)
  dsimp only
  rw [cx_actual_smooth_exterior_true_chart E M (B.baseChange ℂ) a w z hz]
  change cxActualChartSignedExterior E M (B.baseChange ℂ) a w.val z
    (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) = _
  rw [cx_actual_chart_signed_exterior_real_lift_formula E M (B.baseChange ℂ) a w.val w.property hz v,
    Fin.sum_univ_two]
  have h0 (j : Fin 1) : (0 : Fin 2).succAbove j = 1 := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have h1 (j : Fin 1) : (1 : Fin 2).succAbove j = 0 := by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  simp only [h0, h1, show (0 : Fin 2).val = 0 by rfl, show (1 : Fin 2).val = 1 by rfl,
    pow_zero, pow_one, one_mul, neg_one_mul, ← sub_eq_add_neg]
  change fderiv ℝ (fun y => α y (v 1)) z (v 0) -
    fderiv ℝ (fun y => α y (v 0)) z (v 1) = _
  rw [cx_actual_one_fixed_clm_eval_fderiv hd (v 0) (v 1),
    cx_actual_one_fixed_clm_eval_fderiv hd (v 1) (v 0)]

end Chart

#print axioms cx_actual_one_fixed_clm_eval_fderiv
#print axioms cx_actual_native_d_one_chart_two_slots

end CannasHarness.Chapter14ActualComplexification
