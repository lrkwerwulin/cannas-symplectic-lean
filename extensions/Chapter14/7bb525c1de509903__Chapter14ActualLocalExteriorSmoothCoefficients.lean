import CannasHarness.Chapter14ActualChartCoefficientExterior

/-!
# Smoothness of the actual signed exterior in a genuine open chart

The literal exterior evaluations on real lifts are finite signed sums
of ordinary real derivatives in fixed directions. The finite coefficient
decoder then yields smooth evaluations on arbitrary complexified tuples.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 920000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_chart_exterior_smooth_real_lifts (b : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (v : Fin (k+1) → E) :
    ContDiffOn ℝ ∞ (fun y =>
      cxActualChartSignedExterior E M b a w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i))
      (chartAt E a).target := by
  let F (i : Fin (k+1)) (y : E) : ℂ :=
    cxActualAtlasFormInChart E M a w y (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))
  have hF (i : Fin (k+1)) : ContDiffOn ℝ ∞ (F i) (chartAt E a).target :=
    hw a (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))
  have hD (i : Fin (k+1)) : ContDiffOn ℝ ∞ (fderiv ℝ (F i)) (chartAt E a).target :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen (chartAt E a).open_target).mp (hF i)).2
  have H : ContDiffOn ℝ ∞
      (fun y => ∑ i : Fin (k+1), (-1 : ℂ)^i.val * fderiv ℝ (F i) y (v i))
      (chartAt E a).target := by
    apply ContDiffOn.sum
    intro i _
    have hEval : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (F i) y (v i)) (chartAt E a).target :=
      (hD i).clm_apply contDiffOn_const
    simpa only [smul_eq_mul] using hEval.const_smul ((-1 : ℂ)^i.val)
  exact H.congr (fun y hy => cx_actual_chart_signed_exterior_real_lift_formula E M b a w hw hy v)

variable [FiniteDimensional ℝ E]

theorem cx_actual_chart_exterior_smooth_evaluation (b : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (v : Fin (k+1) → Cx E) :
    ContDiffOn ℝ ∞ (fun y => cxActualChartSignedExterior E M b a w y v)
      (chartAt E a).target := by
  let b₀ := Basis.ofVectorSpace ℝ E
  apply cx_actual_alt_constant_operator_smooth_eval (b₀.baseChange ℂ)
    LinearMap.id (cxActualChartSignedExterior E M b a w) _ v
  intro u
  simpa only [cx_actual_alt_coeff_apply, Basis.baseChange_apply] using
    cx_actual_chart_exterior_smooth_real_lifts E M b a w hw (fun i => b₀ (u i))

end

#print axioms cx_actual_chart_exterior_smooth_real_lifts
#print axioms cx_actual_chart_exterior_smooth_evaluation

end CannasHarness.Chapter14ActualComplexification
