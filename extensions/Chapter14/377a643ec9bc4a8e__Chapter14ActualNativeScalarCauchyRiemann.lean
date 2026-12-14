import CannasHarness.Chapter14ActualNativeOneFormNegativeReadout
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# The actual native bar-partial on scalars is the chart Cauchy–Riemann operator

The single surviving AV derivative really is the real scalar Fréchet
derivative in the original chart. The actual projected output has the
literal negative-type formula, whose vanishing gives complex linearity.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ]

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_actual_signed_zero_scalar_eval (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxActualNativeSmoothBidegree E M 0 0) (y : E)
    (hy : y ∈ (chartAt E a).target) (v : E) :
    cxActualNativeOneValue E (cxActualChartSignedExterior E M B a w.val y) (realLift E v) =
      fderiv ℝ (cxActualNativeScalarInChart E M a (cxActualNativeZeroValue E M w.val)) y v := by
  change cxActualChartSignedExterior E M B a w.val y (fun _ => (1 : ℂ) ⊗ₜ[ℝ] v) = _
  rw [cx_actual_chart_signed_exterior_real_lift_formula E M B a w.val w.property.1 hy
    (fun _ : Fin 1 => v), Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_mul]
  exact congrArg (fun g : E → ℂ => fderiv ℝ g y v)
    (funext fun z => cx_actual_native_zero_value_chart E M a w.val z _)

theorem cx_actual_native_bar_scalar_chart_eval (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxActualNativeSmoothBidegree E M 0 0) (y : E)
    (hy : y ∈ (chartAt E a).target) (v : E) :
    let D := fderiv ℝ (cxActualNativeScalarInChart E M a (cxActualNativeZeroValue E M w.val)) y
    cxActualNativeOneValue E
        (cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 0 0 w).val y)
        (realLift E v) = (1/2 : ℂ) * (D v + Complex.I * D (Complex.I • v)) := by
  change cxActualNativeOneValue E (cxActualAtlasFormInChart E M a
      (cxActualNativeTypedExteriorProjection E M (0 : Fin 2) w).val y) (realLift E v) = _
  rw [cx_actual_native_typed_exterior_projected_chart E M B (0 : Fin 2) a w y hy,
    cx_actual_native_negative_one_real_lift,
    cx_actual_signed_zero_scalar_eval E M B a w y hy v,
    cx_actual_signed_zero_scalar_eval E M B a w y hy (cxAtlasModelJ E v),
    cx_atlas_model_J_value]

private theorem cx_native_scalar_half_sum_zero_iff (a b : ℂ) :
    (1/2 : ℂ) * (a + Complex.I * b) = 0 ↔ b = Complex.I * a := by
  constructor
  · intro hz
    have h : a + Complex.I * b = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have h' : Complex.I * b = -a := add_left_cancel (h.trans (add_neg_cancel a).symm)
    calc
      b = (-Complex.I) * (Complex.I * b) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = _ := by rw [h', neg_mul_neg]
  · intro hb
    rw [hb, ← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, mul_zero]

theorem cx_actual_native_bar_scalar_chart_zero_iff_CR (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxActualNativeSmoothBidegree E M 0 0) (y : E) (hy : y ∈ (chartAt E a).target) :
    let D := fderiv ℝ (cxActualNativeScalarInChart E M a (cxActualNativeZeroValue E M w.val)) y
    cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 0 0 w).val y = 0 ↔
      ∀ v : E, D (Complex.I • v) = Complex.I * D v := by
  constructor
  · intro h v
    have H := cx_actual_native_bar_scalar_chart_eval E M B a w y hy v
    rw [h] at H
    exact (cx_native_scalar_half_sum_zero_iff _ _).mp H.symm
  · intro h
    apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ E)
    intro u
    have hu : u = fun _ => u 0 := by
      funext i
      rw [Subsingleton.elim (α := Fin 1) i (0 : Fin 1)]
    rw [hu]
    exact (cx_actual_native_bar_scalar_chart_eval E M B a w y hy (u 0)).trans
      ((cx_native_scalar_half_sum_zero_iff _ _).mpr (h (u 0)))

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]

private theorem cx_actual_scalar_real_linear_complex_smul (L : E →L[ℝ] ℂ)
    (h : ∀ v, L (Complex.I • v) = Complex.I * L v) (c : ℂ) (v : E) :
    L (c • v) = c * L v := by
  have he (r : ℝ) (w : E) : (r : ℂ) • w = r • w := by
    simpa only [Complex.coe_algebraMap] using algebraMap_smul ℂ r w
  have hcv : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, he, he]
  rw [hcv, map_add, map_smul, map_smul, h]
  change (c.re : ℂ) * L v + (c.im : ℂ) * (Complex.I * L v) = c * L v
  rw [← mul_assoc, ← add_mul, Complex.re_add_im]

theorem cx_actual_native_scalar_differentiable_iff_CR {g : E → ℂ} {y : E}
    (hr : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔
      ∀ v, fderiv ℝ g y (Complex.I • v) = Complex.I * fderiv ℝ g y v := by
  constructor
  · intro hc v
    have he := hr.hasFDerivAt.unique (hc.hasFDerivAt.restrictScalars ℝ)
    calc
      _ = fderiv ℂ g y (Complex.I • v) := DFunLike.congr_fun he (Complex.I • v)
      _ = Complex.I * fderiv ℂ g y v := (fderiv ℂ g y).map_smul Complex.I v
      _ = _ := congrArg (fun L : E →L[ℝ] ℂ => Complex.I * L v) he.symm
  · intro h
    let L := fderiv ℝ g y
    let Lc : E →L[ℂ] ℂ :=
      { toFun := L
        map_add' := L.map_add
        map_smul' := cx_actual_scalar_real_linear_complex_smul L h
        cont := L.continuous }
    have he : Lc.restrictScalars ℝ = L := by ext v; rfl
    exact (hasFDerivAt_of_restrictScalars ℝ hr.hasFDerivAt he).differentiableAt

end

#print axioms cx_actual_signed_zero_scalar_eval
#print axioms cx_actual_native_bar_scalar_chart_eval
#print axioms cx_actual_native_bar_scalar_chart_zero_iff_CR
#print axioms cx_actual_native_scalar_differentiable_iff_CR

end CannasHarness.Chapter14ActualComplexification
