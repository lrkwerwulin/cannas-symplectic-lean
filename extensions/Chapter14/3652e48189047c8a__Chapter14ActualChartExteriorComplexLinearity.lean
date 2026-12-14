import CannasHarness.Chapter14ActualComplexAltRealLiftRestriction
import CannasHarness.Chapter14ActualChartCoefficientExterior
import CannasHarness.Chapter14ActualComplexAtlasSmoothTypeSplit
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Actual signed exterior is complex-linear on a genuine chart

The chart coordinate readout is linear in the native field. Evaluation
on fixed real lifts reads the true signed sum of real derivatives.
Fderiv preserves binary sums and commutes with constant complex
multiplication; the real basis lifts detect equality of actual forms.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {k : ℕ}

def cxActualNativeChartReadLinear (a : M) (y : E) :
    cxNativeAltField E M k →ₗ[ℂ] ActualAlt (Fin k) (Cx E) where
  toFun w := cxActualAtlasFormInChart E M a w y
  map_add' w z := by
    let x := (chartAt E a).symm y
    exact map_add (cxAltRealPull (cxRealChartDInv E M a x).toLinearMap) (w x) (z x)
  map_smul' c w := by
    let x := (chartAt E a).symm y
    exact map_smul (cxAltRealPull (cxRealChartDInv E M a x).toLinearMap) c (w x)

theorem cx_actual_atlas_form_in_chart_add (a : M) (y : E) (w z : cxNativeAltField E M k) :
    cxActualAtlasFormInChart E M a (w+z) y =
      cxActualAtlasFormInChart E M a w y + cxActualAtlasFormInChart E M a z y :=
  map_add (cxActualNativeChartReadLinear E M a y) w z

theorem cx_actual_atlas_form_in_chart_smul (a : M) (y : E) (c : ℂ) (w : cxNativeAltField E M k) :
    cxActualAtlasFormInChart E M a (c • w) y = c • cxActualAtlasFormInChart E M a w y :=
  map_smul (cxActualNativeChartReadLinear E M a y) c w

variable {κ : Type*} [Fintype κ]

theorem cx_actual_chart_signed_exterior_add (b : Basis κ ℂ (Cx E)) (a : M)
    (w z : cxNativeCoeffSections E M ∞ k) {y : E} (hy : y ∈ (chartAt E a).target) :
    cxActualChartSignedExterior E M b a (w+z).val y =
      cxActualChartSignedExterior E M b a w.val y + cxActualChartSignedExterior E M b a z.val y := by
  apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ E)
  intro v
  let F (i : Fin (k+1)) (u : cxNativeCoeffSections E M ∞ k) (x : E) : ℂ :=
    cxActualAtlasFormInChart E M a u.val x (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))
  have hF (i : Fin (k+1)) : F i (w+z) = F i w + F i z := by
    funext x
    exact DFunLike.congr_fun (cx_actual_atlas_form_in_chart_add E M a x w.val z.val) _
  have hD (i : Fin (k+1)) (u : cxNativeCoeffSections E M ∞ k) : DifferentiableAt ℝ (F i u) y :=
    ((u.property a _).contDiffAt ((chartAt E a).open_target.mem_nhds hy)).differentiableAt (by simp)
  rw [AlternatingMap.add_apply,
    cx_actual_chart_signed_exterior_real_lift_formula E M b a (w+z).val (w+z).property hy v,
    cx_actual_chart_signed_exterior_real_lift_formula E M b a w.val w.property hy v,
    cx_actual_chart_signed_exterior_real_lift_formula E M b a z.val z.property hy v]
  change (∑ i : Fin (k+1), (-1 : ℂ)^i.val * fderiv ℝ (F i (w+z)) y (v i)) =
    (∑ i : Fin (k+1), (-1 : ℂ)^i.val * fderiv ℝ (F i w) y (v i)) +
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val * fderiv ℝ (F i z) y (v i)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hF i, fderiv_add (hD i w) (hD i z), _root_.add_apply, mul_add]

theorem cx_actual_chart_signed_exterior_complex_smul (b : Basis κ ℂ (Cx E)) (a : M)
    (c : ℂ) (w : cxNativeCoeffSections E M ∞ k) {y : E} (hy : y ∈ (chartAt E a).target) :
    cxActualChartSignedExterior E M b a (c • w).val y =
      c • cxActualChartSignedExterior E M b a w.val y := by
  apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ E)
  intro v
  let F (i : Fin (k+1)) (u : cxNativeCoeffSections E M ∞ k) (x : E) : ℂ :=
    cxActualAtlasFormInChart E M a u.val x (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))
  have hF (i : Fin (k+1)) : F i (c • w) = c • F i w := by
    funext x
    exact DFunLike.congr_fun (cx_actual_atlas_form_in_chart_smul E M a x c w.val) _
  rw [AlternatingMap.smul_apply,
    cx_actual_chart_signed_exterior_real_lift_formula E M b a (c • w).val (c • w).property hy v,
    cx_actual_chart_signed_exterior_real_lift_formula E M b a w.val w.property hy v]
  change (∑ i : Fin (k+1), (-1 : ℂ)^i.val * fderiv ℝ (F i (c • w)) y (v i)) =
    c • (∑ i : Fin (k+1), (-1 : ℂ)^i.val * fderiv ℝ (F i w) y (v i))
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hF i, fderiv_const_smul_field, Pi.smul_apply, _root_.smul_apply]
  simp only [smul_eq_mul]
  ring

end

#print axioms cxActualNativeChartReadLinear
#print axioms cx_actual_atlas_form_in_chart_add
#print axioms cx_actual_atlas_form_in_chart_smul
#print axioms cx_actual_chart_signed_exterior_add
#print axioms cx_actual_chart_signed_exterior_complex_smul

end CannasHarness.Chapter14ActualComplexification
