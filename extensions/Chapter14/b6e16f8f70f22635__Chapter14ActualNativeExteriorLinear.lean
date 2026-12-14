import CannasHarness.Chapter14ActualChartExteriorComplexLinearity
import CannasHarness.Chapter14ActualNativeSmoothExterior

/-!
# The actual native smooth exterior as a complex linear map

The proof uses equality on all genuine chart targets and the already
verified uniqueness of the same coefficient-smooth native section.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1090000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ}

theorem cx_actual_native_smooth_exterior_add (w z : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeSmoothExterior E M (w+z) =
      cxActualNativeSmoothExterior E M w + cxActualNativeSmoothExterior E M z := by
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  obtain ⟨u, _, hu⟩ := cx_actual_smooth_exterior_unique E M B (w+z)
  refine (hu _ (fun a y hy => cx_actual_smooth_exterior_true_chart E M B a (w+z) y hy)).trans
    (hu _ ?_).symm
  intro a y hy
  change cxActualAtlasFormInChart E M a
      ((cxActualNativeSmoothExterior E M w).val + (cxActualNativeSmoothExterior E M z).val) y =
    cxActualChartSignedExterior E M B a (w+z).val y
  rw [cx_actual_atlas_form_in_chart_add E M a y,
    cx_actual_smooth_exterior_true_chart E M B a w y hy,
    cx_actual_smooth_exterior_true_chart E M B a z y hy]
  exact (cx_actual_chart_signed_exterior_add E M B a w z hy).symm

theorem cx_actual_native_smooth_exterior_complex_smul (c : ℂ) (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeSmoothExterior E M (c • w) = c • cxActualNativeSmoothExterior E M w := by
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  obtain ⟨u, _, hu⟩ := cx_actual_smooth_exterior_unique E M B (c • w)
  refine (hu _ (fun a y hy => cx_actual_smooth_exterior_true_chart E M B a (c • w) y hy)).trans
    (hu _ ?_).symm
  intro a y hy
  change cxActualAtlasFormInChart E M a (c • (cxActualNativeSmoothExterior E M w).val) y =
    cxActualChartSignedExterior E M B a (c • w).val y
  rw [cx_actual_atlas_form_in_chart_smul E M a y,
    cx_actual_smooth_exterior_true_chart E M B a w y hy]
  exact (cx_actual_chart_signed_exterior_complex_smul E M B a c w hy).symm

def cxActualNativeExteriorLinear (k : ℕ) :
    cxNativeCoeffSections E M ∞ k →ₗ[ℂ] cxNativeCoeffSections E M ∞ (k+1) where
  toFun := cxActualNativeSmoothExterior E M
  map_add' := cx_actual_native_smooth_exterior_add E M
  map_smul' := cx_actual_native_smooth_exterior_complex_smul E M

@[simp] theorem cx_actual_native_exterior_linear_apply (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeExteriorLinear E M k w = cxActualNativeSmoothExterior E M w := rfl

end

#print axioms cx_actual_native_smooth_exterior_add
#print axioms cx_actual_native_smooth_exterior_complex_smul
#print axioms cxActualNativeExteriorLinear

end CannasHarness.Chapter14ActualComplexification
