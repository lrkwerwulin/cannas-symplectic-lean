import CannasHarness.Chapter14ActualLocalExteriorSmoothCoefficients
import CannasHarness.Chapter14ActualPointwiseExteriorUniqueness

/-!
# Global exterior lands in the actual smooth-coefficient module

The very same global pointwise exterior, in every genuine chart, has
the just-proved smooth chart coefficients. Its coercion as a smooth
section is unchanged; no new choice of pointwise data is involved.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_native_exterior_coeff_regular (w : cxNativeCoeffSections E M ∞ k) :
    cxNativeAtlasCoeffRegular E M ∞ (cxActualNativeExteriorField E M w) := by
  intro a v
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  have hSmooth := cx_actual_chart_exterior_smooth_evaluation E M B a w.val w.property v
  exact hSmooth.congr (fun y hy =>
    DFunLike.congr_fun (cx_actual_native_exterior_true_chart_target E M B a w y hy) v)

def cxActualNativeSmoothExterior (w : cxNativeCoeffSections E M ∞ k) :
    cxNativeCoeffSections E M ∞ (k+1) :=
  ⟨cxActualNativeExteriorField E M w, cx_actual_native_exterior_coeff_regular E M w⟩

@[simp] theorem cx_actual_smooth_exterior_val (w : cxNativeCoeffSections E M ∞ k) :
    (cxActualNativeSmoothExterior E M w).val = cxActualNativeExteriorField E M w := rfl

theorem cx_actual_smooth_exterior_true_chart (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxNativeCoeffSections E M ∞ k) (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativeSmoothExterior E M w).val y =
      cxActualChartSignedExterior E M B a w.val y :=
  cx_actual_native_exterior_true_chart_target E M B a w y hy

theorem cx_actual_smooth_exterior_unique (B : Basis κ ℂ (Cx E))
    (w : cxNativeCoeffSections E M ∞ k) :
    ∃! η : cxNativeCoeffSections E M ∞ (k+1),
      ∀ (a : M) (y : E), y ∈ (chartAt E a).target →
        cxActualAtlasFormInChart E M a η.val y = cxActualChartSignedExterior E M B a w.val y := by
  refine ⟨cxActualNativeSmoothExterior E M w,
    fun a y hy => cx_actual_smooth_exterior_true_chart E M B a w y hy, ?_⟩
  intro η hη
  obtain ⟨u, _, hu⟩ := cx_actual_native_exterior_unique_chart_target E M B w
  apply Subtype.ext
  exact (hu η.val hη).trans
    (hu (cxActualNativeSmoothExterior E M w).val
      (fun a y hy => cx_actual_smooth_exterior_true_chart E M B a w y hy)).symm

end

#print axioms cx_actual_native_exterior_coeff_regular
#print axioms cxActualNativeSmoothExterior
#print axioms cx_actual_smooth_exterior_true_chart
#print axioms cx_actual_smooth_exterior_unique

end CannasHarness.Chapter14ActualComplexification
