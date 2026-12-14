import CannasHarness.Chapter14ActualComplexAltCoefficientCodec
import CannasHarness.Chapter14ActualComplexAtlasProjection

/-!
# Coefficient smoothness on the same genuine complex atlas

The coefficient function is evaluated on the actual inverse chart and on
the actual native chart-transported alternating form. In every such chart
the *same intrinsic* native projector is its constant model projector,
with no new choice of an almost-complex field.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IR" => 𝓘(ℝ,E)

def cxActualAtlasFormInChart {k : ℕ} (a : M) (w : cxNativeAltField E M k) (y : E) :
    ActualAlt (Fin k) (Cx E) :=
  let x := (chartAt E a).symm y
  cxNativeAtlasCoordinates E M a x (w x)

def cxNativeAtlasCoeffRegular {k : ℕ} (n : ℕ∞ω) (w : cxNativeAltField E M k) : Prop :=
  ∀ (a : M) (v : Fin k → Cx E), ContDiffOn ℝ n
    (fun y => cxActualAtlasFormInChart E M a w y v) (chartAt E a).target

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem cx_native_atlas_coeff_regular_iff {κ : Type*} [Fintype κ] {k : ℕ}
    (n : ℕ∞ω) (b : Basis κ ℂ (Cx E)) (w : cxNativeAltField E M k) :
    cxNativeAtlasCoeffRegular E M n w ↔
      ∀ a : M, ContDiffOn ℝ n
        (fun y => cxActualAltCoeff b (cxActualAtlasFormInChart E M a w y)) (chartAt E a).target := by
  constructor
  · exact fun h a => (cx_actual_alt_coeff_smooth_equiv b _).mpr (h a)
  · exact fun h a => (cx_actual_alt_coeff_smooth_equiv b _).mp (h a)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem cx_native_atlas_actual_form_chart_target {k : ℕ} (a : M) (w : cxNativeAltField E M k)
    (y : E) :
    cxActualAtlasFormInChart E M a w y =
      cxNativeAtlasCoordinates E M a ((extChartAt IR a).symm y) (w ((extChartAt IR a).symm y)) := by
  rw [cx_real_extended_chart_inverse_function]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) 1 M]

def cxActualAtlasFieldProjection {k : ℕ} (p : Fin (k+1)) (w : cxNativeAltField E M k) :
    cxNativeAltField E M k :=
  cxNativeFieldProjection E M (cxInducedComplexAtlasJ E M)
    (cx_induced_complex_atlas_J_square E M) p w

omit [FiniteDimensional ℝ E] in
theorem cx_intrinsic_chart_inverse_commutes_J (a x : M) (ha : x ∈ (chartAt E a).source)
    (v : E) :
    cxRealChartDInv E M a x (cxAtlasModelJ E v) =
      cxInducedComplexAtlasJ E M x (cxRealChartDInv E M a x v) := by
  let D := cxNativeRealChartDerivEquiv E M a x ha
  apply D.injective
  change cxRealChartD E M a x (cxRealChartDInv E M a x (cxAtlasModelJ E v)) =
    cxRealChartD E M a x (cxInducedComplexAtlasJ E M x (cxRealChartDInv E M a x v))
  rw [cx_complex_chart_induces_same_native_J E M a x ha]
  have l : cxRealChartD E M a x (cxRealChartDInv E M a x (cxAtlasModelJ E v)) =
      cxAtlasModelJ E v :=
    DFunLike.congr_fun (cx_real_chart_deriv_right E M a x ha) (cxAtlasModelJ E v)
  have r : cxRealChartD E M a x (cxRealChartDInv E M a x v) = v :=
    DFunLike.congr_fun (cx_real_chart_deriv_right E M a x ha) v
  rw [l, r]

theorem cx_intrinsic_projected_form_chart {k : ℕ} (p : Fin (k+1))
    (a x : M) (ha : x ∈ (chartAt E a).source) (w : cxNativeAltField E M k) :
    cxNativeAtlasCoordinates E M a x (cxActualAtlasFieldProjection E M p w x) =
      cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
        (cxNativeAtlasCoordinates E M a x (w x)) :=
  (DFunLike.congr_fun
    (cx_native_real_tangent_projection_natural E E
      (cxAtlasModelJ E) (cx_atlas_model_J_square E) (cxInducedComplexAtlasJ E M x)
      (cx_induced_complex_atlas_J_square E M x) (cxRealChartDInv E M a x)
      (cx_intrinsic_chart_inverse_commutes_J E M a x ha) p) (w x)).symm

theorem cx_intrinsic_projected_coeff_on_real_chart_target {k : ℕ} (p : Fin (k+1))
    (a : M) (w : cxNativeAltField E M k) (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualAtlasFieldProjection E M p w) y =
      cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
        (cxActualAtlasFormInChart E M a w y) :=
  cx_intrinsic_projected_form_chart E M p a ((chartAt E a).symm y)
    ((chartAt E a).map_target hy) w

theorem cx_native_atlas_true_projection_coefficient_regular {k : ℕ}
    (n : ℕ∞ω) (p : Fin (k+1)) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M n w) :
    cxNativeAtlasCoeffRegular E M n (cxActualAtlasFieldProjection E M p w) := by
  letI := cx_actual_finite_complexification E
  let b := Basis.ofVectorSpace ℂ (Cx E)
  let P := cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
  intro a v
  have h := cx_actual_alt_constant_operator_smooth_eval b P
    (cxActualAtlasFormInChart E M a w)
    (fun u => hw a (fun i => b (u i))) v
  exact h.congr (fun y hy => DFunLike.congr_fun
    (cx_intrinsic_projected_coeff_on_real_chart_target E M p a w y hy) v)

end

#print axioms cxActualAtlasFormInChart
#print axioms cx_native_atlas_coeff_regular_iff
#print axioms cx_native_atlas_actual_form_chart_target
#print axioms cxActualAtlasFieldProjection
#print axioms cx_intrinsic_chart_inverse_commutes_J
#print axioms cx_intrinsic_projected_form_chart
#print axioms cx_intrinsic_projected_coeff_on_real_chart_target
#print axioms cx_native_atlas_true_projection_coefficient_regular

end CannasHarness.Chapter14ActualComplexification
