import CannasHarness.Chapter14ActualSignedExteriorTwoTypes
import CannasHarness.Chapter14ActualChartCoefficientExterior
import CannasHarness.Chapter14ActualComplexAtlasSmoothTypeSplit

/-!
# Genuine local type support in the actual given complex chart

The input is the AT genuine native coefficient-smooth type submodule.
Exact compatibility of the chart differential transports that type to the
constant model. The actual signed exterior in the open target has just
the two allowed types; this is not a global exterior statement.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Module Filter ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators Topology
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_type_section_in_chart_model_grade {k : ℕ} (p : Fin (k+1))
    (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) {x : E}
    (hx : x ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a w.val x ∈ cxNativeExactGrade E (cxAtlasModelJ E) p := by
  have H : cxActualAtlasFieldProjection E M p w.val = w.val := by
    funext y
    let J : E →L[ℝ] E := cxInducedComplexAtlasJ E M y
    exact (cx_actual_type_projection_eq_self_iff E J
      (cx_induced_complex_atlas_J_square E M y) p (w.val y)).mpr (w.property.2 y)
  have h := cx_intrinsic_projected_coeff_on_real_chart_target E M p a w.val x hx
  rw [H] at h
  exact (cx_actual_type_projection_eq_self_iff E (cxAtlasModelJ E)
    (cx_atlas_model_J_square E) p _).mp h.symm

variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_chart_typed_derivative_tail (b : Basis κ ℂ (Cx E)) (p : Fin (k+1))
    (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) {x : E}
    (hx : x ∈ (chartAt E a).target) (z : Cx E) :
    cxActualComplexAltSlotD b (cxActualAtlasFormInChart E M a w.val) x z ∈
      cxNativeExactGrade E (cxAtlasModelJ E) p :=
  cx_actual_derivative_complex_tail_grade E (cxAtlasModelJ E) (cx_atlas_model_J_square E)
    b p (cxActualAtlasFormInChart E M a w.val) x
    (cx_actual_native_chart_table_differentiable E M b a w.val w.property.1 hx)
    (eventually_of_mem ((chartAt E a).open_target.mem_nhds hx)
      (fun _ hy => cx_actual_type_section_in_chart_model_grade E M p a w hy)) z

theorem cx_actual_chart_typed_exterior_other_projections_zero (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) {x : E}
    (hx : x ∈ (chartAt E a).target) (r : Fin (k+2)) (hr₀ : r.val ≠ p.val)
    (hr₁ : r.val ≠ p.val+1) :
    cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) r
      (cxActualChartSignedExterior E M b a w.val x) = 0 :=
  cx_actual_signed_exterior_other_projections_zero E (cxAtlasModelJ E) (cx_atlas_model_J_square E)
    b p (cxActualAtlasFormInChart E M a w.val) x
    (cx_actual_native_chart_table_differentiable E M b a w.val w.property.1 hx)
    (eventually_of_mem ((chartAt E a).open_target.mem_nhds hx)
      (fun _ hy => cx_actual_type_section_in_chart_model_grade E M p a w hy))
    r hr₀ hr₁

def cxActualChartExteriorTypeComponents (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) (x : E) :
    (cxNativeExactGrade E (cxAtlasModelJ E) p.castSucc) ×
      (cxNativeExactGrade E (cxAtlasModelJ E) p.succ) :=
  let c := cxNativeGradeDecomposition E (cxAtlasModelJ E) (k+1) (cx_atlas_model_J_square E)
    (cxActualChartSignedExterior E M b a w.val x)
  (c p.castSucc,c p.succ)

theorem cx_actual_chart_exterior_two_types_exact (b : Basis κ ℂ (Cx E))
    (p : Fin (k+1)) (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) {x : E}
    (hx : x ∈ (chartAt E a).target) :
    cxActualChartSignedExterior E M b a w.val x =
      (cxActualChartExteriorTypeComponents E M b p a w x).1.val +
      (cxActualChartExteriorTypeComponents E M b p a w x).2.val :=
  cx_actual_signed_exterior_is_sum_of_two_projections E (cxAtlasModelJ E) (cx_atlas_model_J_square E)
    b p (cxActualAtlasFormInChart E M a w.val) x
    (cx_actual_native_chart_table_differentiable E M b a w.val w.property.1 hx)
    (eventually_of_mem ((chartAt E a).open_target.mem_nhds hx)
      (fun _ hy => cx_actual_type_section_in_chart_model_grade E M p a w hy))

end

#print axioms cx_actual_type_section_in_chart_model_grade
#print axioms cx_actual_chart_typed_derivative_tail
#print axioms cx_actual_chart_typed_exterior_other_projections_zero
#print axioms cxActualChartExteriorTypeComponents
#print axioms cx_actual_chart_exterior_two_types_exact

end CannasHarness.Chapter14ActualComplexification
