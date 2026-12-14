import CannasHarness.Chapter14ActualChartExteriorTypeSupport

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1120000

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace ActualCannasCh14LocalExteriorTwoTypesRAW
open CannasHarness.Chapter14ActualComplexification

theorem original_omitting_one_index_removes_exactly_its_positive_mark
    {k : ℕ} (s : Finset (Fin (k+1))) (i : Fin (k+1)) :
    (Finset.univ.filter (fun j : Fin k => i.succAbove j ∈ s)).card =
      if i ∈ s then s.card-1 else s.card :=
  cx_omitted_positive_slots_card s i

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem original_true_same_chart_differentiated_tail_retains_type
    (b : Basis κ ℂ (ℂ ⊗[ℝ] E)) (p : Fin (k+1)) (a : M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) (x : E)
    (hx : x ∈ (chartAt E a).target) (z : ℂ ⊗[ℝ] E) :
    cxActualComplexAltSlotD b (cxActualAtlasFormInChart E M a w.val) x z ∈
      cxNativeExactGrade E (cxAtlasModelJ E) p :=
  cx_actual_chart_typed_derivative_tail E M b p a w hx z

theorem original_all_other_actual_model_projections_vanish
    (b : Basis κ ℂ (ℂ ⊗[ℝ] E)) (p : Fin (k+1)) (a : M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) (x : E)
    (hx : x ∈ (chartAt E a).target) (r : Fin (k+2)) (hr₀ : r.val ≠ p.val)
    (hr₁ : r.val ≠ p.val+1) :
    let d := cxActualChartSignedExterior E M b a w.val x
    ((cxNativeGradeDecomposition E (cxAtlasModelJ E) (k+1) (cx_atlas_model_J_square E)) d r).val = 0 :=
  cx_actual_chart_typed_exterior_other_projections_zero E M b p a w hx r hr₀ hr₁

theorem original_true_local_signed_exterior_is_sum_in_two_actual_types
    (b : Basis κ ℂ (ℂ ⊗[ℝ] E)) (p : Fin (k+1)) (a : M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) (x : E) (hx : x ∈ (chartAt E a).target) :
    let D := cxActualChartSignedExterior E M b a w.val x
    ∃ u : cxNativeExactGrade E (cxAtlasModelJ E) p.castSucc,
      ∃ v : cxNativeExactGrade E (cxAtlasModelJ E) p.succ, D = u.val + v.val :=
  ⟨(cxActualChartExteriorTypeComponents E M b p a w x).1,
    (cxActualChartExteriorTypeComponents E M b p a w x).2,
    cx_actual_chart_exterior_two_types_exact E M b p a w hx⟩

#print axioms original_omitting_one_index_removes_exactly_its_positive_mark
#print axioms original_true_same_chart_differentiated_tail_retains_type
#print axioms original_all_other_actual_model_projections_vanish
#print axioms original_true_local_signed_exterior_is_sum_in_two_actual_types

end ActualCannasCh14LocalExteriorTwoTypesRAW
