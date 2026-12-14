import CannasHarness.Chapter14ActualNativeTypedExteriorPair

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1020000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace ActualCannasCh14NativeTypedExteriorRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ} {p : Fin (k+1)}

theorem actual_book_type_pair (w : cxNativeCoeffTypeSections E M ∞ k p) :
    (cxActualNativePartial E M w).val =
        cxActualAtlasFieldProjection E M p.succ
          (cxActualNativeExteriorField E M ⟨w.val,w.property.1⟩) ∧
      (cxActualNativeBarPartial E M w).val =
        cxActualAtlasFieldProjection E M p.castSucc
          (cxActualNativeExteriorField E M ⟨w.val,w.property.1⟩) :=
  ⟨rfl,rfl⟩

theorem actual_smooth_readout (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p)
    (v : Fin (k+1) → ℂ ⊗[ℝ] E) :
    ContDiffOn ℝ ∞
      (fun y => cxActualAtlasFormInChart E M a (cxActualNativePartial E M w).val y v)
      (chartAt E a).target ∧
    ContDiffOn ℝ ∞
      (fun y => cxActualAtlasFormInChart E M a (cxActualNativeBarPartial E M w).val y v)
      (chartAt E a).target :=
  ⟨(cxActualNativePartial E M w).property.1 a v,
    (cxActualNativeBarPartial E M w).property.1 a v⟩

theorem actual_sum_of_two_smooth_operators (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeExteriorField E M (⟨w.val,w.property.1⟩ : cxNativeCoeffSections E M ∞ k) =
      (cxActualNativePartial E M w).val + (cxActualNativeBarPartial E M w).val :=
  (cx_actual_native_typed_exterior_is_sum E M w).trans (add_comm _ _)

theorem actual_typed_operators_in_true_chart (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) (y : E)
    (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativePartial E M w).val y =
        (cxActualChartExteriorTypeComponents E M B p a w y).2.val ∧
    cxActualAtlasFormInChart E M a (cxActualNativeBarPartial E M w).val y =
        (cxActualChartExteriorTypeComponents E M B p a w y).1.val :=
  cx_actual_native_typed_exterior_pair_true_chart E M B a w y hy

theorem actual_all_other_projections_zero (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) (y : E) (hy : y ∈ (chartAt E a).target)
    (r : Fin (k+2)) (hr₀ : r ≠ p.castSucc) (hr₁ : r ≠ p.succ) :
    cxActualAtlasFormInChart E M a (cxActualNativeTypedExteriorProjection E M r w).val y = 0 ∧
    cxActualNativeTypedExteriorProjection E M r w = 0 :=
  ⟨cx_actual_native_typed_exterior_other_true_chart_zero E M B a w y hy r hr₀ hr₁,
    cx_actual_native_typed_exterior_other_zero E M w r hr₀ hr₁⟩

end

#print axioms actual_smooth_readout
#print axioms actual_sum_of_two_smooth_operators
#print axioms actual_typed_operators_in_true_chart
#print axioms actual_all_other_projections_zero

end ActualCannasCh14NativeTypedExteriorRAW
