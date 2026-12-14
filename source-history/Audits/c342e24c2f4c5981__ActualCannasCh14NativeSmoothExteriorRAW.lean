import CannasHarness.Chapter14ActualNativeSmoothExterior

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 920000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace ActualCannasCh14NativeSmoothExteriorRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem actualLocalReadout (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxNativeCoeffSections E M ∞ k) (v : Fin (k+1) → E) :
    ContDiffOn ℝ ∞ (fun y =>
      cxActualChartSignedExterior E M B a w.val y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i))
      (chartAt E a).target :=
  cx_actual_chart_exterior_smooth_real_lifts E M B a w.val w.property v

theorem actualNativeReadout (a : M) (w : cxNativeCoeffSections E M ∞ k)
    (v : Fin (k+1) → Cx E) :
    ContDiffOn ℝ ∞
      (fun y => cxActualAtlasFormInChart E M a (cxActualNativeExteriorField E M w) y v)
      (chartAt E a).target :=
  cx_actual_native_exterior_coeff_regular E M w a v

theorem actualNoChange (w : cxNativeCoeffSections E M ∞ k) :
    (cxActualNativeSmoothExterior E M w).val = cxActualNativeExteriorField E M w :=
  cx_actual_smooth_exterior_val E M w

theorem actualAnyChartTable (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxNativeCoeffSections E M ∞ k) (v : Fin (k+1) → κ) :
    ContDiffOn ℝ ∞ (fun y =>
      cxActualChartSignedExterior E M B a w.val y (fun i => B (v i))) (chartAt E a).target ∧
    ∀ y, y ∈ (chartAt E a).target →
      cxActualAtlasFormInChart E M a (cxActualNativeSmoothExterior E M w).val y (fun i => B (v i)) =
        cxActualChartSignedExterior E M B a w.val y (fun i => B (v i)) :=
  ⟨cx_actual_chart_exterior_smooth_evaluation E M B a w.val w.property _,
    fun y hy => DFunLike.congr_fun (cx_actual_smooth_exterior_true_chart E M B a w y hy) _⟩

theorem actualExactSmoothTarget (B : Basis κ ℂ (Cx E)) (w : cxNativeCoeffSections E M ∞ k) :
    ∃! u : cxNativeCoeffSections E M ∞ (k+1),
      ∀ (a : M) (y : E), y ∈ (chartAt E a).target →
        cxActualAtlasFormInChart E M a u.val y = cxActualChartSignedExterior E M B a w.val y :=
  cx_actual_smooth_exterior_unique E M B w

end

#print axioms actualLocalReadout
#print axioms actualNativeReadout
#print axioms actualAnyChartTable
#print axioms actualExactSmoothTarget

end ActualCannasCh14NativeSmoothExteriorRAW
