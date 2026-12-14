import CannasHarness.Chapter14ActualNativeHolomorphicTwoChartKernel
import CannasHarness.Chapter14ActualNativeHolomorphicH20Functoriality

/-! Local preservation of the genuine holomorphic two-form coefficient
criterion under a true map between independent charts. Only
holomorphicity of the target coefficients at the actual image point
is used, not global closedness of the given two-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1460000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Local
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

theorem cx_actual_native_h20_cross_chart_holomorphic_coeff_at
    (BE : Basis κ ℂ (Cx E)) (BF : Basis ν ℂ (Cx F))
    (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (w : cxActualNativeSmoothBidegree F N 2 0) (a : M) (b : N) (z : E)
    (hz : z ∈ cxActualMapChartDomain E M F N g a b)
    (hF : ∀ t : Fin 2 → ν, DifferentiableAt ℂ
      (fun y => cxActualAtlasFormInChart F N b w.val y (fun i => BF (t i)))
      (cxActualMapInCharts E M F N g a b z)) :
    ∀ t : Fin 2 → κ, DifferentiableAt ℂ
      (fun y => cxActualAtlasFormInChart E M a
        (cxActualNativePullbackTwoType E M F N g hg (2 : Fin 3) w).val y (fun i => BE (t i))) z := by
  let G := cxActualMapInCharts E M F N g a b
  let V := cxActualNativeDolbeaultDifferential F N 2 0 w
  let U := cxActualNativePullbackTwoType E M F N g hg (2 : Fin 3) w
  have ht : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hV : cxActualAtlasFormInChart F N b V.val (G z) = 0 :=
    (cx_actual_native_h20_bar_chart_zero_iff_holomorphic_coeff_at F N BF w b (G z) ht).mpr hF
  apply (cx_actual_native_h20_bar_chart_zero_iff_holomorphic_coeff_at E M BE U a z hz.1).mp
  apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ E)
  intro v
  have hSource := congrArg
    (fun β : cxActualNativeSmoothBidegree E M 2 1 =>
      cxActualAtlasFormInChart E M a β.val z (fun i => realLift E (v i)))
    (cx_actual_native_h20_outgoing_pullback E M F N g hg w)
  have hPull := cx_actual_native_three_pull_chart_eqOn_real E M F N g hg V.val a b v hz
  change cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g V.val) z
      (fun i => realLift E (v i)) =
    cxActualAtlasFormInChart F N b V.val (G z)
      (fun i => realLift F (fderiv ℝ G z (v i))) at hPull
  rw [hV, AlternatingMap.zero_apply] at hPull
  exact hSource.trans hPull

end Local

#print axioms cx_actual_native_h20_cross_chart_holomorphic_coeff_at

end CannasHarness.Chapter14ActualComplexification
