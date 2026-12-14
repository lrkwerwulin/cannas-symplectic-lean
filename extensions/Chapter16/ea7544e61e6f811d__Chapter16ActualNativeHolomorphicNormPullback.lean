import CannasHarness.Chapter14ActualCrossModelExteriorNaturality
import CannasHarness.Chapter16ActualNativeHolomorphicTypedPullback
import CannasHarness.Chapter14ActualRealLiftExteriorCompatibility

/-! The true finite-degree exterior pullback: on the same actual
open cross-chart domain the norm-continuous real restrictions agree,
so the moving derivative and Hessian cancellation apply literally.
Real-tensor exhaustion and the true chart inverse identify the
intrinsic output fields without a choice of a proxy bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1360000
noncomputable section

open Set Filter ChartedSpace Module
open scoped Manifold ContDiff TensorProduct Topology
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable {κ ν : Type*} [Fintype κ] [Fintype ν] {k : ℕ}

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_finite_pull_chart_norm_eqOn (BE : Basis κ ℝ E) (BF : Basis ν ℝ F)
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (w : cxNativeCoeffSections F N ∞ k)
    (a : M) (b : N) :
    let G := cxActualMapInCharts E M F N g a b
    EqOn (cxActualRealLiftChartForm E M BE a (cxActualNativePullbackSmooth E M F N g hg w).val)
      (fun z => (cxActualRealLiftChartForm F N BF b w.val (G z)).compContinuousLinearMap
        (fderiv ℝ G z))
      (cxActualMapChartDomain E M F N g a b) := by
  intro G z hz
  ext v
  exact cx_actual_native_finite_pull_chart_eqOn_real E M F N g hg w.val a b v hz

theorem cx_actual_native_d_finite_cross_chart_norm (BE : Basis κ ℝ E) (BF : Basis ν ℝ F)
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (w : cxNativeCoeffSections F N ∞ k)
    (a : M) (b : N) (z : E) (hz : z ∈ cxActualMapChartDomain E M F N g a b) :
    let G := cxActualMapInCharts E M F N g a b
    cxActualRealLiftChartForm E M BE a
      (cxActualNativeSmoothExterior E M (cxActualNativePullbackSmooth E M F N g hg w)).val z =
      ContinuousAlternatingMap.compContinuousLinearMap
        (cxActualRealLiftChartForm F N BF b (cxActualNativeSmoothExterior F N w).val (G z))
        (fderiv ℝ G z) := by
  let G := cxActualMapInCharts E M F N g a b
  let A := cxActualRealLiftChartForm F N BF b w.val
  let P := cxActualRealLiftChartForm E M BE a (cxActualNativePullbackSmooth E M F N g hg w).val
  let U (y : E) := (A (G y)).compContinuousLinearMap (fderiv ℝ G y)
  have hbz : G z ∈ (chartAt F b).target :=
    cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hG : ContDiffAt ℝ 2 G z := contDiffAt_infty.1
    ((cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz).restrict_scalars ℝ) 2
  have hA : DifferentiableAt ℝ A (G z) :=
    ((cx_actual_real_lift_chart_norm_smooth F N BF b w.val w.property).contDiffAt
      ((chartAt F b).open_target.mem_nhds hbz)).differentiableAt (by simp)
  have he : P =ᶠ[𝓝 z] U := eventually_of_mem
    ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz)
    (fun y hy => cx_actual_native_finite_pull_chart_norm_eqOn E M F N BE BF g hg w a b hy)
  have hD : fderiv ℝ P z = fderiv ℝ U z := he.fderiv_eq
  have hSource := cx_actual_native_d_chart_real_lift_alternatize E M BE (BE.baseChange ℂ) a
    (cxActualNativePullbackSmooth E M F N g hg w) hz.1
  have hTarget := cx_actual_native_d_chart_real_lift_alternatize F N BF (BF.baseChange ℂ) b w hbz
  dsimp only
  calc
    _ = ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ P z) := hSource
    _ = ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ U z) :=
      congrArg ContinuousAlternatingMap.alternatizeUncurryFin hD
    _ = ContinuousAlternatingMap.compContinuousLinearMap
        (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A (G z))) (fderiv ℝ G z) :=
      cx_alternatize_cross_model_fderiv_pullback G A z hG hA
    _ = _ := congrArg (fun T => T.compContinuousLinearMap (fderiv ℝ G z)) hTarget.symm
end


#print axioms cx_actual_native_finite_pull_chart_norm_eqOn
#print axioms cx_actual_native_d_finite_cross_chart_norm

end CannasHarness.Chapter14ActualComplexification
