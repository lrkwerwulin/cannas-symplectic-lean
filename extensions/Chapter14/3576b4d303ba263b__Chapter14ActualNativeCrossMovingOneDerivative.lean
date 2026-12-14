import CannasHarness.Chapter14ActualNativeOneExteriorTwoSlots
import CannasHarness.Chapter14ActualNativeSmoothOnePullback
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The moving one-slot derivative and signed cancellation across actual charts

The literal norm one-form readout is differentiated on the true open
cross-chart preimage. Its actual Hessian term is then removed by
antisymmetrization, using symmetry of the second derivative of the
real representation of the same map.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Filter ChartedSpace Module
open scoped Manifold ContDiff TensorProduct Topology
namespace CannasHarness.Chapter14ActualComplexification

section Cross
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
variable {κ ν : Type*} [Fintype κ] [Fintype ν]

theorem cx_actual_native_one_pullback_chart_moving_deriv (BE : Basis κ ℝ E) (BF : Basis ν ℝ F)
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (w : cxNativeCoeffSections F N ∞ 1)
    (a : M) (b : N) (z : E) (hz : z ∈ cxActualMapChartDomain E M F N g a b) (u v : E) :
    let G := cxActualMapInCharts E M F N g a b
    let L := fderiv ℝ G
    let A := cxActualRealLiftOneChart F N BF b w.val
    let P := cxActualRealLiftOneChart E M BE a (cxActualNativePullbackOne E M F N g hg w).val
    fderiv ℝ P z u v = fderiv ℝ A (G z) (L z u) (L z v) +
      A (G z) (fderiv ℝ L z u v) := by
  intro G L A P
  have hG : ContDiffAt ℝ ∞ G z :=
    (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz).restrict_scalars ℝ
  have hdG := hG.differentiableAt (by simp)
  have hdL : DifferentiableAt ℝ L z := (hG.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hzE : z ∈ (chartAt E a).target := hz.1
  have hzF : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hdP : DifferentiableAt ℝ P z :=
    ((cx_actual_real_lift_one_chart_norm_smooth E M BE a
      (cxActualNativePullbackOne E M F N g hg w).val
      (cxActualNativePullbackOne E M F N g hg w).property).contDiffAt
        ((chartAt E a).open_target.mem_nhds hzE)).differentiableAt (by simp)
  have hdA : DifferentiableAt ℝ A (G z) :=
    ((cx_actual_real_lift_one_chart_norm_smooth F N BF b w.val w.property).contDiffAt
      ((chartAt F b).open_target.mem_nhds hzF)).differentiableAt (by simp)
  have heq : (fun y => P y v) =ᶠ[𝓝 z] (fun y => A (G y) (L y v)) :=
    (cx_actual_native_one_pull_chart_eqOn_real E M F N BF g hg w.val a b v).eventuallyEq_of_mem
      ((cx_actual_map_chart_domain_open E M F N g hg.continuous a b).mem_nhds hz)
  have hslot := (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp z hdL.hasFDerivAt
  have hcoef := hdA.hasFDerivAt.comp z hdG.hasFDerivAt
  have hp := DFunLike.congr_fun ((hcoef.clm_apply hslot).congr_of_eventuallyEq heq).fderiv u
  change fderiv ℝ (fun y => P y v) z u =
    A (G z) (fderiv ℝ L z u v) + fderiv ℝ A (G z) (L z u) (L z v) at hp
  rw [cx_actual_one_fixed_clm_eval_fderiv hdP u v] at hp
  exact hp.trans (add_comm _ _)

theorem cx_actual_native_d_one_cross_chart (BE : Basis κ ℝ E) (BF : Basis ν ℝ F)
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (w : cxNativeCoeffSections F N ∞ 1)
    (a : M) (b : N) (z : E) (hz : z ∈ cxActualMapChartDomain E M F N g a b)
    (v : Fin 2 → E) :
    let G := cxActualMapInCharts E M F N g a b
    let L := fderiv ℝ G z
    cxActualAtlasFormInChart E M a
      (cxActualNativeSmoothExterior E M (cxActualNativePullbackOne E M F N g hg w)).val z
      (fun i => realLift E (v i)) =
    cxActualAtlasFormInChart F N b (cxActualNativeSmoothExterior F N w).val (G z)
      (fun i => realLift F (L (v i))) := by
  intro G L
  let A := cxActualRealLiftOneChart F N BF b w.val
  let D := fderiv ℝ A (G z)
  let H := fderiv ℝ (fderiv ℝ G) z
  have hzE : z ∈ (chartAt E a).target := hz.1
  have hzF : G z ∈ (chartAt F b).target := cx_actual_map_in_charts_mapsTo E M F N g a b hz
  have hG : ContDiffAt ℝ ∞ G z :=
    (cx_actual_holomorphic_map_in_charts_contDiffAt E M F N g hg a b hz).restrict_scalars ℝ
  have hG₂ := contDiffAt_infty.1 hG 2
  have hh : H (v 0) (v 1) = H (v 1) (v 0) :=
    (hG₂.isSymmSndFDerivAt (by simp)).eq (v 0) (v 1)
  rw [cx_actual_native_d_one_chart_two_slots E M BE a _ z hzE v,
      cx_actual_native_d_one_chart_two_slots F N BF b w (G z) hzF (fun i => L (v i)),
      cx_actual_native_one_pullback_chart_moving_deriv E M F N BE BF g hg w a b z hz (v 0) (v 1),
      cx_actual_native_one_pullback_chart_moving_deriv E M F N BE BF g hg w a b z hz (v 1) (v 0)]
  change (D (L (v 0)) (L (v 1)) + A (G z) (H (v 0) (v 1))) -
     (D (L (v 1)) (L (v 0)) + A (G z) (H (v 1) (v 0))) =
    D (L (v 0)) (L (v 1)) - D (L (v 1)) (L (v 0))
  rw [hh]
  ring

end Cross

#print axioms cx_actual_native_one_pullback_chart_moving_deriv
#print axioms cx_actual_native_d_one_cross_chart

end CannasHarness.Chapter14ActualComplexification
