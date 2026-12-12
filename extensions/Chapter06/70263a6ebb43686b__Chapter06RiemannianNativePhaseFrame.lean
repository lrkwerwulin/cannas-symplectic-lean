import CannasHarness.Chapter06RiemannianCompactMetricDisk
import CannasHarness.Chapter06ActualTangentChartDerivative

/-! Explicit geometric interpretation of a slope in the original real
coordinates, both as a vector in the full tangent bundle and in the
true original metric. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 710000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M

theorem chartFrame_actual_inverse (p x : M) (hx : x ∈ (chartAt E p).source)
    (u : TangentSpace IE x) : chartFrame p ((actualTangentChart p x hx) u) x = u := by
  let b := trivializationAt E (TangentSpace IE) p
  have hb := actualTangentChart_bundle p x hx u
  have hbx : x ∈ b.baseSet := by simpa only [b,TangentBundle.trivializationAt_baseSet] using hx
  change (b (⟨x,u⟩ : TM)).2 = _ at hb
  rw [← hb]
  change b.symmL ℝ x (b (⟨x,u⟩ : TM)).2 = u
  rw [← b.continuousLinearMapAt_apply_of_mem ℝ hbx,b.symmL_continuousLinearMapAt hbx]

theorem nativePhaseChart_apply_chartFrame (p x : M) (hx : x ∈ (extChartAt IE p).source) (v : E) :
    nativePhaseChart (E := E) p (⟨x,chartFrame p v x⟩ : TM) = (extChartAt IE p x,v) := by
  let b := trivializationAt E (TangentSpace IE) p
  have hbx : x ∈ b.baseSet := by
    simpa only [b,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hx
  rw [nativePhaseChart_apply p _ hx]
  change (extChartAt IE p x,(b (⟨x,b.symmL ℝ x v⟩ : TM)).2) = (extChartAt IE p x,v)
  rw [← b.continuousLinearMapAt_apply_of_mem ℝ hbx,b.continuousLinearMapAt_symmL hbx]

theorem nativePhaseChart_symm_chartFrame (p x : M) (hx : x ∈ (extChartAt IE p).source) (v : E) :
    (nativePhaseChart (E := E) p).symm (extChartAt IE p x,v) = (⟨x,chartFrame p v x⟩ : TM) := by
  let z : TM := ⟨x,chartFrame p v x⟩
  have hzS := (nativePhaseChart_source p z).2 hx
  rw [← nativePhaseChart_apply_chartFrame p x hx v]
  exact (nativePhaseChart p).left_inv hzS

variable [FiniteDimensional ℝ E]

theorem original_metric_chartFrame_square (G : SmoothRiemannianMetric E M)
    (p x : M) (hx : x ∈ (extChartAt IE p).source) (v : E) :
    originalTangentSquare G (⟨x,chartFrame p v x⟩ : TM) = chartGram G p (extChartAt IE p x) v v := by
  rw [originalTangentSquare_in_chart G p _ hx,nativePhaseChart_apply_chartFrame p x hx v]

#print axioms chartFrame_actual_inverse
#print axioms nativePhaseChart_symm_chartFrame
#print axioms original_metric_chartFrame_square
end CannasHarness.Smooth.Ch06RiemannianCoordinates
