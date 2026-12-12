import CannasHarness.Chapter06RiemannianActualNormalLift

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 520000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)

def chartActualMetricNormalOperator (p x : X) : Q →L[ℝ] E :=
  (metricNormalResidual (derivativeInChosenCharts (F := F) (E := E) i p x)
    (chartGram G (i p) (extChartAt IE (i p) (i x)))).comp (fixedNormalInclusion h p)

omit [T2Space M] [FiniteDimensional ℝ F] in
theorem chartTangent_injective_on_normal_patch (p x : X) (hx : x ∈ normalQuotientPatch h p) :
    Injective (derivativeInChosenCharts (F := F) (E := E) i p x) := by
  let D := derivativeInChosenCharts (F := F) (E := E) i p x
  let C := (chosenSplit h p).P
  obtain ⟨L,hL⟩ := normalQuotientPatch_invertible h p hx
  have he : (L : F →L[ℝ] F) = C.comp D := hL
  intro u v huv
  apply L.injective
  have hu : L u = C (D u) := congrArg (fun A : F →L[ℝ] F => A u) he
  have hv : L v = C (D v) := congrArg (fun A : F →L[ℝ] F => A v) he
  exact hu.trans ((congrArg (fun z : E => C z) huv).trans hv.symm)

theorem chartTangentMetric_invertible_on_normal_patch (p x : X) (hx : x ∈ normalQuotientPatch h p) :
    (inducedTangentGram (derivativeInChosenCharts (F := F) (E := E) i p x)
      (chartGram G (i p) (extChartAt IE (i p) (i x)))).IsInvertible := by
  let c := extChartAt IE (i p)
  have hS : i x ∈ c.source := by simpa only [c,extChartAt_source] using (show i x ∈ (chartAt E (i p)).source from hx.1.2)
  have hz := c.map_source hS
  have hg := actual_chart_metric G (i p)
  exact inducedTangentGram_isInvertible _ _ (chartTangent_injective_on_normal_patch h p x hx)
    (hg.symmetric _ hz) (hg.positive _ hz)

#print axioms chartTangentMetric_invertible_on_normal_patch

end CannasHarness.Smooth.Ch06RiemannianCoordinates
