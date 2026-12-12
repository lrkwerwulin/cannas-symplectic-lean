import CannasHarness.Chapter06RiemannianNativeExpPatch
import CannasHarness.Chapter06RiemannianNormalTotalChart
import CannasHarness.Chapter06RiemannianNormalPhaseDerivative
import CannasHarness.Chapter06RiemannianSmoothNormalEmbedding

/-! The genuine ambient tangent chart of the orthogonal normal
quotient representative is the actual nonlinear coordinate model
whose derivative was computed, not a model assumed to represent it. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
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
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "TM" => TangentBundle IE M

theorem actual_normalLift_ambient_phase (p : X) (z : NB) (hz : z ∈ (literalNormalPhaseChart h p).source) :
    nativePhaseChart (E := E) (i p) (normalMetricToTangent h G z) =
      normalPhaseModel h G p (literalNormalPhaseChart h p z) := by
  let x := z.proj
  let c := extChartAt IF p
  let d := extChartAt IE (i p)
  let b := trivializationAt E (TangentSpace IE) (i p)
  have hx := ((literalNormalPhaseChart_source_apply h p).1 z).1 hz
  have hxC : x ∈ c.source := by
    change x ∈ (extChartAt IF p).source
    rw [extChartAt_source]
    exact hx.1.1
  have hxD : i x ∈ d.source := by
    change i x ∈ (extChartAt IE (i p)).source
    rw [extChartAt_source]
    exact hx.1.2
  let T := actualNormalFiberChart h p x hx
  have hQ := (literalNormalPhaseChart_source_apply h p).2 z hx
  have hA := nativePhaseChart_apply (i p) (normalMetricToTangent h G z) hxD
  have hM := actual_metricNormalLift_in_original_quotient_chart h G p x hx (T z.snd)
  change fixedAmbientFrame h p x hx (nativeMetricNormalLift h G x (T.symm (T z.snd))) =
    chartActualMetricNormalOperator h G p x (T z.snd) at hM
  rw [ContinuousLinearEquiv.symm_apply_apply] at hM
  rw [hA,hQ]
  change (d (i x),(b (normalMetricToTangent h G z)).2) =
    (d (i (c.symm (c x))),chartActualMetricNormalOperator h G p (c.symm (c x)) (T z.snd))
  rw [c.left_inv hxC]
  have he : (b (⟨i x,nativeMetricNormalLift h G x z.snd⟩ : TM)).2 =
      chartActualMetricNormalOperator h G p x (T z.snd) := by
    rw [actualTangentChart_bundle (i p) (i x) hx.1.2]
    exact hM
  exact congrArg (fun u : E => (d (i x),u)) he

#print axioms actual_normalLift_ambient_phase
end CannasHarness.Smooth.Ch06RiemannianCoordinates
