import CannasHarness.Chapter06RiemannianBasedNearestVariation
import CannasHarness.Chapter06RiemannianOriginalSubmanifoldCurves
import CannasHarness.Chapter06RiemannianNativePhaseFrame
import CannasHarness.Chapter06RiemannianSmoothNormalEmbedding

/-! A short original geodesic shooting from any nearest point of the
embedded submanifold is actually in its original metric-normal fiber.
Its exact quotient representative has norm equal to the actual
distance, not merely bounded by it. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold ENNReal
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle IE M
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i

theorem actual_nearest_base_normal_lift {G : SmoothRiemannianMetric E M} {p y : M}
    {A : ActualChartSprayGerm G p} {x : X} (hx : i x ∈ (extChartAt IE p).source)
    (B : ActualBasedNormalBall G p A (extChartAt IE p (i x))) {v : E}
    (hv : v ∈ Metric.ball (0:E) B.radius)
    (hr : anchorRadialNorm G p (extChartAt IE p (i x)) v ≤ B.barrier) (hEnd : B.point v = y)
    (hNearest : ∀ x' : X, originalPiecewiseEDist G (i x) y ≤ originalPiecewiseEDist G (i x') y) :
    ∃ z : NB, z.proj = x ∧
      normalMetricToTangent h G z = (⟨i x,chartFrame p v (i x)⟩ : TM) ∧
      originalPiecewiseEDist G (i x) y =
        ENNReal.ofReal (Real.sqrt (originalTangentSquare G (normalMetricToTangent h G z))) := by
  let c := extChartAt IE p
  let q := c (i x)
  let w : TangentSpace IE (i x) := chartFrame p v (i x)
  have hS : i x ∈ (chartAt E p).source := (extChartAt_source IE p) ▸ hx
  have hBase : c.symm q = i x := c.left_inv hx
  have hOrt (u : TangentSpace IF x) : (G.metric (i x)).bilinear w (mfderiv IF IE i x u) = 0 := by
    obtain ⟨γ,hγ0,hγChart,hγDer⟩ := original_immersed_curve_realizes_chart_velocity h.smooth p x hS u
    let β : ℝ → E := c ∘ i ∘ γ
    have hβ0 : β 0 = q := by change c (i (γ 0)) = c (i x); rw [hγ0]
    have hN : ∀ᶠ t in 𝓝 (0:ℝ),
        originalPiecewiseEDist G (c.symm q) (B.point v) ≤
        originalPiecewiseEDist G (c.symm (β t)) (B.point v) := by
      filter_upwards [hγChart] with t ht
      have htS : i (γ t) ∈ c.source := (extChartAt_source IE p).symm ▸ ht
      have hbt : c.symm (β t) = i (γ t) := c.left_inv htS
      rw [hBase,hEnd,hbt]
      exact hNearest (γ t)
    have hChar := B.orthogonal_to_actual_base_curve hv hr hγDer hβ0 hN
    change chartGram G p q v ((actualTangentChart p (i x) hS) (mfderiv IF IE i x u)) = 0 at hChar
    rw [chartGram_apply] at hChar
    change (G.metric (c.symm q)).bilinear (chartFrame p v (c.symm q))
      (chartFrame p ((actualTangentChart p (i x) hS) (mfderiv IF IE i x u)) (c.symm q)) = 0 at hChar
    rw [hBase,chartFrame_actual_inverse p (i x) hS] at hChar
    exact hChar
  let a : NF x := Submodule.Quotient.mk w
  let z : NB := ⟨x,a⟩
  have hw : w = nativeMetricNormalLift h G x a := nativeMetricNormalLift_unique h G x a w hOrt rfl
  have hZ : normalMetricToTangent h G z = (⟨i x,w⟩ : TM) :=
    congrArg (Bundle.TotalSpace.mk (i x)) hw.symm
  refine ⟨z,rfl,hZ,?_⟩
  rw [hZ,show (⟨i x,w⟩ : TM) = ⟨i x,chartFrame p v (i x)⟩ from rfl,original_metric_chartFrame_square G p (i x) hx v]
  have hL := B.short_radial_is_actual_distance hv hr
  rwa [hBase,hEnd] at hL

#print axioms actual_nearest_base_normal_lift
end CannasHarness.Smooth.Ch06RiemannianCoordinates
