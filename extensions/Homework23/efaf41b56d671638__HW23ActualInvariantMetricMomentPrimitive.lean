import CannasHarness.HW23ActualRadianInvariantMetricTransport
import CannasHarness.HW23ActualChartMetricMomentPrimitive

/-! Discharge the local pullback-invariance premise of the original
negative-moment primitive using the actual ambient invariant metric.
The near-zero time restriction comes only from the genuine chart
source. There is no supplied chart invariance, Stokes, or integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
variable (p : M)
local notation "c" => extChartAt IE p

/-- Ambient native invariance implies the precise local chart
pullback-invariance premise for the measured normalized covector.
The orbit remains in the actual chart source for all sufficiently
small real times, by continuity at the real time zero. -/
theorem actualRadianChartNormalizedCovector_localInvariant_metric
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hG : ActualRadianMetricInvariant G)
    (y : E) (hy : y ∈ (c).target) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v : E,
      actualRadianChartNormalizedCovector p G (actualRadianActionInChart p (t,y))
          (fderiv ℝ (fun z => actualRadianActionInChart p (t,z)) y v) =
        actualRadianChartNormalizedCovector p G y v := by
  filter_upwards [actualNativeNormalizedCovector_localChartPullback_metric p hA G hG y hy]
    with t ht
  dsimp only at ht
  intro v
  rw [actualRadianChartNormalizedCovector_is_pullback p hA G _ _ ht.1,
    actualRadianChartNormalizedCovector_is_pullback p hA G _ _ hy]
  exact ht.2 v

/-- The specific negative-moment metric connection used in the
clockwise boundary calculation has the prescribed signed ordinary
two-slot derivative at each actual nonfixed chart-target point.
Its local invariance is derived, with the single actual ambient
condition of metric invariance and the true radian action. -/
theorem actualChartMinusMomentPrimitive_signedDerivative_of_invariant_metric
    (e : E ≃ₗᵢ[ℝ] ℂ) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hInv : ActualRadianMetricInvariant G)
    (μ : M → ℝ) (y : E) (hy : y ∈ (c).target)
    (hMove : actualNativeRadianField (E := E) ((c).symm y) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G ((c).symm y) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) y)
    (hMu : DifferentiableAt ℝ (fun z => μ ((c).symm z)) y)
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (hSkew : ∀ u v : E, Ω u v = -Ω v u)
    (hHam : ∀ v : E, fderiv ℝ (fun z => μ ((c).symm z)) y v =
      Ω (actualRadianChartField p y) v) :
    let β := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
    ∀ u v : E, fderiv ℝ β y u v - fderiv ℝ β y v u = Ω u v :=
  actualChartMinusMomentPrimitive_signedDerivative p e hA G μ y hy hMove hPos hMetric hMu Ω hSkew hHam
    (actualRadianChartNormalizedCovector_localInvariant_metric p hA G hInv y hy)

#print axioms actualRadianChartNormalizedCovector_localInvariant_metric
#print axioms actualChartMinusMomentPrimitive_signedDerivative_of_invariant_metric
end CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitive
