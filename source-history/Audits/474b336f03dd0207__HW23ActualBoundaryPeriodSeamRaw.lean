import CannasHarness.HW23ActualBoundaryPeriodSeam

/-! Literally the original positive and negative coefficients,
the same signed marked endpoint value, and arbitrary real cuts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryPeriodSeamRaw
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualPolarClockReversal
open CannasHarness.Smooth.HW23ActualBoundaryPeriodSeam

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => (𝓘(ℝ,E))

theorem literal_independent_signed_radial_periods (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (μ : M → ℝ) (hμ : Continuous μ) (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (extChartAt IE p).target)
    (hPos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    {r : ℝ} (hr : 0 < r)
    (hB : closedBall (extChartAt IE p p) r ⊆ (extChartAt IE p).target)
    (hX : ∀ t : ℝ, actualNativeRadianField (E := E) (actualClockwiseNativeCircle p e r t) ≠ 0)
    (a b : ℝ) :
    markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G r) a (a + 2 * Real.pi) =
      actualClockwisePrimitiveFiniteMeshIntegral p e μ G r ∧
    markedEndpointIntegral (actualForwardPolarMomentCoefficient p e G μ r) b (b + 2 * Real.pi) =
      -actualClockwisePrimitiveFiniteMeshIntegral p e μ G r :=
  actualBoundaryPeriod_arbitrarySeams p e hA μ hμ G hG hPos hr hB hX a b
#print axioms literal_independent_signed_radial_periods
end CannasHarness.Smooth.HW23ActualBoundaryPeriodSeamRaw
