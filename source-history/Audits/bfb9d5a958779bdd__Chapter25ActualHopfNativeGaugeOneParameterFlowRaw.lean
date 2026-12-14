import CannasHarness.Chapter25ActualHopfNativeGaugeOneParameterFlow
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeGaugeOneParameterFlowRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeGaugeOneParameterFlow
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawActualHopfGaugeFlowVelocity (X : HopfS2 → ℝ)
    (t : ℝ) (z : HopfS3) :
    mfderiv IR IT (fun s : ℝ => actualHopfGaugeFlow X s z) t (1 : ℝ) =
      ((· • ·) : ℝ → X3 → X3) (X (actualHopfRound (actualHopfGaugeFlow X t z)))
        (actualHopfVerticalGenerator (actualHopfGaugeFlow X t z)) :=
  actualHopfGaugeFlow_generator X t z

#print axioms rawActualHopfGaugeFlowVelocity
end CannasHarness.Chapter25ActualHopfNativeGaugeOneParameterFlowRaw
