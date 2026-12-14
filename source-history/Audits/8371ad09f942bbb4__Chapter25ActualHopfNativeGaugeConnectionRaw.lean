import CannasHarness.Chapter25ActualHopfNativeGaugeConnection
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeGaugeConnectionRaw
open Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawActualRadianInversion (g : RadianGroup) (v : TangentSpace IR g) :
    actualHopfRadianAngular g⁻¹
      (mfderiv IR IR (fun h : RadianGroup => h⁻¹) g v) = -actualHopfRadianAngular g v :=
  actualHopfRadianAngular_inv g v

theorem rawActualRadianClockDerivative (t v : ℝ) :
    actualHopfRadianAngular (Multiplicative.ofAdd (t : Radian))
      (mfderiv IR IR (fun s : ℝ => Multiplicative.ofAdd (s : Radian)) t v) = v :=
  actualHopfRadianAngular_on_real_clock t v

theorem rawActualGaugeMinusSign (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfConnection ((actualHopfGaugeDiffeomorph f hf).symm z)
      (mfderiv IT IT (actualHopfGaugeDiffeomorph f hf).symm z v) =
    actualHopfConnection z v - actualHopfRadianAngular (f (actualHopfRound z))
      (mfderiv IB IR f (actualHopfRound z) (mfderiv IT IB actualHopfRound z v)) := by
  exact congrArg (fun L : TangentSpace IT z →L[ℝ] ℝ => L v)
    (actualHopfGaugeAlpha_inverse_pullback f hf z)

#print axioms rawActualRadianInversion
#print axioms rawActualRadianClockDerivative
#print axioms rawActualGaugeMinusSign

end CannasHarness.Chapter25ActualHopfNativeGaugeConnectionRaw
