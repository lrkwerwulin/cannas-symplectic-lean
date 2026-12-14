import CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimalRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawActualHopfGaugeInverseAffineClock (X : HopfS2 → ℝ) (hX : ContMDiff IB IR ∞ X)
    (t : ℝ) (z : HopfS3) (v : TangentSpace IT z) :
    actualHopfConnection ((actualHopfGaugeAtTime X hX t).symm z)
      (mfderiv IT IT (actualHopfGaugeAtTime X hX t).symm z v) =
    actualHopfConnection z v -
      ((· * ·) : ℝ → ℝ → ℝ) t
        (mfderiv IB IR X (actualHopfRound z) (mfderiv IT IB actualHopfRound z v)) :=
  actualHopfGaugeAtTime_alpha_inverse X hX t z v

theorem rawActualHopfGaugeInverseSignedClock (X : HopfS2 → ℝ) (hX : ContMDiff IB IR ∞ X)
    (t : ℝ) (z : HopfS3) (v : TangentSpace IT z) :
    HasDerivAt (fun s : ℝ => actualHopfConnection ((actualHopfGaugeAtTime X hX s).symm z)
      (mfderiv IT IT (actualHopfGaugeAtTime X hX s).symm z v))
      (-(mfderiv IB IR X (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) : ℝ)) t :=
  actualHopfGaugeAtTime_infinitesimal_alpha X hX t z v

#print axioms rawActualHopfGaugeInverseAffineClock
#print axioms rawActualHopfGaugeInverseSignedClock
end CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimalRaw
