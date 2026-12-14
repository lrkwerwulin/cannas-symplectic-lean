import CannasHarness.Chapter25ActualHopfNativeGaugeTwoProfiles
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeGaugeTwoProfilesRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal
open CannasHarness.Chapter25ActualHopfNativeGaugeTwoProfiles
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawActualHopfGaugeTwoTimesCommute (X Y : HopfS2 → ℝ)
    (hX : ContMDiff IB IR ∞ X) (hY : ContMDiff IB IR ∞ Y) (s t : ℝ) (z : HopfS3) :
    actualHopfGaugeAtTime X hX s (actualHopfGaugeAtTime Y hY t z) =
      actualHopfGaugeAtTime Y hY t (actualHopfGaugeAtTime X hX s z) :=
  actualHopfGaugeAtTime_commute X Y hX hY s t z

theorem rawActualHopfGaugeVerticalManifoldBracket (X Y : HopfS2 → ℝ)
    (hX : ContMDiff IB IR ∞ X) (hY : ContMDiff IB IR ∞ Y) (z : HopfS3) :
    VectorField.mlieBracket IT
      (fun p : HopfS3 => ((· • ·) : ℝ → X3 → X3) (X (actualHopfRound p))
        (actualHopfVerticalGenerator p))
      (fun p : HopfS3 => ((· • ·) : ℝ → X3 → X3) (Y (actualHopfRound p))
        (actualHopfVerticalGenerator p)) z = 0 :=
  actualHopfGaugeProfileField_bracket_zero X Y hX hY z

#print axioms rawActualHopfGaugeTwoTimesCommute
#print axioms rawActualHopfGaugeVerticalManifoldBracket
end CannasHarness.Chapter25ActualHopfNativeGaugeTwoProfilesRaw
