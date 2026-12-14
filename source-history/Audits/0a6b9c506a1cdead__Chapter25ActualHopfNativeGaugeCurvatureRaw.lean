import CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Chapter25ActualHopfNativeGaugeCurvatureRaw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem rawActualGaugeExteriorOfSameBeta (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q v) p u -
      fderiv ℝ (fun q => actualHopfGaugeClockCoeff f hf i a q u) p v =
    actualHopfBaseCurvature (actualHopfRound ((actualHopfCapClockChart i a).symm p).val)
      (mfderiv IT IB actualHopfRound ((actualHopfCapClockChart i a).symm p).val
        (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p u))
      (mfderiv IT IB actualHopfRound ((actualHopfCapClockChart i a).symm p).val
        (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p v)) :=
  actualHopfGaugeClockExterior_eq_actual_beta f hf i a p u v

theorem rawActualInverseGaugePreservesPulledBeta (f : HopfS2 → RadianGroup)
    (hf : ContMDiff IB IR ∞ f) (z : HopfS3) (u v : TangentSpace IT z) :
    actualHopfGlobalPulledCurvature ((actualHopfGaugeDiffeomorph f hf).symm z)
      (mfderiv IT IT (actualHopfGaugeDiffeomorph f hf).symm z u)
      (mfderiv IT IT (actualHopfGaugeDiffeomorph f hf).symm z v) =
      actualHopfGlobalPulledCurvature z u v :=
  actualHopfGaugeInverse_preserves_actual_beta f hf z u v

#print axioms rawActualGaugeExteriorOfSameBeta
#print axioms rawActualInverseGaugePreservesPulledBeta
end CannasHarness.Chapter25ActualHopfNativeGaugeCurvatureRaw
