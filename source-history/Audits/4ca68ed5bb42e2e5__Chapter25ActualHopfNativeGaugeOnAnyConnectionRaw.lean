import CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection.Raw
open Bundle
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem literal_gauge_A_inverse (A : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : ∀ z, A z (actualHopfVerticalGenerator z) = 1)
    (hI : ∀ (g : RadianGroup) (z : HopfS3) (v : TangentSpace IT z),
      A (rotate g z) (mfderiv IT IT (rotate g) z v) = A z v)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (z : HopfS3) (v : TangentSpace IT z) :
    A ((actualHopfGaugeDiffeomorph f hf).symm z)
      (mfderiv IT IT (actualHopfGaugeDiffeomorph f hf).symm z v) =
    A z v - actualHopfGaugeBaseAngular f (actualHopfRound z) (mfderiv IT IB actualHopfRound z v) :=
  DFunLike.congr_fun (actualHopfAnyConnectionGauge_inverse_formula A hA hI f hf z) v

#print axioms literal_gauge_A_inverse
end CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection.Raw
