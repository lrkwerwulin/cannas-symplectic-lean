import CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature.Raw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

theorem literal_native_clock_curvature_every_A
    (A : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : HopfActualNativeSmoothConnection A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    let Z : ℂ × ℝ → HopfS3 := fun q => ((actualHopfCapClockChart i a).symm q).val
    let F : HopfS3 → HopfS3 := (actualHopfGaugeDiffeomorph f hf).symm
    let C := fun q s => A (Z q) (mfderiv IBR IT Z q s)
    let D := fun q s => A (F (Z q)) (mfderiv IT IT F (Z q) (mfderiv IBR IT Z q s))
    fderiv ℝ (fun q => D q v) p u - fderiv ℝ (fun q => D q u) p v =
      fderiv ℝ (fun q => C q v) p u - fderiv ℝ (fun q => C q u) p v :=
  actualHopfAnyGaugeClockExterior_invariant A hA f hf i a p u v

#print axioms literal_native_clock_curvature_every_A
end CannasHarness.Chapter25ActualHopfNativeEveryGaugeCurvature.Raw
