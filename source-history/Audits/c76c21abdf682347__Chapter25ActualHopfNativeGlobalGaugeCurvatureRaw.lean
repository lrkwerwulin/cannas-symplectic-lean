import CannasHarness.Chapter25ActualHopfNativeGlobalGaugeCurvature
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeGlobalGaugeCurvature.Raw
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeRadianLieGroup
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeOnAnyConnection
open CannasHarness.Chapter25ActualHopfNativeEveryGlobalCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem literal_invariance_of_glued_curvature (A : (z : HopfS3) → TangentSpace IT z →L[ℝ] ℝ)
    (hA : HopfActualNativeSmoothConnection A)
    (f : HopfS2 → RadianGroup) (hf : ContMDiff IB IR ∞ f)
    (b : HopfS2) (u v : TangentSpace IB b) :
    let F : HopfS3 → HopfS3 := (actualHopfGaugeDiffeomorph f hf).symm
    actualHopfAnyGlobalBaseCurvature (fun z => (A (F z)).comp (mfderiv IT IT F z)) b u v =
      actualHopfAnyGlobalBaseCurvature A b u v :=
  congrArg (fun K : ActualHopfBaseTwoCovector => K b u v)
    (actualHopfAnyGlobalBaseCurvature_gauge_invariant A hA f hf)

#print axioms literal_invariance_of_glued_curvature
end CannasHarness.Chapter25ActualHopfNativeGlobalGaugeCurvature.Raw
