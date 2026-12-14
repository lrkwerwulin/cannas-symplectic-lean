import CannasHarness.Chapter11ActualS3SmoothNativeCovector

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

noncomputable section
namespace ActualCannasCh11P65SmoothNativeCovectorRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3RadialTwo
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Bundle
open scoped Manifold ContDiff

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem true_closed_atlas_data_has_a_native_smooth_cotangent_section
    (ΩN ΩS : X → AltTwo)
    (hN : ContDiff ℝ ∞ ΩN) (hS : ContDiff ℝ ∞ ΩS)
    (hcN : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ΩN x) = 0)
    (hcS : ∀ y, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ΩS y) = 0)
    (hcomp : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ∃ α : ∀ p : S3, (TangentSpace I₃ p) →L[ℝ] (Bundle.Trivial S3 ℝ) p,
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞
        (fun p : S3 => (⟨p,α p⟩ : Bundle.TotalSpace Cov
          (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q))) ∧
      (∀ x, actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign) x = ΩN x) ∧
      (∀ y, actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign) y = ΩS y) :=
  actual_s3_closed_two_chart_data_has_smooth_native_covector ⟨hN,hS,hcN,hcS,hcomp⟩

#print axioms true_closed_atlas_data_has_a_native_smooth_cotangent_section
end ActualCannasCh11P65SmoothNativeCovectorRAW
