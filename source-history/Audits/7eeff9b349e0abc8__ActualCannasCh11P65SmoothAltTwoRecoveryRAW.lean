import CannasHarness.Chapter11ActualS3NativeSmoothAltTwoRecovery

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

noncomputable section
namespace ActualCannasCh11P65SmoothAltTwoRecoveryRAW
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

theorem real_native_curried_smoothness_recovers_every_true_alt_two_stereo_chart
    (η : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, X →L[ℝ] X →L[ℝ] ℝ))) ∞
        (fun p : S3 => (⟨p,actualNativeCurriedAlternatingTwo η p⟩ :
          Bundle.TotalSpace (X →L[ℝ] X →L[ℝ] ℝ)
            (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q)))) :
    ∀ s : ℝ, ∀ hs : s^2 = 1, ContDiff ℝ ∞ (actualNativeAltStereoPullback η s hs) :=
  fun s hs => actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback h s hs

theorem real_closed_skew_model_reconstruction_is_lossless
    (B : X →L[ℝ] X →L[ℝ] ℝ)
    (hB : actualStereoSkewConstraint B = 0) :
    actualTwoContract (actualStereoBilinearToAltTwo B) = B :=
  actual_stereo_alt_two_model_right_inverse_on_closed_skew B hB

#print axioms real_native_curried_smoothness_recovers_every_true_alt_two_stereo_chart
#print axioms real_closed_skew_model_reconstruction_is_lossless
end ActualCannasCh11P65SmoothAltTwoRecoveryRAW
