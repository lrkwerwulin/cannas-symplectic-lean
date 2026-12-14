import CannasHarness.Chapter11ActualS3SmoothSkewHom

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

noncomputable section
namespace ActualCannasCh11P65SmoothSkewHomRAW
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

theorem true_smooth_atlas_two_forms_have_unique_smooth_native_bilinear_realization
    (ΩN ΩS : X → X [⋀^Fin 2]→L[ℝ] ℝ)
    (hN : ContDiff ℝ ∞ ΩN) (hS : ContDiff ℝ ∞ ΩS)
    (h : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ∃! η : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ,
      actualNativeAltStereoPullback η 1 actualNorthSign = ΩN ∧
      actualNativeAltStereoPullback η (-1) actualSouthSign = ΩS ∧
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, X →L[ℝ] X →L[ℝ] ℝ))) ∞
        (fun p : S3 => (⟨p,actualNativeCurriedAlternatingTwo η p⟩ :
          Bundle.TotalSpace (X →L[ℝ] X →L[ℝ] ℝ)
            (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q))) :=
  actual_s3_smooth_compatible_two_forms_give_unique_native_skew_hom hN hS h

theorem actual_native_evaluations_are_original_alternating_and_skew
    (η : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ)
    (p : S3) (u v : TangentSpace I₃ p) :
    actualNativeCurriedAlternatingTwo η p u v = η p ![u,v] ∧
      actualNativeCurriedAlternatingTwo η p u v = -actualNativeCurriedAlternatingTwo η p v u :=
  ⟨actual_native_curried_alternating_two_evaluates_true_field η p u v,
    actual_native_curried_alternating_two_is_fiberwise_skew η p u v⟩

theorem actual_closed_skew_model_and_its_real_projection :
    IsClosed (LinearMap.ker actualStereoSkewConstraint.toLinearMap : Set (X →L[ℝ] X →L[ℝ] ℝ)) ∧
    (∀ B : X →L[ℝ] X →L[ℝ] ℝ, actualStereoSkewConstraint (actualStereoSkewProjection B) = 0) ∧
    (∀ B : X →L[ℝ] X →L[ℝ] ℝ, actualStereoSkewConstraint B = 0 → actualStereoSkewProjection B = B) :=
  ⟨actual_stereo_skew_subspace_closed,actual_stereo_skew_projection_has_image_in_kernel,
    actual_stereo_skew_projection_fixes_kernel⟩

#print axioms true_smooth_atlas_two_forms_have_unique_smooth_native_bilinear_realization
#print axioms actual_native_evaluations_are_original_alternating_and_skew
#print axioms actual_closed_skew_model_and_its_real_projection
end ActualCannasCh11P65SmoothSkewHomRAW
