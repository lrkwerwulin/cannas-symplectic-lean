import CannasHarness.Chapter11ActualS3NativeExteriorTwo

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

noncomputable section
namespace ActualCannasCh11P65NativeExteriorTwoRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3RadialTwo
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Bundle
open scoped Manifold ContDiff

local instance ch11NativeExteriorTwoRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeExteriorTwoRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_smooth_native_two_form_has_unique_intrinsic_signed_exterior_three
    (η : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, X →L[ℝ] X →L[ℝ] ℝ))) ∞
        (fun p : S3 => (⟨p,actualNativeCurriedAlternatingTwo η p⟩ :
          Bundle.TotalSpace (X →L[ℝ] X →L[ℝ] ℝ)
            (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q)))) :
    ∃! T : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 3]→L[ℝ] ℝ,
      (∀ s : ℝ, ∀ hs : s^2 = 1, ∀ x : X,
        actualNativeAltStereoPullback T s hs x =
          ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (actualNativeAltStereoPullback η s hs) x)) := by
  let A : ActualS3SmoothNativeTwoForm := ⟨η,hη⟩
  refine ⟨actualS3NativeExteriorTwo A,?_,?_⟩
  · intro s hs x
    exact congrFun (actual_s3_native_exterior_two_recovers_any_true_chart A s hs) x
  · intro T h
    exact actual_s3_native_exterior_two_uniquely_characterized A T
      (funext (h 1 actualNorthSign)) (funext (h (-1) actualSouthSign))

#print axioms actual_smooth_native_two_form_has_unique_intrinsic_signed_exterior_three
end ActualCannasCh11P65NativeExteriorTwoRAW
