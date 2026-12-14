import CannasHarness.Chapter11ActualS3NativeClosedTwoExactness

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P65NativeClosedTwoExactnessRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3RadialTwo
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Bundle
open scoped Manifold ContDiff

local instance ch11NativeClosedTwoExactnessRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeClosedTwoExactnessRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_original_s3_intrinsically_closed_two_form_has_real_smooth_global_primitive
    (η : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, X →L[ℝ] X →L[ℝ] ℝ))) ∞
        (fun p : S3 => (⟨p,actualNativeCurriedAlternatingTwo η p⟩ :
          Bundle.TotalSpace (X →L[ℝ] X →L[ℝ] ℝ)
            (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q))))
    (hd : ∀ p : S3, actualS3NativeExteriorTwo ⟨η,hη⟩ p = 0) :
    ∃ α : ∀ p : S3, (TangentSpace I₃ p) →L[ℝ] (Bundle.Trivial S3 ℝ) p,
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, X →L[ℝ] ℝ))) ∞
        (fun p : S3 => (⟨p,α p⟩ :
          Bundle.TotalSpace (X →L[ℝ] ℝ) (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q))) ∧
      η = actualNativeAltFieldFromCharts
        (actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign))
        (actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign)) ∧
      ∀ (s : ℝ) (hs : s^2 = 1) (x : X) (u : Fin 2 → X),
        actualNativeAltStereoPullback η s hs x u =
          fderiv ℝ (actualS3NativeCovectorPullback α s hs) x (u 0) (u 1) -
          fderiv ℝ (actualS3NativeCovectorPullback α s hs) x (u 1) (u 0) := by
  have hzero : actualS3NativeExteriorTwo ⟨η,hη⟩ = 0 := funext hd
  exact actual_s3_native_closed_two_has_signed_smooth_primitive ⟨η,hη⟩ hzero

#print axioms actual_original_s3_intrinsically_closed_two_form_has_real_smooth_global_primitive
end ActualCannasCh11P65NativeClosedTwoExactnessRAW
