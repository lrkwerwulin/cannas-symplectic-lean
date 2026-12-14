import CannasHarness.Chapter11ActualS3NativeScalarDSquared

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

noncomputable section
namespace ActualCannasCh11P65NativeScalarDSquaredRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Bundle
open scoped Manifold ContDiff

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_manifold_derivative_of_smooth_scalar_is_smooth_and_has_zero_exterior
    (f : S3 → ℝ) (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) :
    ∃ hd : ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞
        (fun p : S3 => (⟨p,(NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap.comp
          (mfderiv I₃ (𝓘(ℝ, ℝ)) f p)⟩ : Bundle.TotalSpace Cov
            (fun q : S3 => TangentSpace I₃ q →L[ℝ] (Bundle.Trivial S3 ℝ) q))),
      actualS3NativeExteriorOne
          ⟨fun p => (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap.comp
            (mfderiv I₃ (𝓘(ℝ, ℝ)) f p),hd⟩ = 0 :=
  ⟨actual_s3_native_real_differential_is_genuinely_smooth hf,actual_s3_d_squared_on_smooth_native_real_functions hf⟩

#print axioms actual_manifold_derivative_of_smooth_scalar_is_smooth_and_has_zero_exterior
end ActualCannasCh11P65NativeScalarDSquaredRAW
