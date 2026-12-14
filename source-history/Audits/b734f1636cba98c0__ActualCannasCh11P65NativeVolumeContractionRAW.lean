import CannasHarness.Chapter11ActualS3NativeVolumeContraction

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P65NativeVolumeContractionRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open CannasHarness.Smooth.Ch11OriginalVolumeContraction
open scoped Manifold ContDiff BigOperators

local instance ch11NativeVolumeContractionRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeVolumeContractionRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_native_s3_contracted_top_form_exterior_has_original_signed_divergence
    (γ : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 3]→L[ℝ] ℝ)
    (V : ∀ p : S3, TangentSpace I₃ p)
    (hγ : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualNativeAltStereoPullback γ s hs))
    (hV : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeVectorInTrueStereo V s hs))
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualNativeAltStereoPullback
      (actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV)) s hs x coordinateBasis3 =
      ∑ i : Fin 3, (fderiv ℝ
        (fun y => actualNativeAltStereoPullback γ s hs y coordinateBasis3 • actualS3NativeVectorInTrueStereo V s hs y)
        x (coordinateBasis3 i)) i := by
  rw [actual_s3_native_exterior_contraction_is_true_weighted_divergence hγ hV s hs x]
  simp only [ContinuousAlternatingMap.smul_apply, actual_standard3_volume_on_coordinate_basis,
    smul_eq_mul, mul_one, actualWeightedDivergence3, actualS3NativeVolumeCoefficient]

#print axioms actual_native_s3_contracted_top_form_exterior_has_original_signed_divergence
end ActualCannasCh11P65NativeVolumeContractionRAW
