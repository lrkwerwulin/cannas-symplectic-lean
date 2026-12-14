import CannasHarness.Chapter11ActualS3NativeAlternatingRecovery

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4100000

noncomputable section
namespace ActualCannasCh11P65NativeAlternatingRecoveryRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open scoped Manifold

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace

local notation "I₃" => 𝓘(ℝ, X)

theorem actual_old_two_form_data_recovers_unique_native_tangent_field
    (ΩN ΩS : X → X [⋀^Fin 2]→L[ℝ] ℝ)
    (h : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS) :
    ∃! α : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ,
      actualNativeAltStereoPullback α 1 actualNorthSign = ΩN ∧
        actualNativeAltStereoPullback α (-1) actualSouthSign = ΩS :=
  actual_native_alt_field_unique_from_agreeing_stereo_data h

theorem actual_native_tangent_two_form_naturally_gives_old_data
    (α : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ) :
    actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign
      (actualNativeAltStereoPullback α 1 actualNorthSign)
      (actualNativeAltStereoPullback α (-1) actualSouthSign) :=
  actual_native_alt_pullbacks_always_agree_across_true_sphere α

#print axioms actual_old_two_form_data_recovers_unique_native_tangent_field
#print axioms actual_native_tangent_two_form_naturally_gives_old_data
end ActualCannasCh11P65NativeAlternatingRecoveryRAW
