import CannasHarness.Chapter11ActualS3NativeStereoTangentChain

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000

noncomputable section
namespace ActualCannasCh11P65NativeStereoTangentRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open scoped Manifold ContDiff

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

local notation "I₃" => 𝓘(ℝ, X)

theorem actual_north_to_south_tangent_transition
    (p : S3) (hN : p ∈ actualNorth.source) (hS : p ∈ actualSouth.source) :
    fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) =
      (mfderiv I₃ I₃ (actualSouth : S3 → X) p).comp
        (mfderiv I₃ I₃ (actualNorth.symm : X → S3) (actualNorth p)) :=
  actual_stereo_overlap_native_mfderiv_chain 1 actualNorthSign actualSouthSign p hN hS

theorem actual_north_south_chart_tangent_vector_is_one_vector
    (p : S3) (hN : p ∈ actualNorth.source) (hS : p ∈ actualSouth.source)
    (v : TangentSpace I₃ p) :
    fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p)
        (actualStereoNativeTangentChart 1 actualNorthSign p hN v) =
      actualStereoNativeTangentChart (-1) actualSouthSign p hS v :=
  actual_stereo_transition_intertwines_one_native_tangent 1 actualNorthSign actualSouthSign p hN hS v

#print axioms actual_north_to_south_tangent_transition
#print axioms actual_north_south_chart_tangent_vector_is_one_vector
end ActualCannasCh11P65NativeStereoTangentRAW
