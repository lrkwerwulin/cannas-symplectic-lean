import CannasHarness.Chapter11ActualS3NativeExteriorOne

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

noncomputable section
namespace ActualCannasCh11P65NativeExteriorOneRAW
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

theorem arbitrary_native_smooth_covector_yields_unique_literal_exterior
    (α : ∀ p : S3, TangentSpace I₃ p →L[ℝ] (Bundle.Trivial S3 ℝ) p)
    (hα : ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞
      (fun p : S3 => (⟨p,α p⟩ : Bundle.TotalSpace Cov
        (fun q : S3 => TangentSpace I₃ q →L[ℝ] (Bundle.Trivial S3 ℝ) q)))) :
    ∃! B : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ s : ℝ, ∀ hs : s^2 = 1, ∀ x : X,
        actualNativeAltStereoPullback B s hs x =
          ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (covToActualOne ∘ actualS3NativeCovectorPullback α s hs) x)) := by
  let A : ActualS3SmoothNativeOneForm := ⟨α,hα⟩
  refine ⟨actualS3NativeExteriorOne A,?_,?_⟩
  · intro s hs x
    exact congrFun (actual_s3_native_exterior_one_in_any_true_stereo_chart A s hs) x
  · intro B hB
    exact actual_s3_native_exterior_one_uniquely_characterized A B
      (funext (hB 1 actualNorthSign)) (funext (hB (-1) actualSouthSign))

theorem literal_exterior_data_of_any_smooth_native_one_form_is_chartwise_closed
    (A : ActualS3SmoothNativeOneForm) :
    (∀ x : X, ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (actualNativeAltStereoPullback (actualS3NativeExteriorOne A) 1 actualNorthSign) x) = 0) ∧
    (∀ x : X, ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (actualNativeAltStereoPullback (actualS3NativeExteriorOne A) (-1) actualSouthSign) x) = 0) := by
  have h := actual_s3_native_exterior_one_recovers_true_two_charts A
  rw [h.1,h.2]
  exact ⟨(actual_s3_native_exterior_two_charts_are_smooth_closed A).first_closed,
    (actual_s3_native_exterior_two_charts_are_smooth_closed A).second_closed⟩

#print axioms arbitrary_native_smooth_covector_yields_unique_literal_exterior
#print axioms literal_exterior_data_of_any_smooth_native_one_form_is_chartwise_closed
end ActualCannasCh11P65NativeExteriorOneRAW
