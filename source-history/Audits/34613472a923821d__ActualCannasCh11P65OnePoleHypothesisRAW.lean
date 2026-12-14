import CannasHarness.Chapter11ActualS3OnePoleHypothesis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000

noncomputable section
namespace ActualCannasCh11P65OnePoleHypothesisRAW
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

theorem actual_south_is_closed_even_with_only_C1_at_the_pole
    (ΩN ΩS : X → AltTwo)
    (hN : ContDiff ℝ ∞ ΩN)
    (hcN : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ΩN x) = 0)
    (h : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS)
    (h₀ : ContDiffAt ℝ 1 ΩS 0) :
    ∀ y, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ΩS y) = 0 := by
  have hn {y : X} (hy : y ≠ 0) :=
    (actual_closed_first_two_form_forces_second_smooth_closed_off_origin
      1 actualNorthSign actualSouthSign hN hcN h hy).2
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · exact actual_two_form_exterior_at_origin_from_true_puncture h₀ (fun _ hz => hn hz)
  · exact hn hy

theorem actual_only_one_pole_regularity_gives_a_native_smooth_cotangent_section
    (ΩN ΩS : X → AltTwo)
    (hN : ContDiff ℝ ∞ ΩN)
    (hcN : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ ΩN x) = 0)
    (h : actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign ΩN ΩS)
    (h₀ : ContDiffAt ℝ ∞ ΩS 0) :
    ∃ α : ∀ p : S3, (TangentSpace I₃ p) →L[ℝ] (Bundle.Trivial S3 ℝ) p,
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞
        (fun p : S3 => (⟨p,α p⟩ : Bundle.TotalSpace Cov
          (fun q : S3 => (TangentSpace I₃ q) →L[ℝ] (Bundle.Trivial S3 ℝ) q))) ∧
      (∀ x, actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign) x = ΩN x) ∧
      (∀ y, actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign) y = ΩS y) :=
  actual_s3_one_pole_data_has_smooth_native_covector hN hcN h h₀

#print axioms actual_south_is_closed_even_with_only_C1_at_the_pole
#print axioms actual_only_one_pole_regularity_gives_a_native_smooth_cotangent_section
end ActualCannasCh11P65OnePoleHypothesisRAW
