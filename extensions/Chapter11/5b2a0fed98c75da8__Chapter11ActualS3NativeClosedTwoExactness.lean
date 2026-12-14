import CannasHarness.Chapter11ActualS3NativeExteriorTwo

/-! Exactness in degree two for the actual S³ atlas. The closedness input is
the vanishing of the genuine dependent exterior three-form, not chart data
supplied separately. The primitive is a genuine smooth cotangent section.
Its literal signed exteriors on the two true charts descend to the very same
native alternating two-form. No separately defined intrinsic degree-one
operator or de Rham quotient is imported or identified. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Bundle
open scoped Manifold ContDiff

local instance ch11NativeClosedTwoExactness_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeClosedTwoExactness_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_s3_zero_native_alt_true_stereo_pullback (k : ℕ) (s : ℝ) (hs : s^2 = 1) :
    actualNativeAltStereoPullback (0 : ActualNativeAlternatingField k) s hs = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  rfl

theorem actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure
    (η : ActualS3SmoothNativeTwoForm) :
    actualS3NativeExteriorTwo η = 0 ↔
      ∀ (s : ℝ) (hs : s^2 = 1) (x : X),
        actualCoordinateExteriorTwo (actualNativeAltStereoPullback η.1 s hs) x = 0 := by
  constructor
  · intro h s hs x
    have he := actual_s3_native_exterior_two_recovers_any_true_chart η s hs
    rw [h, actual_s3_zero_native_alt_true_stereo_pullback] at he
    exact (congrFun he x).symm
  · intro h
    refine (actual_s3_native_exterior_two_uniquely_characterized η 0 ?_ ?_).symm
    · rw [actual_s3_zero_native_alt_true_stereo_pullback]
      exact funext fun x => (h 1 actualNorthSign x).symm
    · rw [actual_s3_zero_native_alt_true_stereo_pullback]
      exact funext fun x => (h (-1) actualSouthSign x).symm

theorem actual_s3_native_closed_two_has_closed_true_chart_data
    (η : ActualS3SmoothNativeTwoForm) (hη : actualS3NativeExteriorTwo η = 0) :
    ActualSmoothClosedTwoChartData 1 actualNorthSign actualSouthSign
      (actualNativeAltStereoPullback η.1 1 actualNorthSign)
      (actualNativeAltStereoPullback η.1 (-1) actualSouthSign) := by
  have hh := (actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure η).1 hη
  exact ⟨actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback η.2 1 actualNorthSign,
    actual_s3_native_smooth_alt_two_has_smooth_literal_atlas_pullback η.2 (-1) actualSouthSign,
    hh 1 actualNorthSign, hh (-1) actualSouthSign,
    actual_native_alt_pullbacks_always_agree_across_true_sphere η.1⟩

theorem actual_s3_native_closed_two_iff_true_native_primitive
    (η : ActualS3SmoothNativeTwoForm) :
    actualS3NativeExteriorTwo η = 0 ↔
      ∃ α : NativeCotangentField,
        ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞
          (actualS3NativeCovectorSection α) ∧
        (∀ (s : ℝ) (hs : s^2 = 1),
          ContDiff ℝ ∞ (actualS3NativeCovectorPullback α s hs) ∧
          actualCoordinateExterior (actualS3NativeCovectorPullback α s hs) =
            actualNativeAltStereoPullback η.1 s hs) ∧
        η.1 = actualNativeAltFieldFromCharts
          (actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign))
          (actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign)) := by
  constructor
  · intro hη
    let ΩN := actualNativeAltStereoPullback η.1 1 actualNorthSign
    let ΩS := actualNativeAltStereoPullback η.1 (-1) actualSouthSign
    have hΩ : ActualSmoothClosedTwoChartData 1 actualNorthSign actualSouthSign ΩN ΩS :=
      actual_s3_native_closed_two_has_closed_true_chart_data η hη
    let P := actual_closed_s3_two_chart_primitive_no_auxiliary_inputs 1 actualNorthSign actualSouthSign hΩ
    let α := actualS3NativeCovectorOfPair P
    have hn : actualS3NativeCovectorPullback α 1 actualNorthSign = P.first :=
      actual_s3_native_covector_whole_stereo_pullback_recovers 1 actualNorthSign
        (actual_s3_native_covector_pair_matches_north P)
    have hs : actualS3NativeCovectorPullback α (-1) actualSouthSign = P.second :=
      actual_s3_native_covector_whole_stereo_pullback_recovers (-1) actualSouthSign
        (actual_s3_native_covector_pair_matches_south P)
    have heN : actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign) = ΩN := by
      rw [hn]
      exact funext P.first_exterior
    have heS : actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign) = ΩS := by
      rw [hs]
      exact funext P.second_exterior
    have hA : ActualStereoAlternatingAgreement ΩN ΩS := hΩ.true_overlap
    refine ⟨α, actual_s3_native_covector_of_pair_is_smooth P, ?_, ?_⟩
    · intro s hsign
      rcases sq_eq_one_iff.mp hsign with hh | hh
      · subst s
        exact ⟨hn.symm ▸ P.first_smooth, heN⟩
      · subst s
        exact ⟨hs.symm ▸ P.second_smooth, heS⟩
    · rw [heN, heS]
      obtain ⟨β, _, huniq⟩ := actual_native_alt_field_unique_from_agreeing_stereo_data hA
      let A := actualNativeAltFieldFromCharts ΩN ΩS
      have haN : actualNativeAltStereoPullback A 1 actualNorthSign = ΩN :=
        actual_native_alt_pullback_recovers_matched_chart A 1 actualNorthSign ΩN
          (actual_native_alt_field_matches_north ΩN ΩS)
      have haS : actualNativeAltStereoPullback A (-1) actualSouthSign = ΩS :=
        actual_native_alt_pullback_recovers_matched_chart A (-1) actualSouthSign ΩS
          (actual_native_alt_field_matches_south hA)
      exact (huniq η.1 ⟨rfl, rfl⟩).trans (huniq A ⟨haN, haS⟩).symm
  · rintro ⟨α, _, h, _⟩
    apply (actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure η).2
    intro s hs x
    rw [← (h s hs).2]
    exact actual_coordinate_exterior_one_is_closed (h s hs).1 x

theorem actual_s3_native_closed_two_has_signed_smooth_primitive
    (η : ActualS3SmoothNativeTwoForm) (hη : actualS3NativeExteriorTwo η = 0) :
    ∃ α : NativeCotangentField,
      ContMDiff I₃ (ModelWithCorners.prod I₃ (𝓘(ℝ, Cov))) ∞ (actualS3NativeCovectorSection α) ∧
      η.1 = actualNativeAltFieldFromCharts
        (actualCoordinateExterior (actualS3NativeCovectorPullback α 1 actualNorthSign))
        (actualCoordinateExterior (actualS3NativeCovectorPullback α (-1) actualSouthSign)) ∧
      ∀ (s : ℝ) (hs : s^2 = 1) (x : X) (u : Fin 2 → X),
        actualNativeAltStereoPullback η.1 s hs x u =
          fderiv ℝ (actualS3NativeCovectorPullback α s hs) x (u 0) (u 1) -
          fderiv ℝ (actualS3NativeCovectorPullback α s hs) x (u 1) (u 0) := by
  obtain ⟨α, hα, hcharts, hsame⟩ := (actual_s3_native_closed_two_iff_true_native_primitive η).1 hη
  refine ⟨α, hα, hsame, ?_⟩
  intro s hs x u
  rw [← (hcharts s hs).2]
  exact actual_coordinate_exterior_on_slots ((hcharts s hs).1.differentiable (by simp) x) u

#print axioms actual_s3_zero_native_alt_true_stereo_pullback
#print axioms actual_s3_native_exterior_two_vanishes_iff_actual_chart_closure
#print axioms actual_s3_native_closed_two_has_closed_true_chart_data
#print axioms actual_s3_native_closed_two_iff_true_native_primitive
#print axioms actual_s3_native_closed_two_has_signed_smooth_primitive
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
