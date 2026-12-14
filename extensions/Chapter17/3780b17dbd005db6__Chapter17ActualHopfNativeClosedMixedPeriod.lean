import CannasHarness.Chapter17ActualHopfMixedPeriodStereoCovariance
import CannasHarness.Chapter11ActualS3NativeExteriorOne

/-! The actual clock-loop period gives a genuine smooth closed section
of the cotangent bundle on the same native round S³. Closure and
gluing are distinct: signed endpoints give the former in coordinates;
the full stereographic-switch derivative gives the latter. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 90000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates
open Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

structure HopfClockClosedActualData (Ω : HopfProductNativeBilinearField) : Prop where
  north_smooth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign)
  south_smooth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign)
  north_signed_closed : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign)
  south_signed_closed : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)

theorem hopfActualMixedPeriod_chart_exterior_zero (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1)
    (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hC : HopfClockSignedClosed (hopfClockPullback Ω s hs)) (x : X3) :
    actualCoordinateExterior (hopfMixedPeriod (hopfClockPullback Ω s hs)) x = 0 := by
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actual_coordinate_exterior_on_slots
    ((hopfMixedPeriod_contDiff hF).differentiable (by simp) x)]
  exact hopfActualMixedPeriod_closed_in_each_stereo Ω s hs hF hC x (u 0) (u 1)

private theorem hopfClockCovariance_at_common_sphere_point
    (Ω : HopfProductNativeBilinearField) (H : HopfClockClosedActualData Ω)
    (p : S3) (hN : p ∈ actualNorth.source) (hS : p ∈ actualSouth.source) :
    hopfMixedPeriod (hopfClockPullback Ω 1 actualNorthSign) (actualNorth p) =
      (hopfMixedPeriod (hopfClockPullback Ω (-1) actualSouthSign) (actualSouth p)).comp
        (fderiv ℝ (actualStereoSwitch 1 actualNorthSign actualSouthSign : X3 → X3)
          (actualNorth p)) := by
  let x := actualNorth p
  have hxsrc : x ∈ (actualStereoSwitch 1 actualNorthSign actualSouthSign).source := by
    change x ∈ (actualNorth.symm.trans actualSouth).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨actualNorth.map_source hN,?_⟩
    change actualNorth.symm x ∈ actualSouth.source
    rw [show actualNorth.symm x = p from actualNorth.left_inv hN]
    exact hS
  have hx : x ≠ 0 := by
    change x ∈ ((actualStereo 1 actualNorthSign).symm.trans
      (actualStereo (-1) actualSouthSign)).source at hxsrc
    rw [actual_stereo_transition_source 1 actualNorthSign actualSouthSign] at hxsrc
    exact hxsrc
  have hy : actualStereoSwitch 1 actualNorthSign actualSouthSign x = actualSouth p := by
    change actualSouth (actualNorth.symm x) = actualSouth p
    rw [show actualNorth.symm x = p from actualNorth.left_inv hN]
  have he := hopfActualMixedPeriod_stereo_covariance Ω 1 actualNorthSign actualSouthSign
    H.north_smooth H.south_smooth hx
  rwa [hy] at he

/-- A true two-chart compatible pair of closed covector fields. No
selection of primitives or arbitrary chart-compatible family is assumed. -/
def hopfActualMixedPeriodClosedChartPair (Ω : HopfProductNativeBilinearField)
    (H : HopfClockClosedActualData Ω) :
    ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign
      (0 : X3 → AltTwo) (0 : X3 → AltTwo) where
  first := hopfMixedPeriod (hopfClockPullback Ω 1 actualNorthSign)
  second := hopfMixedPeriod (hopfClockPullback Ω (-1) actualSouthSign)
  first_smooth := hopfMixedPeriod_contDiff H.north_smooth
  second_smooth := hopfMixedPeriod_contDiff H.south_smooth
  first_exterior := hopfActualMixedPeriod_chart_exterior_zero Ω 1 actualNorthSign
    H.north_smooth H.north_signed_closed
  second_exterior := hopfActualMixedPeriod_chart_exterior_zero Ω (-1) actualSouthSign
    H.south_smooth H.south_signed_closed
  same_sphere_overlap := hopfClockCovariance_at_common_sphere_point Ω H

/-- Global native smooth cotangent section on the same actual sphere. -/
def hopfActualMixedPeriodNativeOneForm (Ω : HopfProductNativeBilinearField)
    (H : HopfClockClosedActualData Ω) : ActualS3SmoothNativeOneForm :=
  ⟨actualS3NativeCovectorOfPair (hopfActualMixedPeriodClosedChartPair Ω H),
    actual_s3_native_covector_of_pair_is_smooth (hopfActualMixedPeriodClosedChartPair Ω H)⟩

theorem hopfActualMixedPeriodNativeOneForm_chart (Ω : HopfProductNativeBilinearField)
    (H : HopfClockClosedActualData Ω) (s : ℝ) (hs : s^2=1) :
    actualS3NativeCovectorPullback (hopfActualMixedPeriodNativeOneForm Ω H).1 s hs =
      hopfMixedPeriod (hopfClockPullback Ω s hs) := by
  let Q := hopfActualMixedPeriodClosedChartPair Ω H
  rcases sq_eq_one_iff.mp hs with h|h
  · subst s
    exact actual_s3_native_covector_whole_stereo_pullback_recovers 1 actualNorthSign
      (actual_s3_native_covector_pair_matches_north Q)
  · subst s
    exact actual_s3_native_covector_whole_stereo_pullback_recovers (-1) actualSouthSign
      (actual_s3_native_covector_pair_matches_south Q)

theorem hopfActualMixedPeriodNativeOneForm_d_eq_zero (Ω : HopfProductNativeBilinearField)
    (H : HopfClockClosedActualData Ω) :
    actualS3NativeExteriorOne (hopfActualMixedPeriodNativeOneForm Ω H) = 0 := by
  let A := hopfActualMixedPeriodNativeOneForm Ω H
  have hz (s : ℝ) (hs : s^2=1) :
      actualNativeAltStereoPullback (0 : ActualNativeAlternatingField 2) s hs = 0 := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro u
    rfl
  refine (actual_s3_native_exterior_one_uniquely_characterized A 0 ?_ ?_).symm
  · rw [hz,actualS3NativeOneExteriorChart,hopfActualMixedPeriodNativeOneForm_chart Ω H]
    exact funext fun x => (hopfActualMixedPeriod_chart_exterior_zero Ω 1 actualNorthSign
      H.north_smooth H.north_signed_closed x).symm
  · rw [hz,actualS3NativeOneExteriorChart,hopfActualMixedPeriodNativeOneForm_chart Ω H]
    exact funext fun x => (hopfActualMixedPeriod_chart_exterior_zero Ω (-1) actualSouthSign
      H.south_smooth H.south_signed_closed x).symm

#print axioms hopfActualMixedPeriod_chart_exterior_zero
#print axioms hopfActualMixedPeriodClosedChartPair
#print axioms hopfActualMixedPeriodNativeOneForm
#print axioms hopfActualMixedPeriodNativeOneForm_chart
#print axioms hopfActualMixedPeriodNativeOneForm_d_eq_zero
end CannasHarness.Ch17ActualHopf

