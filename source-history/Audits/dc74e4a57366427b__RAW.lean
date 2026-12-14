import CannasHarness.Chapter17ActualHopfSignedClockStereo
import CannasHarness.Chapter17ActualHopfNativeClockZeroSlice

/-! Actual variable clock overlap and literal pullback to the same standard S³. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open scoped ContDiff Manifold

namespace RawHopfClockStereoAndZero
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates (actualStereoSwitch)
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

theorem signed_arbitrary_clock_in_the_true_stereo_transition
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht)) (t a : ℝ) (x v : X3) (hx : x ≠ 0) :
    hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) v =
      hopfSignedClockPrimitiveSpatialCovector (hopfClockPullback Ω (-s) ht)
        (t,actualStereoSwitch s hs ht x)
        (fderiv ℝ (hopfClockStereoSwitch s hs ht) (t,x) (a,v)) := by
  have h := congrArg (fun B : HopfClockPlane →L[ℝ] ℝ => B (a,v))
    (hopfActualSignedClockPrimitive_covariant_on_full_overlap Ω s hs ht hN hS (p:=(t,x)) hx)
  simpa only [hopfSignedClockPrimitiveSpatialCovector_slots,ContinuousLinearMap.comp_apply,
    hopfClockStereoSwitch] using h

theorem exact_chart_eta_zero_has_native_slots
    (Ω : HopfProductNativeBilinearField) (hNorth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hSouth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω) (s : ℝ) (hs : s^2=1) (x u v : X3) :
    actualNativeAltStereoPullback (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hk).1 s hs x ![u,v] =
      Ω (hopfClockSheet s hs (0,x))
        (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) (0,x) (0,u))
        (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) (0,x) (0,v)) := by
  rw [hopfActualClockZeroNativeTwoForm_chart Ω hNorth hSouth hk s hs,
    hopfClockZeroSpatialAlt_slots (hopfClockPullback_skew Ω hk s hs),
    hopfClockPullback_slots]

theorem zero_slice_is_literal_native_pullback_and_closed
    (Ω : HopfProductNativeBilinearField) (hNorth : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hSouth : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω)
    (hcNorth : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcSouth : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign))
    (p : S3) (w : Fin 2 → ActualS3Tangent p) :
    (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hk).1 p w =
      Ω (((0 : ℝ) : HopfUnitCircle),p)
        (mfderiv (𝓘(ℝ,X3)) hopfRealProductModel
          (fun q : S3 => (((0 : ℝ) : HopfUnitCircle),q)) p (w 0))
        (mfderiv (𝓘(ℝ,X3)) hopfRealProductModel
          (fun q : S3 => (((0 : ℝ) : HopfUnitCircle),q)) p (w 1)) ∧
      actualS3NativeExteriorTwo (hopfActualClockZeroNativeTwoForm Ω hNorth hSouth hk) = 0 :=
  ⟨hopfActualClockZeroNativeTwoForm_literal_pullback Ω hNorth hSouth hk p w,
    hopfActualClockZeroNativeTwoForm_closed Ω hNorth hSouth hk hcNorth hcSouth⟩

#print axioms signed_arbitrary_clock_in_the_true_stereo_transition
#print axioms exact_chart_eta_zero_has_native_slots
#print axioms zero_slice_is_literal_native_pullback_and_closed
end RawHopfClockStereoAndZero
