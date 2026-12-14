import CannasHarness.Chapter17ActualHopfNativeClosedMixedPeriod

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open scoped ContDiff Manifold BigOperators
namespace Audit.OriginalCannasHopfNativePeriodGlue
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

theorem rawOriginalClockStereoDerivative (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (t a : ℝ) (x v : X3) (hx : x ≠ 0) :
    fderiv ℝ (hopfClockStereoSwitch s hs ht) (t,x) (a,v) =
      (a,(actualHorizontalSq x)⁻¹ • v -
        ((2 * ∑ i : Fin 3, x i * v i) / (actualHorizontalSq x)^2) • x) := by
  rw [(hopfClockStereoSwitch_hasFDerivAt s hs ht (p:=(t,x)) hx).fderiv,
    hopfClockStereoBlockJet_apply,← (actual_stereo_switch_true_fderiv s hs ht hx).fderiv,
    actual_stereo_switch_explicit_jet s hs ht hx]

theorem rawActualOppositeClockMixedCovariance (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht))
    (x : X3) (hx : x ≠ 0) :
    hopfMixedPeriod (hopfClockPullback Ω s hs) x =
      (hopfMixedPeriod (hopfClockPullback Ω (-s) ht) (actualStereoSwitch s hs ht x)).comp
        (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x) :=
  hopfActualMixedPeriod_stereo_covariance Ω s hs ht hN hS hx

theorem rawActualHopfMixedClockClosedNativeS3 (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hCN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hCS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ B : ActualS3SmoothNativeOneForm,
      actualS3NativeExteriorOne B = 0 ∧
      ∀ (s : ℝ) (hs : s^2=1), actualS3NativeCovectorPullback B.1 s hs =
        hopfMixedPeriod (hopfClockPullback Ω s hs) := by
  let H : HopfClockClosedActualData Ω := ⟨hN,hS,hCN,hCS⟩
  exact ⟨hopfActualMixedPeriodNativeOneForm Ω H, hopfActualMixedPeriodNativeOneForm_d_eq_zero Ω H,
    hopfActualMixedPeriodNativeOneForm_chart Ω H⟩

#print axioms rawOriginalClockStereoDerivative
#print axioms rawActualOppositeClockMixedCovariance
#print axioms rawActualHopfMixedClockClosedNativeS3
end Audit.OriginalCannasHopfNativePeriodGlue

