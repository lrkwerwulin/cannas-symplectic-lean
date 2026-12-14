import CannasHarness.Chapter17ActualHopfSignedClockPrimitive
import CannasHarness.Chapter17ActualHopfMixedPeriodStereoCovariance

/-! The arbitrary real-time primitive has actual cotangent covariance
on the product clock's true overlap. The proof uses equality of its true
time derivatives after the actual spatial linear map, and its shared
initial value. It does not assume L is periodic or descends in time. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
open Function
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo (X3)
open Smooth.Ch11ActualS3PrimitiveCoordinates (actualStereoSwitch actualInversionJet actual_stereo_switch_true_fderiv)
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

theorem hopfActualSignedClockPrimitive_stereo_covariance_jet
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht)) {x : X3} (hx : x ≠ 0) (t : ℝ) :
    hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) =
      (hopfSignedClockPrimitive (hopfClockPullback Ω (-s) ht)
        (t,actualStereoSwitch s hs ht x)).comp (actualInversionJet x) := by
  let N := hopfClockPullback Ω s hs
  let S := hopfClockPullback Ω (-s) ht
  let y := actualStereoSwitch s hs ht x
  let D : HopfSpatialCovector →L[ℝ] HopfSpatialCovector :=
    (ContinuousLinearMap.compL ℝ X3 X3 ℝ).flip (actualInversionJet x)
  let d (r : ℝ) :=
    hopfSignedClockPrimitive N (r,x) - D (hopfSignedClockPrimitive S (r,y))
  have hd (r : ℝ) : HasDerivAt d 0 r := by
    have h₁ : HasDerivAt (fun z => hopfSignedClockPrimitive N (z,x))
        (hopfClockMixedTensor N (x,r)) r := hopfSignedClockPrimitive_hasDerivAt hN r x
    have h₂ : HasDerivAt (fun z => hopfSignedClockPrimitive S (z,y))
        (hopfClockMixedTensor S (y,r)) r := hopfSignedClockPrimitive_hasDerivAt hS r y
    have hD := ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=HopfSpatialCovector)
      (F:=HopfSpatialCovector) (x:=hopfSignedClockPrimitive S (r,y)) D
    have h₃ := HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (F:=HopfSpatialCovector) (E:=HopfSpatialCovector)
      (l:=D) (l':=D) (f:=fun z => hopfSignedClockPrimitive S (z,y))
      (f':=hopfClockMixedTensor S (y,r)) r hD h₂
    change HasDerivAt (fun z => D (hopfSignedClockPrimitive S (z,y)))
      (D (hopfClockMixedTensor S (y,r))) r at h₃
    have hEq : hopfClockMixedTensor N (x,r) = D (hopfClockMixedTensor S (y,r)) :=
      hopfClockMixedTensor_stereo_covariance Ω s hs ht hx r
    have h := h₁.fun_sub h₃
    rw [hEq,sub_self] at h
    exact h
  have hn0 : hopfSignedClockPrimitive N (0,x) = 0 := hopfSignedClockPrimitive_zero hN x
  have hs0 : hopfSignedClockPrimitive S (0,y) = 0 := hopfSignedClockPrimitive_zero hS y
  have h0 : d 0 = 0 := by simp only [d,hn0,hs0,map_zero,sub_zero]
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t 0
  rw [h0] at he
  exact sub_eq_zero.mp he

theorem hopfActualSignedClockPrimitive_stereo_covariance
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht)) {x : X3} (hx : x ≠ 0) (t : ℝ) :
    hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) =
      (hopfSignedClockPrimitive (hopfClockPullback Ω (-s) ht)
        (t,actualStereoSwitch s hs ht x)).comp
          (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x) := by
  rw [(actual_stereo_switch_true_fderiv s hs ht hx).fderiv]
  exact hopfActualSignedClockPrimitive_stereo_covariance_jet Ω s hs ht hN hS hx t

/-- Spatial primitive as a clock-plane one-covector, annihilating the true
clock direction. This does not claim periodic descent in the clock. -/
def hopfSignedClockPrimitiveSpatialCovector (F : HopfClockPlane → HopfClockBilinear)
    (p : HopfClockPlane) : HopfClockPlane →L[ℝ] ℝ :=
  (hopfSignedClockPrimitive F p).comp (ContinuousLinearMap.snd ℝ ℝ X3)

theorem hopfSignedClockPrimitiveSpatialCovector_slots (F : HopfClockPlane → HopfClockBilinear)
    (p : HopfClockPlane) (a : ℝ) (u : X3) :
    hopfSignedClockPrimitiveSpatialCovector F p (a,u) = hopfSignedClockPrimitive F p u := rfl

theorem hopfActualSignedClockPrimitive_covariant_on_full_overlap
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht)) {p : HopfClockPlane} (hp : p.2 ≠ 0) :
    hopfSignedClockPrimitiveSpatialCovector (hopfClockPullback Ω s hs) p =
      (hopfSignedClockPrimitiveSpatialCovector (hopfClockPullback Ω (-s) ht)
        (hopfClockStereoSwitch s hs ht p)).comp (fderiv ℝ (hopfClockStereoSwitch s hs ht) p) := by
  rw [(hopfClockStereoSwitch_hasFDerivAt s hs ht hp).fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨a,u⟩
  simp only [ContinuousLinearMap.comp_apply,hopfClockStereoBlockJet_apply]
  change hopfSignedClockPrimitive (hopfClockPullback Ω s hs) p u =
    hopfSignedClockPrimitive (hopfClockPullback Ω (-s) ht)
      (p.1,actualStereoSwitch s hs ht p.2) (actualInversionJet p.2 u)
  exact congrArg (fun B : HopfSpatialCovector => B u)
    (hopfActualSignedClockPrimitive_stereo_covariance_jet Ω s hs ht hN hS hp p.1)

#print axioms hopfActualSignedClockPrimitive_stereo_covariance_jet
#print axioms hopfActualSignedClockPrimitive_stereo_covariance
#print axioms hopfSignedClockPrimitiveSpatialCovector_slots
#print axioms hopfActualSignedClockPrimitive_covariant_on_full_overlap

end CannasHarness.Ch17ActualHopf
