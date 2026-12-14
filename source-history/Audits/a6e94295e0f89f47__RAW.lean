import CannasHarness.Chapter17ActualHopfCorrectedClockExterior

/-! Literal tests for the same actual time-zero primitive, full mixed
exterior, true overlap, and negative deck shifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

noncomputable section
open scoped Manifold ContDiff

namespace RawHopfCorrectedClock
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def literalSlot (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p u v : HopfClockPlane) : ℝ :=
  Ω (hopfClockSheet s hs p)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p u)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p v)

theorem same_native_zero_slice_has_original_slot_primitive
    (Ω : HopfProductNativeBilinearField) (hk : HopfNativeFiberSkew Ω)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ A : HopfActualZeroSlicePrimitive Ω, ∀ (s : ℝ) (hs : s^2=1) (x u v : X3),
      fderiv ℝ (actualS3NativeCovectorPullback A.α s hs) x u v -
        fderiv ℝ (actualS3NativeCovectorPullback A.α s hs) x v u =
        literalSlot Ω s hs (0,x) (0,u) (0,v) := by
  obtain ⟨A⟩ := hopfActualZeroSlice_has_native_primitive Ω hN hS hk hcN hcS
  refine ⟨A,?_⟩
  intro s hs x u v
  simpa only [literalSlot,hopfClockPullback_slots] using A.true_signed_exterior s hs x u v

theorem actual_corrected_exterior_in_every_two_native_slots
    (Ω : HopfProductNativeBilinearField) (hk : HopfNativeFiberSkew Ω)
    (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ) (hf : HopfActualPeriodScalarTrace Ω f)
    (s : ℝ) (hs : s^2=1) (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hC : HopfClockSignedClosed (hopfClockPullback Ω s hs)) (p u v : HopfClockPlane) :
    let clockOne := hopfClockCorrectedOne (hopfClockPullback Ω s hs)
      (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs)
    fderiv ℝ clockOne p u v - fderiv ℝ clockOne p v u = literalSlot Ω s hs p u v := by
  have h := congrArg (fun F : HopfClockPlane → HopfClockBilinear => F p u v)
    (hopfActualCorrectedClock_signed_exterior_in_every_actual_chart Ω hk A f hf s hs hF hC)
  simpa only [hopfClockSignedExteriorOne_slots,literalSlot,hopfClockPullback_slots] using h

theorem actual_corrected_negative_deck_shift
    (Ω : HopfProductNativeBilinearField) (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ)
    (s : ℝ) (hs : s^2=1) (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (t : ℝ) (x : X3) :
    let clockOne := hopfClockCorrectedOne (hopfClockPullback Ω s hs)
      (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs)
    clockOne (t-2,x) = clockOne (t,x) := by
  have h := hopfActualClockCorrectedOne_int_clock Ω s hs hF
    (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs) t x (-2)
  simpa [sub_eq_add_neg] using h

theorem actual_corrected_overlap_transports_the_whole_covector
    (Ω : HopfProductNativeBilinearField) (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ)
    (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht)) (p w : HopfClockPlane) (hp : p.2 ≠ 0) :
    hopfClockCorrectedOne (hopfClockPullback Ω s hs)
      (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs) p w =
    hopfClockCorrectedOne (hopfClockPullback Ω (-s) ht)
      (actualS3NativeCovectorPullback A.α (-s) ht) (hopfClockScalarTrace f (-s) ht)
      (hopfClockStereoSwitch s hs ht p) (fderiv ℝ (hopfClockStereoSwitch s hs ht) p w) := by
  have h := congrArg (fun B : HopfClockCovector => B w)
    (hopfActualCorrectedClock_stereo_with_common_native_inputs Ω A f s hs ht hN hS p hp)
  exact h

#print axioms same_native_zero_slice_has_original_slot_primitive
#print axioms actual_corrected_exterior_in_every_two_native_slots
#print axioms actual_corrected_negative_deck_shift
#print axioms actual_corrected_overlap_transports_the_whole_covector
end RawHopfCorrectedClock
