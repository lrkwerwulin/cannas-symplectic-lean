import CannasHarness.Chapter17ActualHopfSignedClockPrimitive

/-! Independent literal formula in the native manifold tensor slots and
on reversed intervals. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000

noncomputable section
open Filter
open scoped Manifold Topology ContDiff

namespace RawHopfSignedClockPrimitive
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo (X3)
open CannasHarness.Smooth.Ch11ActualRadialMesh (meshAverage)
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def genuineSlot (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p u v : ℝ × X3) : ℝ :=
  Ω (hopfClockSheet s hs p)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p u)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p v)

theorem native_signed_mesh_between_any_real_times
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hd : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (a b : ℝ) (x v : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun r =>
      (b-a) * genuineSlot Ω s hs (a+(b-a)*r,x) (1,0) (0,v)) (n+1)) atTop
      (𝓝 (hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (b,x) v -
        hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (a,x) v)) := by
  simpa only [genuineSlot,hopfClockPullback_slots] using
    hopfSignedClockPrimitive_interval_tendsto hd a b x v

theorem native_reversed_two_to_minus_one
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hd : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (x v : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun r =>
      (-3) * genuineSlot Ω s hs (2+(-3)*r,x) (1,0) (0,v)) (n+1)) atTop
      (𝓝 (hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (-1,x) v -
        hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (2,x) v)) := by
  have h := native_signed_mesh_between_any_real_times Ω s hs hd 2 (-1) x v
  rw [show (-1:ℝ)-2 = -3 by norm_num] at h
  exact h

theorem native_true_clock_derivative_in_actual_slot
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hd : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (t : ℝ) (x v : X3) :
    HasDerivAt (fun z => hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (z,x) v)
      (genuineSlot Ω s hs (t,x) (1,0) (0,v)) t := by
  let E := ContinuousLinearMap.apply ℝ ℝ v
  let F := hopfClockPullback Ω s hs
  have hE := E.hasFDerivAt (x:=hopfSignedClockPrimitive F (t,x))
  have H := HasFDerivAt.comp_hasDerivAt (𝕜:=ℝ) (F:=HopfSpatialCovector) (E:=ℝ)
    (l:=E) (l':=E) (f:=fun z => hopfSignedClockPrimitive F (z,x))
    (f':=hopfClockMixedTensor F (x,t)) t hE (hopfSignedClockPrimitive_hasDerivAt hd t x)
  change HasDerivAt (fun z => hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (z,x) v)
    (hopfClockMixedTensor (hopfClockPullback Ω s hs) (x,t) v) t at H
  simpa only [hopfClockMixedTensor_apply,hopfClockPullback_slots,genuineSlot] using H

theorem native_true_spatial_curl_endpoint_in_both_slots
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hd : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hc : HopfClockSignedClosed (hopfClockPullback Ω s hs)) (t : ℝ) (x u v : X3) :
    fderiv ℝ (fun y => hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,y)) x u v -
      fderiv ℝ (fun y => hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,y)) x v u =
      genuineSlot Ω s hs (t,x) (0,u) (0,v) - genuineSlot Ω s hs (0,x) (0,u) (0,v) := by
  simpa only [genuineSlot,hopfClockPullback_slots] using
    hopfSignedClockPrimitive_spatial_endpoint hd hc t x u v

theorem native_period_jump_is_genuine_signed_loop_mesh
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hd : ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) (t : ℝ) (x v : X3) :
    Tendsto (fun n : ℕ => meshAverage (fun r => genuineSlot Ω s hs (r,x) (1,0) (0,v)) (n+1))
      atTop (𝓝 (hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t+1,x) v -
        hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) v)) := by
  have h := congrArg (fun B : HopfSpatialCovector => B v) (hopfActualSignedClockPrimitive_shift Ω s hs hd t x)
  change hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t+1,x) v -
    hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) v = _ at h
  rw [h]
  simpa only [genuineSlot,hopfClockPullback_slots] using hopfMixedPeriod_apply_tendsto hd x v

#print axioms native_signed_mesh_between_any_real_times
#print axioms native_reversed_two_to_minus_one
#print axioms native_true_clock_derivative_in_actual_slot
#print axioms native_true_spatial_curl_endpoint_in_both_slots
#print axioms native_period_jump_is_genuine_signed_loop_mesh

end RawHopfSignedClockPrimitive
