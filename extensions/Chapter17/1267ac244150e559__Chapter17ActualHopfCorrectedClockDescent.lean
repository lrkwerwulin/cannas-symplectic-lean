import CannasHarness.Chapter17ActualHopfClockTangentInverse
import CannasHarness.Chapter17ActualHopfPeriodScalarTraceBridge

/-! Descend the period-corrected covectors to literal continuous-linear
functionals on the true tangent fibers of the smooth Hopf product.
Integer shifts and the true stereographic derivative account for every
pair of representations of the same point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 100000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3NativeTangent
open Smooth.Ch11ActualS3PrimitiveCoordinates
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

abbrev HopfNativeCotangentField :=
  (q : HopfRealProduct) → TangentSpace Iₚ q →L[ℝ] ℝ

abbrev HopfSheetCovectors :=
  (s : ℝ) → s^2=1 → HopfClockPlane → HopfClockCovector

structure HopfClockCotangentCocycle (F : HopfSheetCovectors) : Prop where
  same : ∀ (s : ℝ) (hs : s^2=1) (t : ℝ) (x : X3) (k : ℤ),
    F s hs (t+k,x) = F s hs (t,x)
  opposite : ∀ (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1) (z : HopfClockPlane), z.2 ≠ 0 →
    F s hs z = (F (-s) ht (hopfClockStereoSwitch s hs ht z)).comp (hopfClockStereoBlockJet z.2)

def hopfClockCovectorPush (F : HopfSheetCovectors) (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) :
    HopfClockCovector :=
  (F s hs z).comp (hopfClockNativeTangentEquiv s hs z).symm.toContinuousLinearMap

theorem hopfClockCovectorPush_comp_tangent (F : HopfSheetCovectors)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) :
    (hopfClockCovectorPush F s hs z).comp (hopfClockTangent s hs z) = F s hs z := by
  apply ContinuousLinearMap.ext
  intro v
  let D := hopfClockNativeTangentEquiv s hs z
  change F s hs z (D.symm (D v)) = F s hs z v
  rw [D.symm_apply_apply]

theorem hopfClockCovectorPush_agrees (F : HopfSheetCovectors)
    (hF : HopfClockCotangentCocycle F) (s t : ℝ) (hs : s^2=1) (ht : t^2=1)
    (z w : HopfClockPlane) (hz : hopfClockSheet s hs z = hopfClockSheet t ht w) :
    hopfClockCovectorPush F s hs z = hopfClockCovectorPush F t ht w := by
  have hs' : (t-s)*(t+s)=0 := by nlinarith only [hs,ht]
  rcases mul_eq_zero.mp hs' with he|he
  · have hts : t=s := sub_eq_zero.mp he
    subst t
    obtain ⟨k,hk⟩ := hopfClockSheet_same_stereo_coordinates s hs hz
    have hD : hopfClockTangent s hs w = hopfClockTangent s hs z := by
      rw [hk]
      exact hopfClockTangent_int_shift s hs z.1 z.2 k
    have hB : F s hs w = F s hs z := by
      rw [hk]
      exact hF.same s hs z.1 z.2 k
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := hopfClockTangent_surjective s hs z v
    calc
      hopfClockCovectorPush F s hs z (hopfClockTangent s hs z u) = F s hs z u :=
        congrArg (fun A : HopfClockCovector => A u) (hopfClockCovectorPush_comp_tangent F s hs z)
      _ = F s hs w u := congrArg (fun A : HopfClockCovector => A u) hB.symm
      _ = hopfClockCovectorPush F s hs w (hopfClockTangent s hs z u) := by
        rw [← hD]
        exact congrArg (fun A : HopfClockCovector => A u) (hopfClockCovectorPush_comp_tangent F s hs w).symm
  · have hts : t = -s := (eq_neg_iff_add_eq_zero).2 he
    subst t
    obtain ⟨hn,k,hk⟩ := hopfClockSheet_opposite_stereo_coordinates s hs ht hz
    let y := hopfClockStereoSwitch s hs ht z
    have hD : hopfClockTangent (-s) ht w = hopfClockTangent (-s) ht y := by
      rw [hk]
      exact hopfClockTangent_int_shift (-s) ht y.1 y.2 k
    have hB : F (-s) ht w = F (-s) ht y := by
      rw [hk]
      exact hF.same (-s) ht y.1 y.2 k
    have hT : hopfClockTangent s hs z =
        (hopfClockTangent (-s) ht w).comp (hopfClockStereoBlockJet z.2) := by
      rw [hD]
      exact hopfClockSheet_mfderiv_stereoSwitch s hs ht hn
    have hC := hF.opposite s hs ht z hn
    change F s hs z = (F (-s) ht y).comp (hopfClockStereoBlockJet z.2) at hC
    rw [← hB] at hC
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := hopfClockTangent_surjective s hs z v
    calc
      hopfClockCovectorPush F s hs z (hopfClockTangent s hs z u) = F s hs z u :=
        congrArg (fun A : HopfClockCovector => A u) (hopfClockCovectorPush_comp_tangent F s hs z)
      _ = F (-s) ht w (hopfClockStereoBlockJet z.2 u) :=
        congrArg (fun A : HopfClockCovector => A u) hC
      _ = hopfClockCovectorPush F (-s) ht w (hopfClockTangent s hs z u) := by
        rw [hT,ContinuousLinearMap.comp_apply]
        exact congrArg (fun A : HopfClockCovector => A (hopfClockStereoBlockJet z.2 u))
          (hopfClockCovectorPush_comp_tangent F (-s) ht w).symm

/-- The actual pointwise field on the original tangent bundle. Choice of
a real phase representative and a sphere chart is removed by the
compatibility theorem, not by treating the fibers as globally trivial. -/
def hopfClockNativeCovectorOfFamily (F : HopfSheetCovectors) : HopfNativeCotangentField := by
  intro q
  change HopfClockCovector
  let h := hopfClockSheet_represents_every_product_point q
  exact hopfClockCovectorPush F h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose

def hopfClockNativeCovectorPullback (A : HopfNativeCotangentField)
    (s : ℝ) (hs : s^2=1) (z : HopfClockPlane) : HopfClockCovector :=
  let B : HopfClockCovector := A (hopfClockSheet s hs z)
  B.comp (hopfClockTangent s hs z)

theorem hopfClockNativeCovectorPullback_slots (A : HopfNativeCotangentField)
    (s : ℝ) (hs : s^2=1) (z v : HopfClockPlane) :
    hopfClockNativeCovectorPullback A s hs z v =
      A (hopfClockSheet s hs z) (mfderiv I₀ Iₚ (hopfClockSheet s hs) z v) := rfl

theorem hopfClockNativeCovectorOfFamily_true_pullback (F : HopfSheetCovectors)
    (hF : HopfClockCotangentCocycle F) (s : ℝ) (hs : s^2=1) :
    hopfClockNativeCovectorPullback (hopfClockNativeCovectorOfFamily F) s hs = F s hs := by
  funext z
  let h := hopfClockSheet_represents_every_product_point (hopfClockSheet s hs z)
  let u := h.choose
  let hu := h.choose_spec.choose
  let w := h.choose_spec.choose_spec.choose
  have hw : hopfClockSheet u hu w = hopfClockSheet s hs z :=
    h.choose_spec.choose_spec.choose_spec
  change (hopfClockCovectorPush F u hu w).comp (hopfClockTangent s hs z) = F s hs z
  rw [hopfClockCovectorPush_agrees F hF u s hu hs w z hw,hopfClockCovectorPush_comp_tangent]

theorem hopfClockNativeCovectorPullback_ext {A B : HopfNativeCotangentField}
    (h : ∀ (s : ℝ) (hs : s^2=1),
      hopfClockNativeCovectorPullback A s hs = hopfClockNativeCovectorPullback B s hs) : A = B := by
  funext q
  obtain ⟨s,hs,z,rfl⟩ := hopfClockSheet_represents_every_product_point q
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,hu⟩ := hopfClockTangent_surjective s hs z v
  change hopfClockTangent s hs z u = v at hu
  rw [← hu]
  exact congrArg (fun H : HopfClockPlane → HopfClockCovector => H z u) (h s hs)

def hopfActualCorrectedCovectorFamily (Ω : HopfProductNativeBilinearField)
    (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ) : HopfSheetCovectors :=
  fun s hs => hopfClockCorrectedOne (hopfClockPullback Ω s hs)
    (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs)

theorem hopfActualCorrectedCovectorFamily_cocycle (Ω : HopfProductNativeBilinearField)
    (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ)
    (hF : ∀ (s : ℝ) (hs : s^2=1), ContDiff ℝ ∞ (hopfClockPullback Ω s hs)) :
    HopfClockCotangentCocycle (hopfActualCorrectedCovectorFamily Ω A f) := by
  constructor
  · intro s hs t x k
    exact hopfActualClockCorrectedOne_int_clock Ω s hs (hF s hs)
      (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs) t x k
  · intro s hs ht z hz
    have h := hopfActualCorrectedClock_stereo_with_common_native_inputs Ω A f s hs ht
      (hF s hs) (hF (-s) ht) z hz
    rw [(hopfClockStereoSwitch_hasFDerivAt s hs ht hz).fderiv] at h
    exact h

#print axioms hopfClockCovectorPush_comp_tangent
#print axioms hopfClockCovectorPush_agrees
#print axioms hopfClockNativeCovectorOfFamily
#print axioms hopfClockNativeCovectorPullback_slots
#print axioms hopfClockNativeCovectorOfFamily_true_pullback
#print axioms hopfClockNativeCovectorPullback_ext
#print axioms hopfActualCorrectedCovectorFamily_cocycle

end CannasHarness.Ch17ActualHopf
