import CannasHarness.Chapter17ActualHopfSignedClockStereo

/-! The exact corrected chartwise primitive is alpha₀ + L − d(t f).
The scalar trace of the period potential is supplied explicitly.
This module does not import the old conflicting degree-one facade
and does not assert existence of a global Hopf covector field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3PrimitiveCoordinates (actualStereoSwitch)
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

abbrev HopfClockCovector := HopfClockPlane →L[ℝ] ℝ

def hopfClockSpatialLift : HopfSpatialCovector →L[ℝ] HopfClockCovector :=
  (ContinuousLinearMap.compL ℝ HopfClockPlane X3 ℝ).flip (ContinuousLinearMap.snd ℝ ℝ X3)

def hopfClockProjection : HopfClockCovector := ContinuousLinearMap.fst ℝ ℝ X3

def hopfClockUncorrectedOne (F : HopfClockPlane → HopfClockBilinear)
    (α : X3 → HopfSpatialCovector) (p : HopfClockPlane) : HopfClockCovector :=
  hopfClockSpatialLift (α p.2 + hopfSignedClockPrimitive F p)

def hopfClockCorrectedOne (F : HopfClockPlane → HopfClockBilinear)
    (α : X3 → HopfSpatialCovector) (f : X3 → ℝ) (p : HopfClockPlane) : HopfClockCovector :=
  hopfClockSpatialLift (α p.2 + hopfSignedClockPrimitive F p - p.1 • hopfMixedPeriod F p.2) -
    f p.2 • hopfClockProjection

theorem hopfClockCorrectedOne_slots (F : HopfClockPlane → HopfClockBilinear)
    (α : X3 → HopfSpatialCovector) (f : X3 → ℝ) (t a : ℝ) (x u : X3) :
    hopfClockCorrectedOne F α f (t,x) (a,u) =
      α x u + hopfSignedClockPrimitive F (t,x) u - t * hopfMixedPeriod F x u - f x * a := rfl

theorem hopfClockUncorrectedOne_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) {α : X3 → HopfSpatialCovector} (hα : ContDiff ℝ ∞ α) :
    ContDiff ℝ ∞ (hopfClockUncorrectedOne F α) := by
  have hL := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfSpatialCovector)
    (F:=HopfClockCovector) (n:=∞) hopfClockSpatialLift
  exact hL.comp ((hα.comp contDiff_snd).add (hopfSignedClockPrimitive_contDiff hF))

theorem hopfClockCorrectedOne_contDiff {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) {α : X3 → HopfSpatialCovector} (hα : ContDiff ℝ ∞ α)
    {f : X3 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (hopfClockCorrectedOne F α f) := by
  have hL := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfSpatialCovector)
    (F:=HopfClockCovector) (n:=∞) hopfClockSpatialLift
  have h₁ : ContDiff ℝ ∞ (fun p : HopfClockPlane =>
      α p.2 + hopfSignedClockPrimitive F p - p.1 • hopfMixedPeriod F p.2) :=
    ((hα.comp contDiff_snd).add (hopfSignedClockPrimitive_contDiff hF)).sub
      (contDiff_fst.smul ((hopfMixedPeriod_contDiff hF).comp contDiff_snd))
  exact (hL.comp h₁).sub ((hf.comp contDiff_snd).smul contDiff_const)

theorem hopfClockCorrectedOne_eq_exact_correction {F : HopfClockPlane → HopfClockBilinear}
    (α : X3 → HopfSpatialCovector) (f : X3 → ℝ)
    (hf : ∀ x, HasFDerivAt f (hopfMixedPeriod F x) x) (t : ℝ) (x : X3) :
    hopfClockCorrectedOne F α f (t,x) =
      hopfClockUncorrectedOne F α (t,x) - fderiv ℝ (fun p : HopfClockPlane => p.1 * f p.2) (t,x) := by
  have hfst : HasFDerivAt (Prod.fst : HopfClockPlane → ℝ) hopfClockProjection (t,x) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : HopfClockPlane → X3) (ContinuousLinearMap.snd ℝ ℝ X3) (t,x) :=
    hasFDerivAt_snd
  have h : HasFDerivAt (fun p : HopfClockPlane => p.1 * f p.2)
      (t • (hopfMixedPeriod F x).comp (ContinuousLinearMap.snd ℝ ℝ X3) + f x • hopfClockProjection)
      (t,x) := hfst.fun_mul ((hf x).comp (t,x) hsnd)
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  rintro ⟨a,u⟩
  rw [hopfClockCorrectedOne_slots]
  change α x u + hopfSignedClockPrimitive F (t,x) u - t * hopfMixedPeriod F x u - f x * a =
    α x u + hopfSignedClockPrimitive F (t,x) u - (t * hopfMixedPeriod F x u + f x * a)
  ring

theorem hopfClockCorrectedOne_periodic {F : HopfClockPlane → HopfClockBilinear}
    (hF : ContDiff ℝ ∞ F) (hP : ∀ p, F (hopfClockShift p) = F p)
    (α : X3 → HopfSpatialCovector) (f : X3 → ℝ) (x : X3) :
    Function.Periodic (fun t : ℝ => hopfClockCorrectedOne F α f (t,x)) 1 := by
  intro t
  apply ContinuousLinearMap.ext
  rintro ⟨a,u⟩
  rw [hopfClockCorrectedOne_slots,hopfClockCorrectedOne_slots]
  have h := congrArg (fun B : HopfSpatialCovector => B u)
    (hopfSignedClockPrimitive_shift hF hP t x)
  change hopfSignedClockPrimitive F (t+1,x) u - hopfSignedClockPrimitive F (t,x) u =
    hopfMixedPeriod F x u at h
  linarith only [h]

theorem hopfActualClockCorrectedOne_int_clock (Ω : HopfProductNativeBilinearField)
    (s : ℝ) (hs : s^2=1) (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (α : X3 → HopfSpatialCovector) (f : X3 → ℝ) (t : ℝ) (x : X3) (k : ℤ) :
    hopfClockCorrectedOne (hopfClockPullback Ω s hs) α f (t+k,x) =
      hopfClockCorrectedOne (hopfClockPullback Ω s hs) α f (t,x) := by
  have h := (hopfClockCorrectedOne_periodic hF (hopfClockPullback_periodOne Ω s hs) α f x).int_mul k t
  simpa only [mul_one] using h

theorem hopfActualClockCorrectedOne_stereo_covariance
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1) (ht : (-s)^2=1)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-s) ht))
    (αN αS : X3 → HopfSpatialCovector) (fN fS : X3 → ℝ)
    (p : HopfClockPlane) (hp : p.2 ≠ 0)
    (ha : αN p.2 = (αS (actualStereoSwitch s hs ht p.2)).comp
      (fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) p.2))
    (hf : fN p.2 = fS (actualStereoSwitch s hs ht p.2)) :
    hopfClockCorrectedOne (hopfClockPullback Ω s hs) αN fN p =
      (hopfClockCorrectedOne (hopfClockPullback Ω (-s) ht) αS fS (hopfClockStereoSwitch s hs ht p)).comp
        (fderiv ℝ (hopfClockStereoSwitch s hs ht) p) := by
  obtain ⟨t,x⟩ := p
  let y := actualStereoSwitch s hs ht x
  let D := Smooth.Ch11ActualS3PrimitiveCoordinates.actualInversionJet x
  rw [(hopfClockStereoSwitch_hasFDerivAt s hs ht hp).fderiv]
  rw [(Smooth.Ch11ActualS3PrimitiveCoordinates.actual_stereo_switch_true_fderiv s hs ht hp).fderiv] at ha
  apply ContinuousLinearMap.ext
  rintro ⟨a,u⟩
  change hopfClockCorrectedOne (hopfClockPullback Ω s hs) αN fN (t,x) (a,u) =
    hopfClockCorrectedOne (hopfClockPullback Ω (-s) ht) αS fS (t,y) (a,D u)
  have hα : αN x u = αS y (D u) := congrArg (fun B : HopfSpatialCovector => B u) ha
  have hL : hopfSignedClockPrimitive (hopfClockPullback Ω s hs) (t,x) u =
      hopfSignedClockPrimitive (hopfClockPullback Ω (-s) ht) (t,y) (D u) :=
    congrArg (fun B : HopfSpatialCovector => B u)
      (hopfActualSignedClockPrimitive_stereo_covariance_jet Ω s hs ht hN hS hp t)
  have hB : hopfMixedPeriod (hopfClockPullback Ω s hs) x u =
      hopfMixedPeriod (hopfClockPullback Ω (-s) ht) y (D u) :=
    congrArg (fun B : HopfSpatialCovector => B u)
      (hopfActualMixedPeriod_stereo_covariance_jet Ω s hs ht hN hS hp)
  change fN x = fS y at hf
  rw [hopfClockCorrectedOne_slots,hopfClockCorrectedOne_slots,hα,hL,hB,hf]

/-- The same real function on the actual sphere, read on the actual sheet.
There is no independent choice of constants on the overlap. -/
def hopfClockScalarTrace (f : S3 → ℝ) (s : ℝ) (hs : s^2=1) (x : X3) : ℝ :=
  f (actualStereoFrom s hs x)

theorem hopfClockScalarTrace_stereo_agreement (f : S3 → ℝ) (s : ℝ)
    (hs : s^2=1) (ht : (-s)^2=1) (x : X3) (hx : x ≠ 0) :
    hopfClockScalarTrace f s hs x =
      hopfClockScalarTrace f (-s) ht (actualStereoSwitch s hs ht x) := by
  have h := hopfClockSheet_stereoSwitch s hs ht (p:=((0:ℝ),x)) hx
  exact congrArg (fun p : HopfRealProduct => f p.2) h.symm

/-- Explicit compatible scalar-potential datum. It is exactly the trace
property of a potential for the actual mixed period on the original sphere;
it is not assumed merely from equality of ranks or from periodicity. -/
def HopfActualPeriodScalarTrace (Ω : HopfProductNativeBilinearField) (f : S3 → ℝ) : Prop :=
  ∀ (s : ℝ) (hs : s^2=1),
    ContDiff ℝ ∞ (hopfClockScalarTrace f s hs) ∧
      ∀ x, HasFDerivAt (hopfClockScalarTrace f s hs) (hopfMixedPeriod (hopfClockPullback Ω s hs) x) x

#print axioms hopfClockCorrectedOne_slots
#print axioms hopfClockUncorrectedOne_contDiff
#print axioms hopfClockCorrectedOne_contDiff
#print axioms hopfClockCorrectedOne_eq_exact_correction
#print axioms hopfClockCorrectedOne_periodic
#print axioms hopfActualClockCorrectedOne_int_clock
#print axioms hopfActualClockCorrectedOne_stereo_covariance
#print axioms hopfClockScalarTrace_stereo_agreement

end CannasHarness.Ch17ActualHopf
