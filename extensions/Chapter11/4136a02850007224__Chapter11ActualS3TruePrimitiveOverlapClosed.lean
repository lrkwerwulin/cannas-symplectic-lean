import CannasHarness.Chapter11ActualS3SignedExteriorChain
import CannasHarness.Chapter11ActualS3TrueInversionJet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! For the very same true sphere overlap, two local 1-form primitives
of the same compatible 2-form give a smooth closed 1-form difference.
This is preparation for, not a proof of, the original global primitive. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3850000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set
open scoped ContDiff
open Ch11ActualS3Stereo

def actualTwoFormsAgreeAcrossTrueSphere
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (Ω₁ Ω₂ : X → AltTwo) : Prop :=
  ∀ (p : S3), p ∈ (actualStereo s hs).source → p ∈ (actualStereo (-s) ht).source →
    ∀ u : Fin 2 → X,
      Ω₁ (actualStereo s hs p) u =
        Ω₂ (actualStereo (-s) ht p)
          (fun i => fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p) (u i))

theorem actual_two_forms_agree_as_pullback_on_true_puncture
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {Ω₁ Ω₂ : X → AltTwo} (h : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂)
    {x : X} (hx : x ≠ 0) :
    Ω₁ x = actualCoordinatePullTwo (actualStereoSwitch s hs ht : X → X) Ω₂ x := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let p := a.symm x
  have ht₁ : x ∈ a.target := by simp only [a, actual_stereo_target, mem_univ]
  have hp₁ : p ∈ a.source := a.symm.map_source ht₁
  have hx' : x ∈ (a.symm.trans b).source := by
    rw [show (a.symm.trans b).source = ({0}ᶜ : Set X) from actual_stereo_transition_source s hs ht]
    exact hx
  have hp₂ : p ∈ b.source := by
    rw [OpenPartialHomeomorph.trans_source] at hx'
    exact hx'.2
  have hax : a p = x := a.right_inv ht₁
  apply ContinuousAlternatingMap.ext
  intro u
  have hh := h p hp₁ hp₂ u
  change Ω₁ (a p) u = Ω₂ (b p) (fun i =>
      fderiv ℝ (actualStereoSwitch s hs ht : X → X) (a p) (u i)) at hh
  rw [hax] at hh
  exact hh

def actualStereoPrimitiveDifference
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (A B : X → Cov) (x : X) : Cov :=
  A x - actualCoordinatePullOne (actualStereoSwitch s hs ht : X → X) B x

theorem actual_stereo_difference_smooth_on_true_puncture
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {A B : X → Cov} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContDiffOn ℝ ∞ (actualStereoPrimitiveDifference s hs ht A B) ({0}ᶜ : Set X) := by
  intro x hx
  have hp := actual_coordinate_pull_one_smooth
    (actual_stereo_switch_contDiffAt s hs ht hx) (hB.contDiffAt (x := actualStereoSwitch s hs ht x))
  exact (hA.contDiffAt.sub hp).contDiffWithinAt

theorem actual_stereo_difference_has_zero_exterior
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {A B : X → Cov} {Ω₁ Ω₂ : X → AltTwo}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (h₁ : ∀ x, actualCoordinateExterior A x = Ω₁ x)
    (h₂ : ∀ x, actualCoordinateExterior B x = Ω₂ x)
    (hΩ : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂)
    {x : X} (hx : x ≠ 0) :
    actualCoordinateExterior (actualStereoPrimitiveDifference s hs ht A B) x = 0 := by
  let e : X → X := actualStereoSwitch s hs ht
  have he : ContDiffAt ℝ 2 e x :=
    (actual_stereo_switch_contDiffAt s hs ht hx).of_le ENat.LEInfty.out
  have hA' : DifferentiableAt ℝ A x := hA.contDiffAt.differentiableAt one_ne_zero
  have hB' : DifferentiableAt ℝ B (e x) := hB.contDiffAt.differentiableAt one_ne_zero
  have hd := actual_coordinate_pull_one_differentiable he hB'
  change actualCoordinateExterior (fun y => A y - actualCoordinatePullOne e B y) x = 0
  rw [actual_coordinate_exterior_sub hA' hd,
    actual_coordinate_exterior_pull_one he hB', h₁]
  have hΩpull := actual_two_forms_agree_as_pullback_on_true_puncture s hs ht hΩ hx
  change Ω₁ x = actualCoordinatePullTwo e Ω₂ x at hΩpull
  have hBΩ : actualCoordinateExterior B = Ω₂ := funext h₂
  rw [hBΩ, ← hΩpull, sub_self]

theorem actual_stereo_difference_has_symmetric_covector_derivative
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {A B : X → Cov} {Ω₁ Ω₂ : X → AltTwo}
    (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (h₁ : ∀ x, actualCoordinateExterior A x = Ω₁ x)
    (h₂ : ∀ x, actualCoordinateExterior B x = Ω₂ x)
    (hΩ : actualTwoFormsAgreeAcrossTrueSphere s hs ht Ω₁ Ω₂)
    {x : X} (hx : x ≠ 0) (v w : X) :
    fderiv ℝ (actualStereoPrimitiveDifference s hs ht A B) x v w =
      fderiv ℝ (actualStereoPrimitiveDifference s hs ht A B) x w v := by
  let e : X → X := actualStereoSwitch s hs ht
  have he : ContDiffAt ℝ 2 e x :=
    (actual_stereo_switch_contDiffAt s hs ht hx).of_le ENat.LEInfty.out
  have hA' : DifferentiableAt ℝ A x := hA.contDiffAt.differentiableAt one_ne_zero
  have hB' : DifferentiableAt ℝ B (e x) := hB.contDiffAt.differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (actualStereoPrimitiveDifference s hs ht A B) x :=
    hA'.sub (actual_coordinate_pull_one_differentiable he hB')
  have hf := actual_stereo_difference_has_zero_exterior s hs ht hA hB h₁ h₂ hΩ hx
  have hv := congrArg (fun Q : AltTwo => Q (![v,w] : Fin 2 → X)) hf
  change actualCoordinateExterior (actualStereoPrimitiveDifference s hs ht A B) x
    (![v,w] : Fin 2 → X) = 0 at hv
  rw [actual_coordinate_exterior_on_slots hd] at hv
  exact sub_eq_zero.mp hv

#print axioms actual_two_forms_agree_as_pullback_on_true_puncture
#print axioms actual_stereo_difference_smooth_on_true_puncture
#print axioms actual_stereo_difference_has_zero_exterior
#print axioms actual_stereo_difference_has_symmetric_covector_derivative
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

