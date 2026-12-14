import CannasHarness.Chapter11ActualS3OppositePoleCutoffs
import CannasHarness.Chapter11ActualS3TruePrimitiveOverlapClosed
import Mathlib.Tactic.Linarith

/-! Actual derivative of the scalar cutoff split; the signs of the
two primitive corrections are forced by that tested identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set Filter
open scoped ContDiff Topology
open Ch11ActualS3Stereo

def actualCorrectedFirstPrimitive
    (χ : ActualPlateau12) (h : X → ℝ) (A : X → Cov) (x : X) : Cov :=
  A x - fderiv ℝ (actualPoleCorrectionDirect χ h) x

def actualCorrectedSecondPrimitive
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) (h : X → ℝ) (B : X → Cov) (y : X) : Cov :=
  B y + fderiv ℝ (actualPoleCorrectionReverse s hs ht χ h) y

theorem actual_cutoff_split_true_derivative
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X → ℝ}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    {x : X} (hx : x ≠ 0) :
    let F : X → X := actualStereoSwitch s hs ht
    fderiv ℝ (actualPoleCorrectionDirect χ h) x +
      (fderiv ℝ (actualPoleCorrectionReverse s hs ht χ h) (F x)).comp (fderiv ℝ F x) =
        fderiv ℝ h x := by
  let F : X → X := actualStereoSwitch s hs ht
  let k := actualPoleCorrectionDirect χ h
  let l := actualPoleCorrectionReverse s hs ht χ h
  have hdF : DifferentiableAt ℝ F x :=
    (actual_stereo_switch_true_fderiv s hs ht hx).differentiableAt
  have hdk : DifferentiableAt ℝ k x :=
    (actual_direct_correction_is_globally_smooth χ hh).contDiffAt.differentiableAt (by simp)
  have hdl : DifferentiableAt ℝ l (F x) :=
    (actual_reverse_correction_is_globally_smooth s hs ht χ hh).contDiffAt.differentiableAt (by simp)
  have hne : (fun z => k z + l (F z)) =ᶠ[𝓝 x] h := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show x ∈ ({0}ᶜ : Set X) from hx)] with z hz
    exact actual_cutoff_split_on_true_stereographic_overlap s hs ht χ h hz
  have h1 := hdk.hasFDerivAt.add (hdl.hasFDerivAt.comp x hdF.hasFDerivAt)
  change fderiv ℝ k x + (fderiv ℝ l (F x)).comp (fderiv ℝ F x) = fderiv ℝ h x
  exact (h1.congr_of_eventuallyEq hne.symm).fderiv.symm

theorem actual_two_corrected_primitives_pullback_agree
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X → ℝ} (A B : X → Cov)
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    {x : X} (hx : x ≠ 0)
    (hpot : HasFDerivAt h (actualStereoPrimitiveDifference s hs ht A B x) x) :
    let F : X → X := actualStereoSwitch s hs ht
    actualCorrectedFirstPrimitive χ h A x =
      actualCoordinatePullOne F (actualCorrectedSecondPrimitive s hs ht χ h B) x := by
  let F : X → X := actualStereoSwitch s hs ht
  let k := actualPoleCorrectionDirect χ h
  let l := actualPoleCorrectionReverse s hs ht χ h
  have hs' := (actual_cutoff_split_true_derivative s hs ht χ hh hx).trans hpot.fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun L : Cov => L v) hs'
  change fderiv ℝ k x v + fderiv ℝ l (F x) (fderiv ℝ F x v) =
    A x v - B (F x) (fderiv ℝ F x v) at hv
  change A x v - fderiv ℝ k x v =
    B (F x) (fderiv ℝ F x v) + fderiv ℝ l (F x) (fderiv ℝ F x v)
  linarith

theorem actual_two_corrected_primitives_reverse_pullback_agree
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X → ℝ} (A B : X → Cov)
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h (actualStereoPrimitiveDifference s hs ht A B x) x)
    {y : X} (hy : y ≠ 0) :
    let e := actualStereoSwitch s hs ht
    actualCorrectedSecondPrimitive s hs ht χ h B y =
      actualCoordinatePullOne (e.symm : X → X) (actualCorrectedFirstPrimitive χ h A) y := by
  let e := actualStereoSwitch s hs ht
  have hu : (-(-s))^2 = 1 := by simpa only [neg_neg] using hs
  have hyT : y ∈ e.target := by
    change y ∈ ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).target
    rwa [actual_stereo_transition_target s hs ht]
  have hx : e.symm y ≠ 0 := by
    change (actualStereoSwitch s hs ht).symm y ≠ 0
    rw [actual_stereo_switch_reverse_eq s hs ht hu]
    exact actual_stereo_switch_maps_nonzero (-s) ht hu hy
  have hf : e (e.symm y) = y := e.right_inv hyT
  have hJ := actual_stereo_switch_jet_forward_comp s hs ht hx
  have hJ' :
      (fderiv ℝ (e : X → X) (e.symm y)).comp (fderiv ℝ (e.symm : X → X) y) =
        ContinuousLinearMap.id ℝ X := by
    change (fderiv ℝ (e : X → X) (e.symm y)).comp
      (fderiv ℝ (e.symm : X → X) (e (e.symm y))) = _ at hJ
    rw [hf] at hJ
    exact hJ
  have h₁ := actual_two_corrected_primitives_pullback_agree s hs ht χ A B hh hx (hpot _ hx)
  apply ContinuousLinearMap.ext
  intro w
  have hEval := congrArg (fun L : Cov => L (fderiv ℝ (e.symm : X → X) y w)) h₁
  change actualCorrectedFirstPrimitive χ h A (e.symm y)
      (fderiv ℝ (e.symm : X → X) y w) =
    actualCorrectedSecondPrimitive s hs ht χ h B (e (e.symm y))
      (((fderiv ℝ (e : X → X) (e.symm y)).comp (fderiv ℝ (e.symm : X → X) y)) w) at hEval
  rw [hf,hJ',ContinuousLinearMap.id_apply] at hEval
  exact hEval.symm

theorem actual_two_corrected_primitives_agree_at_true_sphere_point
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X → ℝ} (A B : X → Cov)
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X))
    (hpot : ∀ x : X, x ≠ 0 → HasFDerivAt h (actualStereoPrimitiveDifference s hs ht A B x) x)
    (p : S3) (hp₁ : p ∈ (actualStereo s hs).source)
    (hp₂ : p ∈ (actualStereo (-s) ht).source) :
    actualCorrectedFirstPrimitive χ h A (actualStereo s hs p) =
      (actualCorrectedSecondPrimitive s hs ht χ h B (actualStereo (-s) ht p)).comp
        (fderiv ℝ (actualStereoSwitch s hs ht : X → X) (actualStereo s hs p)) := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  let e := actualStereoSwitch s hs ht
  have hp : a.symm (a p) = p := a.left_inv hp₁
  have hx : a p ≠ 0 := by
    intro h0
    have hpp := (actual_stereo_from_eq_opposite_pole_iff s hs ht (a p)).2 h0
    change a.symm (a p) = actualPole (-s) ht at hpp
    rw [hp] at hpp
    exact hp₂ hpp
  have he : e (a p) = b p := congrArg b hp
  have hδ := actual_two_corrected_primitives_pullback_agree s hs ht χ A B hh hx (hpot _ hx)
  change actualCorrectedFirstPrimitive χ h A (a p) =
    (actualCorrectedSecondPrimitive s hs ht χ h B (e (a p))).comp
       (fderiv ℝ (e : X → X) (a p)) at hδ
  rw [he] at hδ
  exact hδ

#print axioms actual_cutoff_split_true_derivative
#print axioms actual_two_corrected_primitives_pullback_agree
#print axioms actual_two_corrected_primitives_reverse_pullback_agree
#print axioms actual_two_corrected_primitives_agree_at_true_sphere_point
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

