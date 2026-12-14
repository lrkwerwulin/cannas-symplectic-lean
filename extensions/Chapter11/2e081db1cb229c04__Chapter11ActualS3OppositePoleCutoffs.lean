import CannasHarness.Chapter11ActualS3TrueInversionJet
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Two actual opposite-pole corrections from a given true smooth
potential on the punctured stereographic overlap. The supplied scalar
cutoff has exact zero and one plateaux. Both corrections extend by
actual zero across their respective omitted pole, with proven C∞. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set Filter
open scoped ContDiff Topology
open Ch11ActualS3Stereo

structure ActualPlateau12 where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  zero_le_one : ∀ r ≤ 1, f r = 0
  one_ge_two : ∀ r ≥ 2, f r = 1

theorem actual_stereo_switch_reverse_eq (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (hu : (-(-s))^2 = 1) :
    (actualStereoSwitch s hs ht).symm = actualStereoSwitch (-s) ht hu := by
  unfold actualStereoSwitch
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  simp only [neg_neg]

theorem actual_stereo_switch_sq_reciprocal (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) :
    actualHorizontalSq (actualStereoSwitch s hs ht x) = (actualHorizontalSq x)⁻¹ := by
  have hq := ne_of_gt (actual_horizontal_sq_pos hx)
  rw [show actualStereoSwitch s hs ht x = actualInversion x from
    actual_stereo_opposite_transition s hs ht x hx, actualInversion, actual_horizontal_sq_smul]
  field_simp

theorem actual_stereo_reverse_sq_reciprocal (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {y : X3} (hy : y ≠ 0) :
    actualHorizontalSq ((actualStereoSwitch s hs ht).symm y) = (actualHorizontalSq y)⁻¹ := by
  have hu : (-(-s))^2 = 1 := by simpa only [neg_neg] using hs
  rw [actual_stereo_switch_reverse_eq s hs ht hu]
  exact actual_stereo_switch_sq_reciprocal (-s) ht hu hy

def actualPoleCorrectionDirect (χ : ActualPlateau12) (h : X3 → ℝ) (x : X3) : ℝ :=
  χ.f (actualHorizontalSq x) * h x

def actualPoleCorrectionReverse (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) (h : X3 → ℝ) (y : X3) : ℝ :=
  if y = 0 then 0 else
    let x := (actualStereoSwitch s hs ht).symm y
    (1 - χ.f (actualHorizontalSq x)) * h x

theorem actual_pole_correction_direct_zero_near_origin
    (χ : ActualPlateau12) (h : X3 → ℝ) {x : X3} (hx : actualHorizontalSq x < 1) :
    actualPoleCorrectionDirect χ h x = 0 := by
  rw [actualPoleCorrectionDirect, χ.zero_le_one _ hx.le, zero_mul]

theorem actual_pole_correction_reverse_zero_near_origin
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) (h : X3 → ℝ) {y : X3} (hy : actualHorizontalSq y < 1/2) :
    actualPoleCorrectionReverse s hs ht χ h y = 0 := by
  by_cases h0 : y = 0
  · simp only [actualPoleCorrectionReverse, if_pos h0]
  have hq : 2 ≤ actualHorizontalSq ((actualStereoSwitch s hs ht).symm y) := by
    rw [actual_stereo_reverse_sq_reciprocal s hs ht h0, inv_eq_one_div]
    exact (le_div_iff₀ (actual_horizontal_sq_pos h0)).2 (by linarith)
  rw [actualPoleCorrectionReverse, if_neg h0]
  dsimp only
  rw [χ.one_ge_two _ hq, sub_self, zero_mul]

theorem actual_direct_correction_is_globally_smooth
    (χ : ActualPlateau12) {h : X3 → ℝ}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X3)) :
    ContDiff ℝ ∞ (actualPoleCorrectionDirect χ h) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    have hopen : IsOpen {z | actualHorizontalSq z < 1} :=
      isOpen_lt actual_horizontal_sq_smooth.continuous continuous_const
    have hn : (0 : X3) ∈ {z | actualHorizontalSq z < 1} := by
      change actualHorizontalSq (0 : X3) < 1
      norm_num [actualHorizontalSq]
    have he : actualPoleCorrectionDirect χ h =ᶠ[𝓝 (0 : X3)] (fun _ => 0) := by
      filter_upwards [hopen.mem_nhds hn] with z hz
      exact actual_pole_correction_direct_zero_near_origin χ h hz
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hh' := hh.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0}ᶜ : Set X3) from hx))
    exact (χ.smooth.comp actual_horizontal_sq_smooth).contDiffAt.mul hh'

theorem actual_reverse_correction_is_globally_smooth
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) {h : X3 → ℝ}
    (hh : ContDiffOn ℝ ∞ h ({0}ᶜ : Set X3)) :
    ContDiff ℝ ∞ (actualPoleCorrectionReverse s hs ht χ h) := by
  apply contDiff_iff_contDiffAt.2
  intro y
  by_cases hy : y = 0
  · subst y
    have hopen : IsOpen {z | actualHorizontalSq z < 1/2} :=
      isOpen_lt actual_horizontal_sq_smooth.continuous continuous_const
    have hn : (0 : X3) ∈ {z | actualHorizontalSq z < 1/2} := by
      change actualHorizontalSq (0 : X3) < 1/2
      norm_num [actualHorizontalSq]
    have he : actualPoleCorrectionReverse s hs ht χ h =ᶠ[𝓝 (0 : X3)] (fun _ => 0) := by
      filter_upwards [hopen.mem_nhds hn] with z hz
      exact actual_pole_correction_reverse_zero_near_origin s hs ht χ h hz
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hu : (-(-s))^2 = 1 := by simpa only [neg_neg] using hs
    let F : X3 → X3 := (actualStereoSwitch s hs ht).symm
    have hF : ContDiffAt ℝ ∞ F y := by
      change ContDiffAt ℝ ∞ ((actualStereoSwitch s hs ht).symm : X3 → X3) y
      rw [actual_stereo_switch_reverse_eq s hs ht hu]
      exact actual_stereo_switch_contDiffAt (-s) ht hu hy
    have hFy : F y ≠ 0 := by
      change (actualStereoSwitch s hs ht).symm y ≠ 0
      rw [actual_stereo_switch_reverse_eq s hs ht hu]
      exact actual_stereo_switch_maps_nonzero (-s) ht hu hy
    have hh' := hh.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (show F y ∈ ({0}ᶜ : Set X3) from hFy))
    have hm : ContDiffAt ℝ ∞ (fun z => (1 - χ.f (actualHorizontalSq (F z))) * h (F z)) y :=
      (contDiffAt_const.sub ((χ.smooth.comp actual_horizontal_sq_smooth).contDiffAt.comp y hF)).mul
        (hh'.comp y hF)
    apply hm.congr_of_eventuallyEq
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({0}ᶜ : Set X3) from hy)] with z hz
    exact if_neg hz

theorem actual_cutoff_split_on_true_stereographic_overlap
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (χ : ActualPlateau12) (h : X3 → ℝ) {x : X3} (hx : x ≠ 0) :
    let e := actualStereoSwitch s hs ht
    actualPoleCorrectionDirect χ h x + actualPoleCorrectionReverse s hs ht χ h (e x) = h x := by
  let e := actualStereoSwitch s hs ht
  have hxS : x ∈ e.source := by
    change x ∈ ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).source
    rwa [actual_stereo_transition_source s hs ht]
  have hF : e x ≠ 0 := actual_stereo_switch_maps_nonzero s hs ht hx
  change actualPoleCorrectionDirect χ h x + actualPoleCorrectionReverse s hs ht χ h (e x) = h x
  rw [actualPoleCorrectionDirect, actualPoleCorrectionReverse, if_neg hF]
  change χ.f (actualHorizontalSq x) * h x +
    (1 - χ.f (actualHorizontalSq (e.symm (e x)))) * h (e.symm (e x)) = h x
  rw [e.left_inv hxS]
  ring

#print axioms actual_stereo_switch_sq_reciprocal
#print axioms actual_pole_correction_direct_zero_near_origin
#print axioms actual_pole_correction_reverse_zero_near_origin
#print axioms actual_direct_correction_is_globally_smooth
#print axioms actual_reverse_correction_is_globally_smooth
#print axioms actual_cutoff_split_on_true_stereographic_overlap
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

