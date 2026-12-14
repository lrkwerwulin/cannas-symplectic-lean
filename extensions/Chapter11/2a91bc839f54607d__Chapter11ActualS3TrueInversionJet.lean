import CannasHarness.Chapter11ActualS3StereographicOverlap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The derivative of the actual two-chart transition (not an extension
through the missing origin); its inverse is the actual reverse chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3850000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Set Filter Function
open scoped ContDiff Topology BigOperators
open Ch11ActualS3Stereo

def actualStereoSwitch (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) :
    OpenPartialHomeomorph X3 X3 :=
  (actualStereo s hs).symm.trans (actualStereo (-s) ht)

def actualSqDerivative (x : X3) : X3 →L[ℝ] ℝ :=
  ∑ i : Fin 3, (2 * x i) • ContinuousLinearMap.proj i

theorem actual_stereo_horizontal_sq_has_fderiv (x : X3) :
    HasFDerivAt actualHorizontalSq (actualSqDerivative x) x := by
  unfold actualHorizontalSq actualSqDerivative
  refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) ?_
  intro i _
  have h := (ContinuousLinearMap.proj i : X3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  change HasFDerivAt (fun z : X3 => z i) (ContinuousLinearMap.proj i) x at h
  simpa only [Nat.reduceSub, pow_one, two_nsmul, two_mul] using h.pow 2

theorem actual_stereo_horizontal_sq_derivative_value (x v : X3) :
    actualSqDerivative x v = 2 * ∑ i : Fin 3, x i * v i := by
  simp only [actualSqDerivative, sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, Finset.mul_sum, mul_assoc]

def actualInversionJet (x : X3) : X3 →L[ℝ] X3 :=
  (actualHorizontalSq x)⁻¹ • ContinuousLinearMap.id ℝ X3 +
    ((-(actualHorizontalSq x ^ 2)⁻¹) • actualSqDerivative x).smulRight x

theorem actual_inversion_true_fderiv {x : X3} (hx : x ≠ 0) :
    HasFDerivAt actualInversion (actualInversionJet x) x := by
  have hq := ne_of_gt (actual_horizontal_sq_pos hx)
  have hinv := (hasDerivAt_inv hq).comp_hasFDerivAt x (actual_stereo_horizontal_sq_has_fderiv x)
  exact hinv.smul (hasFDerivAt_id x)

theorem actual_stereo_switch_eq_eventually_inversion (s : ℝ) (hs : s^2 = 1)
    (ht : (-s)^2 = 1) {x : X3} (hx : x ≠ 0) :
    (actualStereoSwitch s hs ht : X3 → X3) =ᶠ[𝓝 x] actualInversion := by
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0}ᶜ : Set X3) from hx)]
    with y hy
  exact actual_stereo_opposite_transition s hs ht y hy

theorem actual_stereo_switch_true_fderiv (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) :
    HasFDerivAt (actualStereoSwitch s hs ht : X3 → X3) (actualInversionJet x) x :=
  (actual_inversion_true_fderiv hx).congr_of_eventuallyEq
    (actual_stereo_switch_eq_eventually_inversion s hs ht hx)

theorem actual_stereo_switch_explicit_jet (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) (v : X3) :
    fderiv ℝ (actualStereoSwitch s hs ht : X3 → X3) x v =
      (actualHorizontalSq x)⁻¹ • v -
        ((2 * ∑ i : Fin 3, x i * v i) / (actualHorizontalSq x)^2) • x := by
  rw [(actual_stereo_switch_true_fderiv s hs ht hx).fderiv]
  simp only [actualInversionJet, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, actual_stereo_horizontal_sq_derivative_value]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

theorem actual_stereo_switch_contDiffAt (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (actualStereoSwitch s hs ht : X3 → X3) x := by
  exact (actual_inversion_smooth_punctured.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0}ᶜ : Set X3) from hx))).congr_of_eventuallyEq
    (actual_stereo_switch_eq_eventually_inversion s hs ht hx)

theorem actual_stereo_switch_maps_nonzero (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) : actualStereoSwitch s hs ht x ≠ 0 := by
  rw [show actualStereoSwitch s hs ht x = actualInversion x from
    actual_stereo_opposite_transition s hs ht x hx]
  exact actual_inversion_nonzero hx

theorem actual_stereo_switch_jet_reverse_comp (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) :
    let e := actualStereoSwitch s hs ht
    (fderiv ℝ (e.symm : X3 → X3) (e x)).comp (fderiv ℝ (e : X3 → X3) x) =
      ContinuousLinearMap.id ℝ X3 := by
  let e := actualStereoSwitch s hs ht
  have hts : (-(-s))^2 = 1 := by simpa only [neg_neg] using hs
  have hrev : e.symm = actualStereoSwitch (-s) ht hts := by
    unfold e actualStereoSwitch
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    simp only [neg_neg]
  have hxS : x ∈ e.source := by
    change x ∈ ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).source
    rwa [actual_stereo_transition_source s hs ht]
  have hId : ((e.symm : X3 → X3) ∘ (e : X3 → X3)) =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hxS] with y hy
    exact e.left_inv hy
  have hd : DifferentiableAt ℝ (e : X3 → X3) x :=
    (actual_stereo_switch_true_fderiv s hs ht hx).differentiableAt
  have hd' : DifferentiableAt ℝ (e.symm : X3 → X3) (e x) := by
    rw [hrev]
    exact (actual_stereo_switch_true_fderiv (-s) ht hts
      (actual_stereo_switch_maps_nonzero s hs ht hx)).differentiableAt
  change (fderiv ℝ (e.symm : X3→X3) (e x)).comp (fderiv ℝ (e : X3→X3) x) = _
  rw [← fderiv_comp x hd' hd, hId.fderiv_eq, fderiv_id]

theorem actual_stereo_switch_jet_forward_comp (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    {x : X3} (hx : x ≠ 0) :
    let e := actualStereoSwitch s hs ht
    (fderiv ℝ (e : X3 → X3) x).comp (fderiv ℝ (e.symm : X3 → X3) (e x)) =
      ContinuousLinearMap.id ℝ X3 := by
  let e := actualStereoSwitch s hs ht
  have hts : (-(-s))^2 = 1 := by simpa only [neg_neg] using hs
  have hrev : e.symm = actualStereoSwitch (-s) ht hts := by
    unfold e actualStereoSwitch
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
    simp only [neg_neg]
  have hxS : x ∈ e.source := by
    change x ∈ ((actualStereo s hs).symm.trans (actualStereo (-s) ht)).source
    rwa [actual_stereo_transition_source s hs ht]
  have hh := actual_stereo_switch_jet_reverse_comp (-s) ht hts
    (x := e x) (actual_stereo_switch_maps_nonzero s hs ht hx)
  change
    (fderiv ℝ ((actualStereoSwitch (-s) ht hts).symm : X3 → X3)
      (actualStereoSwitch (-s) ht hts (e x))).comp
      (fderiv ℝ (actualStereoSwitch (-s) ht hts : X3 → X3) (e x)) = _ at hh
  rw [← hrev, OpenPartialHomeomorph.symm_symm, e.left_inv hxS] at hh
  exact hh

#print axioms actual_stereo_horizontal_sq_has_fderiv
#print axioms actual_stereo_switch_true_fderiv
#print axioms actual_stereo_switch_explicit_jet
#print axioms actual_stereo_switch_contDiffAt
#print axioms actual_stereo_switch_jet_reverse_comp
#print axioms actual_stereo_switch_jet_forward_comp
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates

