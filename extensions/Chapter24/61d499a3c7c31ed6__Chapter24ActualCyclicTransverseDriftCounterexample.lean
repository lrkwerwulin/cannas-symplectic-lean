import CannasHarness.Chapter24ActualDarbouxReductionRows
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Cannas §24.2 scope: an actual connected phase patch can fail to
determine the discarded velocity even on a level where the reduced
Hamiltonian is a genuine smooth function. The bridge of this patch
runs in the last momentum, not a retained coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Filter
open scoped ContDiff Topology

namespace CannasHarness.Chapter24ActualCyclicTransverseDriftCounterexample
open Chapter24ActualDarbouxReductionRows

variable {n : ℕ}

private def cyclicCLM : Full n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (N n) ℝ).comp
    (ContinuousLinearMap.fst ℝ (N n × ℝ) (N n × ℝ))

private def momentumCLM : Full n →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (N n) ℝ).comp
    (ContinuousLinearMap.snd ℝ (N n × ℝ) (N n × ℝ))

private def upperBridge : Set (Full n) := {z | 3 < momentumCLM z}
private def leftRail : Set (Full n) := {z | cyclicCLM z < 0}
private def rightRail : Set (Full n) := {z | 0 < cyclicCLM z}

/-- A neighboring high *momentum* joins the two rails; no finite-level
component is silently identified with the whole patch. -/
def transverseSlit (n : ℕ) : Set (Full n) := (upperBridge ∪ leftRail) ∪ rightRail

private theorem bridge_open : IsOpen (upperBridge : Set (Full n)) :=
  isOpen_lt continuous_const momentumCLM.continuous

private theorem left_open : IsOpen (leftRail : Set (Full n)) :=
  isOpen_lt cyclicCLM.continuous continuous_const

private theorem right_open : IsOpen (rightRail : Set (Full n)) :=
  isOpen_lt continuous_const cyclicCLM.continuous

theorem transverseSlit_open_pathConnected (n : ℕ) :
    IsOpen (transverseSlit n) ∧ IsPathConnected (transverseSlit n) := by
  let l : Full n := fixedSlice (-1) 4 0
  let r : Full n := fixedSlice 1 4 0
  have hbL : l ∈ upperBridge := by change (3 : ℝ) < 4; norm_num
  have hbR : r ∈ upperBridge := by change (3 : ℝ) < 4; norm_num
  have hl : l ∈ leftRail := by change (-1 : ℝ) < 0; norm_num
  have hr : r ∈ rightRail := by change (0 : ℝ) < 1; norm_num
  have hB := (convex_halfSpace_gt (momentumCLM : Full n →L[ℝ] ℝ).toLinearMap.isLinear 3)
    |>.isPathConnected ⟨l,hbL⟩
  have hL := (convex_halfSpace_lt (cyclicCLM : Full n →L[ℝ] ℝ).toLinearMap.isLinear 0)
    |>.isPathConnected ⟨l,hl⟩
  have hR := (convex_halfSpace_gt (cyclicCLM : Full n →L[ℝ] ℝ).toLinearMap.isLinear 0)
    |>.isPathConnected ⟨r,hr⟩
  exact ⟨(bridge_open.union left_open).union right_open,
    (hB.union hL ⟨l,hbL,hl⟩).union hR ⟨r,Or.inl hbR,hr⟩⟩

theorem transverseSlit_actual_fiber (r : Reduced n) (c : ℝ) :
    {a : ℝ | fixedSlice a c r ∈ transverseSlit n} = if 3 < c then univ else {a | a ≠ 0} := by
  ext a
  change ((3 < c ∨ a < 0) ∨ 0 < a) ↔ a ∈ (if 3 < c then univ else {s | s ≠ 0})
  by_cases h : 3 < c
  · simp [h]
  · simp only [h,false_or,if_false,mem_setOf_eq]
    exact ⟨fun e => e.elim ne_of_lt ne_of_gt,lt_or_gt_of_ne⟩

theorem transverseSlit_fixed_base_and_disconnected_fibers (r : Reduced n) (c : ℝ) (hc : c ≤ 3) :
    (∃ a, fixedSlice a c r ∈ transverseSlit n) ∧
      ¬ IsPreconnected {a : ℝ | fixedSlice a c r ∈ transverseSlit n} := by
  rw [transverseSlit_actual_fiber r c,if_neg (not_lt_of_ge hc)]
  refine ⟨⟨1,?_⟩,?_⟩
  · exact Or.inr (show (0 : ℝ) < 1 by norm_num)
  · intro h
    have hm : (-1 : ℝ) ∈ {a : ℝ | a ≠ 0} := by norm_num
    have hp : (1 : ℝ) ∈ {a : ℝ | a ≠ 0} := by norm_num
    have hzero : (0 : ℝ) ∈ uIcc (-1) 1 := by norm_num [uIcc]
    exact (h.ordConnected.uIcc_subset hm hp hzero) rfl

private def transverseBranch (c : ℝ) : ℝ := c * Real.smoothTransition (3-c)

def transverseSlitHamiltonian (z : Full n) : ℝ :=
  if 0 < cyclicCLM z then transverseBranch (momentumCLM z) else 0

private theorem branch_smooth : ContDiff ℝ ∞ transverseBranch := by
  unfold transverseBranch
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private theorem branch_zero {c : ℝ} (hc : 3 < c) : transverseBranch c = 0 := by
  rw [transverseBranch,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hc.le),mul_zero]

private theorem branch_eq_identity {c : ℝ} (hc : c < 2) : transverseBranch c = c := by
  unfold transverseBranch
  rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one]

private theorem transverseSlit_local_momentum_model (z : Full n) (hz : z ∈ transverseSlit n) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ transverseSlitHamiltonian =ᶠ[𝓝 z] F ∘ momentumCLM := by
  rcases hz with (hz | hz) | hz
  · refine ⟨fun _ => 0,contDiff_const,?_⟩
    filter_upwards [bridge_open.mem_nhds hz] with w hw
    have h : 3 < momentumCLM w := hw
    simp [transverseSlitHamiltonian,branch_zero h]
  · refine ⟨fun _ => 0,contDiff_const,?_⟩
    filter_upwards [left_open.mem_nhds hz] with w hw
    have h : ¬ 0 < cyclicCLM w := not_lt_of_ge (show cyclicCLM w < 0 from hw).le
    simp [transverseSlitHamiltonian,h]
  · refine ⟨transverseBranch,branch_smooth,?_⟩
    filter_upwards [right_open.mem_nhds hz] with w hw
    have h : 0 < cyclicCLM w := hw
    simp [transverseSlitHamiltonian,h]

theorem transverseSlitHamiltonian_smooth_cyclic (n : ℕ) :
    ContDiffOn ℝ ∞ (transverseSlitHamiltonian : Full n → ℝ) (transverseSlit n) ∧
      ∀ z ∈ transverseSlit n, fderiv ℝ transverseSlitHamiltonian z (lastPosition : Full n) = 0 := by
  refine ⟨?_,?_⟩
  · intro z hz
    obtain ⟨F,hF,he⟩ := transverseSlit_local_momentum_model z hz
    exact ((hF.comp momentumCLM.contDiff).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  · intro z hz
    obtain ⟨F,hF,he⟩ := transverseSlit_local_momentum_model z hz
    have hD := ((hF.differentiable (by simp) (momentumCLM z)).hasFDerivAt).comp z momentumCLM.hasFDerivAt
    rw [he.fderiv_eq,hD.fderiv]
    change fderiv ℝ F (momentumCLM z) (momentumCLM (lastPosition : Full n)) = 0
    rw [show momentumCLM (lastPosition : Full n) = 0 from rfl,map_zero]

theorem leftRail_original_value_and_drift (r : Reduced n) (a c : ℝ) (ha : a < 0) :
    transverseSlitHamiltonian (fixedSlice a c r) = 0 ∧
      fderiv ℝ transverseSlitHamiltonian (fixedSlice a c r) (lastMomentum : Full n) = 0 := by
  let z := fixedSlice a c r
  have hm : z ∈ leftRail := ha
  have e : transverseSlitHamiltonian =ᶠ[𝓝 z] (fun _ : Full n => 0) := by
    filter_upwards [left_open.mem_nhds hm] with w hw
    have h : ¬ 0 < cyclicCLM w := not_lt_of_ge (show cyclicCLM w < 0 from hw).le
    simp [transverseSlitHamiltonian,h]
  refine ⟨e.eq_of_nhds,?_⟩
  change fderiv ℝ transverseSlitHamiltonian z (lastMomentum : Full n) = 0
  rw [e.fderiv_eq,fderiv_const_apply]
  rfl

theorem lowRightRail_original_value_and_drift (r : Reduced n) (a c : ℝ) (ha : 0 < a) (hc : c < 2) :
    transverseSlitHamiltonian (fixedSlice a c r) = c ∧
      fderiv ℝ transverseSlitHamiltonian (fixedSlice a c r) (lastMomentum : Full n) = 1 := by
  let z := fixedSlice a c r
  have hm : z ∈ rightRail := ha
  have hO : IsOpen {w : Full n | momentumCLM w < 2} :=
    isOpen_lt momentumCLM.continuous continuous_const
  have hc' : z ∈ {w : Full n | momentumCLM w < 2} := hc
  have e : transverseSlitHamiltonian =ᶠ[𝓝 z] momentumCLM := by
    filter_upwards [right_open.mem_nhds hm,hO.mem_nhds hc'] with w hw hwm
    have h : 0 < cyclicCLM w := hw
    have hx : momentumCLM w < 2 := hwm
    simp [transverseSlitHamiltonian,h,branch_eq_identity hx]
  refine ⟨e.eq_of_nhds,?_⟩
  rw [e.fderiv_eq,momentumCLM.hasFDerivAt.fderiv]
  rfl

/-- The zero-level Hamiltonian is literally constant on the actual
level, so its reduced Hamiltonian is the smooth zero function. -/
theorem zeroSlit_hamiltonian_value (r : Reduced n) (a : ℝ)
    (h : fixedSlice a 0 r ∈ transverseSlit n) :
    transverseSlitHamiltonian (fixedSlice a 0 r) = 0 := by
  rcases h with (h | h) | h
  · change (3 : ℝ) < 0 at h
    norm_num at h
  · exact (leftRail_original_value_and_drift r a 0 h).1
  · exact (lowRightRail_original_value_and_drift r a 0 h (by norm_num)).1

/-- At each lower level the actual Hamiltonian values descend to any
function at all exactly at c=0. No regularity of a possible factor is
assumed in proving non-descent. -/
theorem lowerSlit_hamiltonian_descends_iff_zero (n : ℕ) (c : ℝ) (hc : c < 2) :
    (∃ K : Reduced n → ℝ,
      ∀ r a, fixedSlice a c r ∈ transverseSlit n → K r = transverseSlitHamiltonian (fixedSlice a c r)) ↔
        c = 0 := by
  constructor
  · rintro ⟨K,hK⟩
    have hl : fixedSlice (-1) c (0 : Reduced n) ∈ transverseSlit n :=
      Or.inl (Or.inr (show (-1 : ℝ) < 0 by norm_num))
    have hr : fixedSlice 1 c (0 : Reduced n) ∈ transverseSlit n :=
      Or.inr (show (0 : ℝ) < 1 by norm_num)
    have e₁ := (hK 0 (-1) hl).trans (leftRail_original_value_and_drift (0 : Reduced n) (-1) c
      (by norm_num)).1
    have e₂ := (hK 0 1 hr).trans (lowRightRail_original_value_and_drift (0 : Reduced n) 1 c
      (by norm_num) hc).1
    exact e₂.symm.trans e₁
  · rintro rfl
    exact ⟨fun _ => 0, fun r a h => (zeroSlit_hamiltonian_value r a h).symm⟩

/-- No function whatsoever on retained points can recover the true
last-momentum derivative at any lower level, including c=0. -/
theorem lowerSlit_no_intrinsic_discarded_drift (n : ℕ) (c : ℝ) (hc : c < 2) :
    ¬ ∃ V : Reduced n → ℝ, ∀ r a, fixedSlice a c r ∈ transverseSlit n →
      V r = fderiv ℝ transverseSlitHamiltonian (fixedSlice a c r) (lastMomentum : Full n) := by
  rintro ⟨V,hV⟩
  have hl : fixedSlice (-1) c (0 : Reduced n) ∈ transverseSlit n :=
    Or.inl (Or.inr (show (-1 : ℝ) < 0 by norm_num))
  have hr : fixedSlice 1 c (0 : Reduced n) ∈ transverseSlit n :=
    Or.inr (show (0 : ℝ) < 1 by norm_num)
  have e₁ := (hV 0 (-1) hl).trans (leftRail_original_value_and_drift (0 : Reduced n) (-1) c
    (by norm_num)).2
  have e₂ := (hV 0 1 hr).trans (lowRightRail_original_value_and_drift (0 : Reduced n) 1 c
    (by norm_num) hc).2
  exact zero_ne_one (e₁.symm.trans e₂)

#print axioms transverseSlit_open_pathConnected
#print axioms transverseSlit_actual_fiber
#print axioms transverseSlit_fixed_base_and_disconnected_fibers
#print axioms transverseSlitHamiltonian_smooth_cyclic
#print axioms leftRail_original_value_and_drift
#print axioms lowRightRail_original_value_and_drift
#print axioms zeroSlit_hamiltonian_value
#print axioms lowerSlit_hamiltonian_descends_iff_zero
#print axioms lowerSlit_no_intrinsic_discarded_drift
end CannasHarness.Chapter24ActualCyclicTransverseDriftCounterexample
