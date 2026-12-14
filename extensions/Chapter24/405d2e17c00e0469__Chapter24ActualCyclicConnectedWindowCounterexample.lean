import CannasHarness.Chapter24ActualCyclicFiberIndependence
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A connected open Darboux domain can have disconnected vertical
fibres. On such a domain vanishing of the indicated partial need not
produce a globally well-defined reduced Hamiltonian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch24ActualCyclic

private abbrev X := Coordinates ℝ

private def retainedX : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private def cyclicX : X →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private def bridge : Set X := {z | 1 < retainedX z}
private def negativeRail : Set X := {z | cyclicX z < 0}
private def positiveRail : Set X := {z | 0 < cyclicX z}

def connectedSlitWindow : Set (Coordinates ℝ) := (bridge ∪ negativeRail) ∪ positiveRail

private theorem bridge_open : IsOpen bridge := isOpen_lt continuous_const retainedX.continuous
private theorem negativeRail_open : IsOpen negativeRail := isOpen_lt cyclicX.continuous continuous_const
private theorem positiveRail_open : IsOpen positiveRail := isOpen_lt continuous_const cyclicX.continuous

theorem connectedSlitWindow_open : IsOpen connectedSlitWindow :=
  (bridge_open.union negativeRail_open).union positiveRail_open

theorem connectedSlitWindow_connected : IsConnected connectedSlitWindow := by
  have hb : IsPreconnected bridge :=
    (convex_halfSpace_gt retainedX.toLinearMap.isLinear 1).isPreconnected
  have hneg : IsPreconnected negativeRail :=
    (convex_halfSpace_lt cyclicX.toLinearMap.isLinear 0).isPreconnected
  have hpos : IsPreconnected positiveRail :=
    (convex_halfSpace_gt cyclicX.toLinearMap.isLinear 0).isPreconnected
  let zneg : X := ((2,-1),(0,0))
  let zpos : X := ((2,1),(0,0))
  have hbneg : zneg ∈ bridge := by change (1:ℝ) < 2; norm_num
  have hbpos : zpos ∈ bridge := by change (1:ℝ) < 2; norm_num
  have hnneg : zneg ∈ negativeRail := by change (-1:ℝ) < 0; norm_num
  have hppos : zpos ∈ positiveRail := by change (0:ℝ) < 1; norm_num
  refine ⟨⟨zneg,Or.inl (Or.inl hbneg)⟩,?_⟩
  exact (hb.union zneg hbneg hnneg hneg).union zpos (Or.inl hbpos) hppos hpos

private def cutoff (r : ℝ) : ℝ := Real.smoothTransition (1-r)

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem cutoff_zero_of_bridge {z : X} (hz : z ∈ bridge) : cutoff (retainedX z) = 0 := by
  rw [cutoff,Real.smoothTransition.zero_of_nonpos]
  change 1 < retainedX z at hz
  exact sub_nonpos.mpr hz.le

def slitHamiltonian (z : Coordinates ℝ) : ℝ :=
  if 0 < cyclicX z then cutoff (retainedX z) else 0

private theorem positiveModel_fderiv_position (z : X) :
    fderiv ℝ (cutoff ∘ retainedX) z (positionDirection : X) = 0 := by
  have hf : HasFDerivAt cutoff (fderiv ℝ cutoff (retainedX z)) (retainedX z) :=
    (cutoff_smooth.differentiable (by simp) (retainedX z)).hasFDerivAt
  rw [(hf.comp z retainedX.hasFDerivAt).fderiv]
  change fderiv ℝ cutoff (retainedX z) (retainedX (positionDirection : X)) = 0
  rw [show retainedX (positionDirection : X) = 0 from rfl,map_zero]

private theorem slitHamiltonian_models (z : X) (hz : z ∈ connectedSlitWindow) :
    ∃ m : X → ℝ, ContDiff ℝ ∞ m ∧ slitHamiltonian =ᶠ[𝓝 z] m ∧
      fderiv ℝ m z (positionDirection : X) = 0 := by
  rcases hz with (h | h) | h
  · refine ⟨fun _ => 0,contDiff_const,?_,by simp⟩
    filter_upwards [bridge_open.mem_nhds h] with w hw
    unfold slitHamiltonian
    simp [cutoff_zero_of_bridge hw]
  · refine ⟨fun _ => 0,contDiff_const,?_,by simp⟩
    filter_upwards [negativeRail_open.mem_nhds h] with w hw
    have hh : cyclicX w < 0 := hw
    simp [slitHamiltonian,not_lt_of_ge hh.le]
  · refine ⟨cutoff ∘ retainedX,cutoff_smooth.comp retainedX.contDiff,?_,
      positiveModel_fderiv_position z⟩
    filter_upwards [positiveRail_open.mem_nhds h] with w hw
    have hh : 0 < cyclicX w := hw
    simp [slitHamiltonian,hh]

theorem slitHamiltonian_smooth : ContDiffOn ℝ ∞ slitHamiltonian connectedSlitWindow := by
  intro z hz
  obtain ⟨m,hm,he,_⟩ := slitHamiltonian_models z hz
  exact (hm.contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt

theorem slitHamiltonian_partial_zero (z : X) (hz : z ∈ connectedSlitWindow) :
    fderiv ℝ slitHamiltonian z (positionDirection : X) = 0 := by
  obtain ⟨m,_,he,hd⟩ := slitHamiltonian_models z hz
  rwa [he.fderiv_eq]

theorem connectedSlitWindow_no_reduced_function_at_zero :
    ¬ ∃ h : ℝ × ℝ → ℝ, ∀ (r : ℝ × ℝ) (a : ℝ), insertPosition r a 0 ∈ connectedSlitWindow →
      slitHamiltonian (insertPosition r a 0) = h r := by
  rintro ⟨h,hh⟩
  have hn : insertPosition (0,0) (-1) 0 ∈ connectedSlitWindow :=
    Or.inl (Or.inr (show (-1:ℝ) < 0 by norm_num))
  have hp : insertPosition (0,0) 1 0 ∈ connectedSlitWindow :=
    Or.inr (show (0:ℝ) < 1 by norm_num)
  have hneg := hh (0,0) (-1) hn
  have hpos := hh (0,0) 1 hp
  change (if 0 < (-1:ℝ) then cutoff 0 else 0) = h (0,0) at hneg
  change (if 0 < (1:ℝ) then cutoff 0 else 0) = h (0,0) at hpos
  norm_num [cutoff,Real.smoothTransition.one] at hneg hpos
  linarith

#print axioms connectedSlitWindow_connected
#print axioms connectedSlitWindow_open
#print axioms slitHamiltonian_smooth
#print axioms slitHamiltonian_partial_zero
#print axioms connectedSlitWindow_no_reduced_function_at_zero
end CannasHarness.Smooth.Ch24ActualCyclic
