import CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation
import CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Operator.Mul
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace RawActualMarkedInvariantCutoff
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
open CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff

def rotations : Circle→* (ℂ≃L[ℝ]ℂ) := ContinuousLinearEquiv.smulLeft
theorem rotations_continuous : Continuous (fun g : Circle↦(rotations g).toContinuousLinearMap) :=
  (ContinuousLinearMap.mul ℝ ℂ).continuous.comp continuous_subtype_val
def whole : Submodule ℝ ℂ := ⊤
theorem whole_preserved (g : Circle) (w : whole) : rotations g w.val∈whole := trivial

theorem raw_circle_half_turn_real_jet :
    (actualRestrictedLinearNormalRep rotations whole whole_preserved (-(1:Circle))
      (⟨(1:ℂ),trivial⟩ : whole)).val=(-1:ℂ) := by
  rw [actualRestrictedLinearNormalRep_apply]
  change ((-(1:Circle):Circle):ℂ)*(1:ℂ)=-1
  simp

def unitBall : Set ℂ := Metric.ball 0 1

/-- Literal cutoff for the actual nontrivial circle rotation of a
complex slice: it equals one at zero and none of its support
leaks to the point 2 outside the chosen original ball. -/
theorem raw_rotation_cutoff_protected :
    ∃ b : ℂ→ℝ,ContDiff ℝ ∞ b ∧ b 0=1 ∧ b 2=0 ∧
      ∀ v : ℂ,b (-v)=b v := by
  obtain ⟨b,O,K,hb,_hO,hz,_hOK,_hK,hKB,hbK,hOne,_hOInv,hInv⟩ :=
    exists_actualHaarInvariantTransverseCutoff rotations rotations_continuous unitBall
      Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
  refine ⟨b,hb,hOne 0 hz,?_,?_⟩
  · by_contra h
    have hh : (2:ℂ)∈unitBall := hKB (hbK (subset_closure h))
    have hbad : ‖(2:ℂ)‖<1 := mem_ball_zero_iff.mp hh
    norm_num at hbad
  · intro v
    have h := hInv (-(1:Circle)) v
    change b (((-(1:Circle):Circle):ℂ)*v)=b v at h
    simpa using h

def space : Opens ℂ := ⊤
def center : space := ⟨0,trivial⟩
abbrev D0 := EuclideanSpace ℝ (Fin 1)
abbrev Marked := Circle×space
local notation "I" => (𝓡 1)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => (((I).prod (IC)).prod IR)

/-- The clock plateau is exactly one at t=1 for every point of the
actual compact stock circle zero orbit, and has no support at t=3. -/
theorem raw_marked_spacetime_clock_guards :
    ∃ b : ℂ→ℝ,
      let c : Marked×ℝ→ℝ := fun q↦b q.1.2.val*actualMarkedClockBump q.2
      ContMDiff IP IR ∞ c ∧ IsCompact (tsupport c) ∧
      ∀ l : Circle,c ((l,center),1)=1 ∧ c ((l,center),3)=0 := by
  obtain ⟨b,O,_hO,hzO,_hOV,_hOInv,_hbInv,hc,hK,hs,hone⟩ :=
    exists_actualMarkedCompactSpacetimeCutoff (D:=D0) (L:=Circle)
      rotations rotations_continuous space center rfl univ isOpen_univ (mem_univ _)
  refine ⟨b,hc,hK,?_⟩
  intro l
  refine ⟨hone ((l,center),1) hzO ⟨by norm_num,by norm_num⟩,?_⟩
  by_contra h
  have h3 := (hs (subset_closure h)).2.2
  norm_num at h3

end RawActualMarkedInvariantCutoff

#print axioms CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation.actualRestrictedLinearNormalRep
#print axioms CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation.actualRestrictedLinearNormalRep_apply
#print axioms CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation.actualRestrictedLinearNormalRep_norm_sub_le
#print axioms CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation.actualRestrictedLinearNormalRep_continuous
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalCoord
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalSquare_eq_norm_sq
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalSquare_contDiff
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalSquare_invariant
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalCutoff_contDiff
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalCutoff_invariant
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalCutoff_one
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.actualHaarNormalCutoff_support
#print axioms CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff.exists_actualHaarInvariantTransverseCutoff
#print axioms CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff.actualMarkedClockBump_one
#print axioms CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff.actualMarkedClockBump_support_buffer
#print axioms CannasHarness.Chapter28ActualMarkedCompactSpacetimeCutoff.exists_actualMarkedCompactSpacetimeCutoff
#print axioms RawActualMarkedInvariantCutoff.raw_circle_half_turn_real_jet
#print axioms RawActualMarkedInvariantCutoff.raw_rotation_cutoff_protected
#print axioms RawActualMarkedInvariantCutoff.raw_marked_spacetime_clock_guards
