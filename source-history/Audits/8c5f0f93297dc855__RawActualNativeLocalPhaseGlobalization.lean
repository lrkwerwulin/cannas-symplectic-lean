import CannasHarness.Chapter28ActualCompactMomentSaturation
import CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace RawActualNativeLocalPhaseGlobalization
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization

/-- Use the literal two-point fiber of squaring at 1 in a compact
closed interval. Its whole fiber lies in the actual given open set. -/
theorem raw_squaring_two_fiber_neighborhood :
    ∃ U : Set ℝ,IsOpen U ∧ (1:ℝ)∈U ∧
      ∀ x : Icc (-2:ℝ) 2, (x:ℝ)^2∈U → (x:ℝ)≠0 := by
  letI : CompactSpace (Icc (-2:ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ (x : Icc (-2:ℝ) 2) := (x:ℝ)^2
  let W := (Subtype.val : Icc (-2:ℝ) 2→ℝ) ⁻¹' ({0}:Set ℝ)ᶜ
  have hW : IsOpen W := isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  have hf : μ ⁻¹' ({1}:Set ℝ)⊆W := by
    intro x hx h0
    have hx' : (x:ℝ)^2=1 := hx
    have hz : (x:ℝ)=0 := h0
    simp [hz] at hx'
  obtain ⟨U,hU,hq,hSat⟩ :=
    exists_actualMomentSaturatedOpenNeighborhood μ (continuous_subtype_val.pow 2) W hW 1 hf
  exact ⟨U,hU,hq,fun x hx h0↦hSat hx (mem_singleton_iff.mpr h0)⟩

abbrev H := Unit→ℝ
abbrev T := Unit→Circle
abbrev Y := T×H

local instance actualHeightRotation : MulAction T Y where
  smul a y := (a*y.1,y.2)
  one_smul y := Prod.ext (one_mul y.1) rfl
  mul_smul a b y := Prod.ext (mul_assoc a b y.1) rfl

/-- The genuine torus×height model, with actual nontrivial half turn
as the relative phase. A fixed branch is not assumed by the theorem. -/
theorem raw_actual_halfTurn_global_phase :
    ∃ a : H→T,(∀ k,ContDiff ℝ ∞ (fun q↦(a q k:ℂ))) ∧
      (∀ y : Y, ((fun (_ : Unit)↦Circle.exp Real.pi),y.2) =
        a y.2 • (((1:T),y.2) : Y)) := by
  let c : T := fun _↦Circle.exp Real.pi
  let ν : Y→H := Prod.snd
  let F : Y→Y := fun y↦c•y
  have hLoc (q : H) (_ : q∈(univ:Set H)∩univ) :
      Nonempty (ActualRelativeLocalPhase ν F univ univ q) := by
    refine ⟨⟨univ,isOpen_univ,mem_univ _,subset_rfl,fun _↦c,?_,?_⟩⟩
    · intro k
      exact contDiff_const.contDiffOn
    · exact fun _ _↦rfl
  obtain ⟨a,hA,hE⟩ := exists_actualRelativePhase_on_entireOverlap ν F univ univ
    convex_univ (by simp) (fun q _↦⟨(1,q),rfl⟩)
    (fun y _ a b h↦mul_right_cancel (congrArg Prod.fst h)) (fun _↦mem_univ _) hLoc
  refine ⟨a,fun k↦contDiffOn_univ.mp (by simpa only [univ_inter] using hA k),?_⟩
  intro y
  have e := hE ((1:T),y.2) (mem_univ _)
  change (c*(1:T),y.2)=a y.2 • (((1:T),y.2) : Y) at e
  simpa only [mul_one] using e
end RawActualNativeLocalPhaseGlobalization

#print axioms CannasHarness.Chapter28ActualCompactMomentSaturation.exists_actualMomentSaturatedOpenNeighborhood
#print axioms CannasHarness.Chapter28ActualCompactMomentSaturation.exists_actualCommonMomentSaturatedOpenNeighborhood
#print axioms CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization.ActualRelativeLocalPhase
#print axioms CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization.actualRelativeLocalPhases_agree
#print axioms CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization.exists_actualRelativePhase_on_entireOverlap
#print axioms CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives.actualOpenMomentTransition
#print axioms CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives.actualOpenMomentTransition_apply_on_chart
#print axioms CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives.exists_actual_global_native_symplectic_moment_glue_of_local_phase_representatives
#print axioms RawActualNativeLocalPhaseGlobalization.raw_squaring_two_fiber_neighborhood
#print axioms RawActualNativeLocalPhaseGlobalization.raw_actual_halfTurn_global_phase
