import CannasHarness.Chapter30MarkedPicardJointControl

/-! The fixed-clock and time/spatial marked jets now belong to
the literal constructed solution map on a genuine common starting
neighborhood. There is no supplied candidate family. Relative
derivatives at the time endpoints retain the real clock constraint;
on its interior the full marked derivative is unrestricted. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 490000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

section ClosedClockOutputs
variable {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

structure MarkedPicardAtMarkJet (F : X × ℝ → X) (S : Set X) (c : X) : Prop where
  fixedOnClock : ∀ t ∈ I, markedPicardLimit F c t = c
  uniformDisplacement : MarkedChosenUniformDisplacement (markedPicardLimit F) S c
  fixedClock : ∀ t ∈ I, HasFDerivAt (fun p => markedPicardLimit F p t)
    (ContinuousLinearMap.id ℝ X) c
  timeRelative : ∀ t ∈ I, HasFDerivWithinAt
    (fun z : X × ℝ => markedPicardLimit F z.1 z.2)
    (ContinuousLinearMap.fst ℝ X ℝ) ((univ : Set X) ×ˢ I) (c,t)
  interiorClock : ∀ t ∈ J, HasFDerivAt (fun z : X × ℝ => markedPicardLimit F z.1 z.2)
    (ContinuousLinearMap.fst ℝ X ℝ) (c,t)

/-- Output for one literal radius and genuine invariant entry. Both
continuity and the phase action concern the actual Picard evaluations,
not any newly supplied extension or flow family. -/
structure MarkedSelectedClosedClockGerm (R : G →* X ≃L[ℝ] X)
    (F : X × ℝ → X) (D : Set (X × ℝ)) (c : X) (r : ℝ) : Prop where
  ballData : MarkedPicardBallWindow F D c r
  originalBuffer : Metric.closedBall c r ×ˢ K ⊆ D
  entryOpen : IsOpen (markedInvariantCurveEntry R c r)
  centerEntry : c ∈ markedInvariantCurveEntry R c r
  originalSolutions : ∀ p ∈ markedInvariantCurveEntry R c r,
    let γ := markedPicardLimit F p
    γ 0 = p ∧ markedUnitCurveSolves F γ ∧ MapsTo γ I (markedInvariantCurveMargin R c r)
  uniqueSolutions : ∀ p ∈ markedInvariantCurveEntry R c r, ∀ ζ : ℝ → X,
    ζ 0 = p → markedUnitCurveSolves F ζ → EqOn (markedPicardLimit F p) ζ I
  jointContinuous : ContinuousOn (fun z : X × ℝ => markedPicardLimit F z.1 z.2)
    (markedInvariantCurveEntry R c r ×ˢ I)
  phaseEquivariant : ∀ p ∈ markedInvariantCurveEntry R c r, ∀ g : G, ∀ t ∈ I,
    markedPicardLimit F (R g p) t = R g (markedPicardLimit F p t)
  markedJet : MarkedPicardAtMarkJet F (markedInvariantCurveEntry R c r) c

end ClosedClockOutputs

section ActualClosedClockJet
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)

theorem actual_marked_picard_selected_marked_jet
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α) {x : E} (hx : (x,(0:N)) ∈ O)
    {r : ℝ} (W : MarkedPicardBallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) (x,0) r)
    (hOpen : IsOpen (markedInvariantCurveEntry RR (x,0) r))
    (hCenter : (x,(0:N)) ∈ markedInvariantCurveEntry RR (x,0) r) :
    MarkedPicardAtMarkJet (markedRelativeMoserVector B δ α)
      (markedInvariantCurveEntry RR (x,0) r) (x,0) := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  let S := markedInvariantCurveEntry RR c r
  let γ := markedPicardLimit F
  have hB (p : V) (hp : p ∈ S) : p ∈ Metric.closedBall c (r/2) :=
    Metric.ball_subset_closedBall (compactLinearInvariantCore_subset RR _ hp)
  have hSol (p : V) (hp : p ∈ S) : markedUnitCurveSolves F (γ p) :=
    (W.limit_solves_unit (hB p hp)).2.2
  have hStart (p : V) (hp : p ∈ S) : γ p 0 = p :=
    (W.limit_solves_unit (hB p hp)).1
  obtain ⟨hM,hD,hJ⟩ := actual_marked_chosen_evaluation_firstJet ρ η h hx hCenter γ hSol hStart
  have hN : S ∈ 𝓝 c := hOpen.mem_nhds hCenter
  have hS : S ∈ 𝓝[(univ : Set V)] c := by simpa only [nhdsWithin_univ] using hN
  refine ⟨hM,hD,?_,?_,?_⟩
  · intro t ht
    exact (hJ t ht).1.hasFDerivAt hN
  · intro t ht
    have hTime : I ∈ 𝓝[I] t := self_mem_nhdsWithin
    have hProd : S ×ˢ I ∈ 𝓝[(univ : Set V) ×ˢ I] (c,t) := nhdsWithin_prod hS hTime
    exact (hJ t ht).2.mono_of_mem_nhdsWithin hProd
  · intro t ht
    have hTime : J ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hSmall : S ×ˢ J ⊆ S ×ˢ I := Set.prod_mono Subset.rfl Ioo_subset_Icc_self
    have hProd : S ×ˢ I ∈ 𝓝 (c,t) := mem_nhds_prod_iff.2 ⟨S,hN,J,hTime,hSmall⟩
    exact (hJ t (Ioo_subset_Icc_self ht)).2.hasFDerivAt hProd

variable [TopologicalSpace G] [CompactSpace G]

/-- The original signed pencil has an actual closed-clock selected
germ with a jointly Lipschitz evaluation, genuine phase equivariance
and the original marked identity/projection jets. No regularity away
from the marked point beyond the given Lipschitz/continuous assertion
is concluded, and there is no independent starting clock. -/
theorem exists_actual_marked_picard_closed_clock_germ
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    ∃ r : ℝ, MarkedSelectedClosedClockGerm RR (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) (x,0) r := by
  let c : V := (x,0)
  let F := markedRelativeMoserVector B δ α
  obtain ⟨r,hBuffer,W⟩ := exists_actual_marked_picard_ball ρ η h hx
  let S := markedInvariantCurveEntry RR c r
  have hAct : Continuous (fun z : G × V => RR z.1 z.2) :=
    splitLinearRepresentation_continuous ρ η hρ hη
  have hOpen : IsOpen S := compactLinearInvariantCore_isOpen RR _ hAct Metric.isOpen_ball
  have hCenter : c ∈ S := by
    intro g
    have hEq : RR g c = c := by
      change RR g (x,0) = (x,0)
      rw [splitLinearRepresentation_apply,hFix g,map_zero]
    rw [hEq]
    exact Metric.mem_ball_self (half_pos W.radiusPos)
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  have hBound : S ⊆ Metric.closedBall c (r/2) := hBall.trans Metric.ball_subset_closedBall
  have hJoint : ContinuousOn (fun z : V × ℝ => markedPicardLimit F z.1 z.2) (S ×ˢ I) :=
    W.limit_joint_lipschitz.continuousOn.mono (Set.prod_mono hBound Subset.rfl)
  refine ⟨r,⟨W,hBuffer,hOpen,hCenter,?_,?_,hJoint,?_,?_⟩⟩
  · intro p hp
    obtain ⟨h0,_,hODE⟩ := W.limit_solves_unit (hBound hp)
    exact ⟨h0,hODE,actual_marked_picard_invariant_margin ρ η h W hp⟩
  · intro p hp ζ h0 hODE
    exact W.limit_unique_actual (hBall hp) hODE h0
  · intro p hp g t ht
    exact actual_marked_picard_phase_equivariant ρ η h W hp g ht
  · exact actual_marked_picard_selected_marked_jet ρ η h hx W hOpen hCenter

end ActualClosedClockJet
end Cannas.ActualCoisotropicAffine
