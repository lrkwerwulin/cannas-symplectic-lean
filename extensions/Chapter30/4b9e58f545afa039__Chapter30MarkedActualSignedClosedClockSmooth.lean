import CannasHarness.Chapter30MarkedSelectedClockSmooth

/-! The actual original signed Moser pencil supplies the sharp same
invariant entry and its genuine selected Γ. This is smooth within
the closed clock, on the open time interior, and at each fixed clock
in the open spatial variable; there is no time-boundary extension. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

section Regularity
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)

structure MarkedSelectedClosedClockSmooth (F : X × ℝ → X) (S : Set X) : Prop where
  exactJointFirstDerivative : MarkedSelectedJointC1 F S
  closedClock : ContDiffOn ℝ ∞ (markedSelectedClockEvaluation F) (S ×ˢ I)
  interior : ∀ z ∈ S ×ˢ J, ContDiffAt ℝ ∞ (markedSelectedClockEvaluation F) z
  fixedClock : ∀ t ∈ I, ∀ p ∈ S, ContDiffAt ℝ ∞ (fun q => markedPicardLimit F q t) p

theorem MarkedSpatialSmallWindow.selected_closed_clock_smooth_on_open_entry
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2)) :
    MarkedSelectedClosedClockSmooth F S :=
  ⟨W.selected_joint_C1_on_open_entry hS hB,W.selected_clock_contDiffOn_infty_on_open_entry hS hB,
    fun _ hz => W.selected_clock_contDiffAt_interior hS hB hz,
    fun _ ht _ hp => W.selected_fixed_clock_contDiffAt_infty hS hB ht hp⟩

end Regularity

section ActualSigned
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "X" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_closed_clock_gamma_smooth
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set X} {B δ : X → Two} {α : X → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : X := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      MarkedSelectedClosedClockSmooth F (markedInvariantCurveEntry RR c r) ∧
      ∀ p ∈ markedInvariantCurveEntry RR c r, ∀ g : G, ∀ t ∈ I,
        markedPicardLimit F (RR g p) t = RR g (markedPicardLimit F p t) := by
  let c : X := (x,0)
  obtain ⟨r,W,hBuff,hOpen,hCent,_,hPhase⟩ :=
    exists_actual_marked_closed_clock_joint_C1 ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  have hB : S ⊆ Metric.closedBall c (r/2) := hBall.trans Metric.ball_subset_closedBall
  exact ⟨r,W,hBuff,hOpen,hCent,W.selected_closed_clock_smooth_on_open_entry hOpen hB,hPhase⟩

end ActualSigned
end Cannas.ActualCoisotropicAffine
