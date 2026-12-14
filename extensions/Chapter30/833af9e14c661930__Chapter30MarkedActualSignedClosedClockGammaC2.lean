import CannasHarness.Chapter30MarkedActualClosedClockGammaC2
import CannasHarness.Chapter30MarkedActualSignedJointOperatorDerivative

/-! Apply the native C² join to the exact original signed pencil,
on its genuine invariant starting entry and original closed clock.
This is a C² evaluation theorem, not a stronger endpoint
diffeomorphism or C∞ comparison. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 280000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_closed_clock_gamma_C2
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {x : E} (hx : (x,(0:N)) ∈ O) (hFix : ∀ g : G, ρ g x = x) :
    let c : V := (x,0)
    let F := markedRelativeMoserVector B δ α
    let D := markedPencilLocus B δ (markedRadialCore O)
    ∃ r : ℝ, MarkedSpatialSmallWindow F D c r ∧ Metric.closedBall c r ×ˢ K ⊆ D ∧
      IsOpen (markedInvariantCurveEntry RR c r) ∧ c ∈ markedInvariantCurveEntry RR c r ∧
      MarkedSelectedClosedClockC2 F (markedInvariantCurveEntry RR c r) := by
  let c : V := (x,0)
  obtain ⟨r,W,hD,hOpen,hMem,_,_⟩ :=
    exists_actual_marked_closed_clock_joint_operator_derivative ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  exact ⟨r,W,hD,hOpen,hMem,
    W.selected_closed_clock_C2_on_open_entry hOpen (hBall.trans Metric.ball_subset_closedBall)⟩

end Cannas.ActualCoisotropicAffine
