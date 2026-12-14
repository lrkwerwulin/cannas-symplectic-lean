import CannasHarness.Chapter30MarkedActualSecondSpatialDerivative

/-! Apply the genuine identification on the actual signed pencil's
original invariant entry. This identifies the second spatial
derivative at every fixed clock, not its continuity or joint C². -/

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
local notation "I" => (Icc (0 : ℝ) 1)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_fixed_clock_second_spatial_derivative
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
      MarkedSelectedJointC1 F (markedInvariantCurveEntry RR c r) ∧
      ∀ p ∈ markedInvariantCurveEntry RR c r, ∀ t ∈ I,
        HasFDerivAt (fun q => markedSelectedVariationalOperator F q t)
          (markedSelectedSecondVariationalOperator F p t) p ∧
        HasFDerivAt (fderiv ℝ (fun q => markedPicardLimit F q t))
          (markedSelectedSecondVariationalOperator F p t) p := by
  let c : V := (x,0)
  obtain ⟨r,W,hD,hOpen,hMem,hC1,_⟩ :=
    exists_actual_marked_second_variational_operator ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  refine ⟨r,W,hD,hOpen,hMem,hC1,?_⟩
  intro p hp t ht
  exact ⟨W.selected_operator_hasFDerivAt (hBall hp) ht,W.selected_fderiv_hasFDerivAt (hBall hp) ht⟩

end Cannas.ActualCoisotropicAffine
