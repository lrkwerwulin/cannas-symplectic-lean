import CannasHarness.Chapter30MarkedActualJointFirstDerivative

/-! Actual joint C¹ regularity for the selected signed original
Moser trajectories on one genuine (possibly smaller) invariant
entry. The time endpoints are handled within the closed clock;
the derivative is unrestricted on the real open interior. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 390000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

section Germ
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)

structure MarkedSelectedJointC1 (F : X × ℝ → X) (S : Set X) : Prop where
  operatorContinuous : ContinuousOn (fun z : X × ℝ => markedSelectedVariationalOperator F z.1 z.2)
    (S ×ˢ I)
  closedClockC1 : ContDiffOn ℝ 1 (markedSelectedClockEvaluation F) (S ×ˢ I)
  closedClockDerivative : ∀ z ∈ S ×ˢ I,
    HasFDerivWithinAt (markedSelectedClockEvaluation F) (markedSelectedClockDifferential F z)
      (S ×ˢ I) z
  interiorDerivative : ∀ z ∈ S ×ˢ J,
    HasFDerivAt (markedSelectedClockEvaluation F) (markedSelectedClockDifferential F z) z

theorem MarkedSpatialSmallWindow.selected_joint_C1_on_open_entry
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2)) :
    MarkedSelectedJointC1 F S := by
  have hSI : S ×ˢ I ⊆ Metric.closedBall c (r/2) ×ˢ I := Set.prod_mono hB Subset.rfl
  have hSJ : S ×ˢ J ⊆ S ×ˢ I := Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  refine ⟨W.selected_operator_continuousOn.mono hSI,W.selected_clock_contDiffOn_one.mono hSI,
    fun _ hz => (W.selected_clock_hasFDerivWithinAt (hSI hz)).mono hSI,?_⟩
  intro z hz
  have hN : S ×ˢ J ∈ 𝓝 z := (hS.prod isOpen_Ioo).mem_nhds hz
  exact (W.selected_clock_hasFDerivWithinAt (hSI (hSJ hz))).hasFDerivAt
    (mem_of_superset hN (hSJ.trans hSI))

end Germ

section ActualSigned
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

/-- Actual jointly C¹ evaluation of the original signed selected
solutions, on the same smaller original invariant entry that holds
the variational coefficient. No independent initial clock, smooth
flow, or time-one local diffeomorphism is concluded here. -/
theorem exists_actual_marked_closed_clock_joint_C1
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
      ∀ p ∈ markedInvariantCurveEntry RR c r, ∀ g : G, ∀ t ∈ I,
        markedPicardLimit F (RR g p) t = RR g (markedPicardLimit F p t) := by
  let c : V := (x,0)
  obtain ⟨r,W,hD,hOpen,hMem,_⟩ :=
    exists_actual_marked_offmark_spatial_derivative ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  have hB : S ⊆ Metric.closedBall c (r/2) := hBall.trans Metric.ball_subset_closedBall
  exact ⟨r,W,hD,hOpen,hMem,W.selected_joint_C1_on_open_entry hOpen hB,
    fun _ hp g _ ht => actual_marked_picard_phase_equivariant ρ η h W.picard hp g ht⟩

end ActualSigned
end Cannas.ActualCoisotropicAffine
