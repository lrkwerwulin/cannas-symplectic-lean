import CannasHarness.Chapter30MarkedActualJointOperatorDerivative
import CannasHarness.Chapter30MarkedActualSignedOffmarkSecondDerivative

/-! The genuine joint derivative of P on the original invariant
entry, with a within derivative at the real time endpoints and
an unrestricted derivative only on the open-clock interior.
No joint C² statement for the underlying trajectory is made here. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 330000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)

section ActualEntry
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

structure MarkedSelectedJointOperatorDerivative (F : X × ℝ → X) (S : Set X) : Prop where
  secondOperatorContinuous : ContinuousOn
    (fun z : X × ℝ => markedSelectedSecondVariationalOperator F z.1 z.2) (S ×ˢ I)
  differentialContinuous : ContinuousOn (markedSelectedOperatorClockDifferential F) (S ×ˢ I)
  closedClockDerivative : ∀ z ∈ S ×ˢ I,
    HasFDerivWithinAt (markedSelectedOperatorClockEvaluation F)
      (markedSelectedOperatorClockDifferential F z) (S ×ˢ I) z
  openClockDerivative : ∀ z ∈ S ×ˢ J,
    HasFDerivAt (markedSelectedOperatorClockEvaluation F)
      (markedSelectedOperatorClockDifferential F z) z

theorem MarkedSpatialSmallWindow.selected_joint_operator_derivative_on_open_entry
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2)) :
    MarkedSelectedJointOperatorDerivative F S := by
  have hSI : S ×ˢ I ⊆ Metric.closedBall c (r/2) ×ˢ I := Set.prod_mono hB Subset.rfl
  have hSJ : S ×ˢ J ⊆ S ×ˢ I := Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  refine ⟨W.selected_second_operator_joint_continuousOn.mono hSI,
    W.selected_operator_clock_differential_continuousOn.mono hSI,
    fun _ hz => (W.selected_operator_joint_hasFDerivWithinAt (hSI hz)).mono hSI,?_⟩
  intro z hz
  have hN : S ×ˢ J ∈ 𝓝 z := (hS.prod isOpen_Ioo).mem_nhds hz
  exact (W.selected_operator_joint_hasFDerivWithinAt (hSI (hSJ hz))).hasFDerivAt
    (mem_of_superset hN (hSJ.trans hSI))

end ActualEntry

section OriginalSigned
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "RR" => (splitLinearRepresentation ρ η)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "K" => (Icc (-1 : ℝ) 2)

theorem exists_actual_marked_closed_clock_joint_operator_derivative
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
      MarkedSelectedJointOperatorDerivative F (markedInvariantCurveEntry RR c r) := by
  let c : V := (x,0)
  obtain ⟨r,W,hD,hOpen,hMem,hC1,_⟩ :=
    exists_actual_marked_fixed_clock_second_spatial_derivative ρ η hρ hη h hx hFix
  let S := markedInvariantCurveEntry RR c r
  have hBall : S ⊆ Metric.ball c (r/2) := compactLinearInvariantCore_subset RR _
  exact ⟨r,W,hD,hOpen,hMem,hC1,
    W.selected_joint_operator_derivative_on_open_entry hOpen (hBall.trans Metric.ball_subset_closedBall)⟩

end OriginalSigned
end Cannas.ActualCoisotropicAffine
