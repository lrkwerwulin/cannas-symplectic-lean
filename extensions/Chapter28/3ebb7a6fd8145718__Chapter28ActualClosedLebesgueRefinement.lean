import CannasHarness.Chapter28ActualConvexPhysicalCutTopology

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
noncomputable section
open Set Metric
open scoped Topology
namespace CannasHarness.Chapter28ActualClosedLebesgueRefinement

variable {V : Type} [MetricSpace V] {P : Set V}
variable {ι : Type}

/-- The finite cuts have attained centers. The inner balls cover
the literal compact range, while a larger ambient closed ball
about each center is already in its chosen original window. -/
theorem exists_actualFiniteClosedLebesgueRefinement
    (hP : IsCompact P) (U : ι → Set V) (ho : ∀ i : ι, IsOpen (U i)) (hU : P ⊆ ⋃ i, U i) :
    ∃ (r : ℝ) (c : Finset P) (owner : ↥c → ι),
      0 < r ∧ P ⊆ ⋃ x : ↥c, ball (x.val.val : V) r ∧
      ∀ x : ↥c, closedBall (x.val.val : V) (3 * r) ⊆ U (owner x) := by
  classical
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric hP ho hU
  let r := δ / 4
  have hr : 0 < r := by exact div_pos hδ (by norm_num)
  have hBall : P ⊆ ⋃ x : P, ball (x : V) r := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩
  obtain ⟨c,hc⟩ := hP.elim_finite_subcover (fun x : P ↦ ball (x : V) r) (fun _ ↦ isOpen_ball) hBall
  have hO : ∀ x : ↥c, ∃ i : ι, closedBall (x.val.val : V) (3 * r) ⊆ U i := by
    intro x
    obtain ⟨i,hi⟩ := hLeb _ x.val.property
    refine ⟨i,fun z hz ↦ hi (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt ?_))⟩
    dsimp [r]
    linarith only [hδ]
  choose owner hOwner using hO
  refine ⟨r,c,owner,hr,?_,hOwner⟩
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,hxz⟩

/-- The entire attained overlap closure of two chosen inner
cuts lands in both original parent windows. This says nothing
about extension of an independently chosen incumbent. -/
theorem actualClosedRefinement_pair_seam_closure
    {r : ℝ} (hr : 0 < r) {x y : V} {U W : Set V}
    (hx : closedBall x (3 * r) ⊆ U) (hy : closedBall y (3 * r) ⊆ W) :
    closure (P ∩ (ball x r ∩ ball y r)) ⊆ U ∩ W := by
  have h₁ : closure (P ∩ (ball x r ∩ ball y r)) ⊆ closedBall x r :=
    closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.2.1) isClosed_closedBall
  have h₂ : closure (P ∩ (ball x r ∩ ball y r)) ⊆ closedBall y r :=
    closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.2.2) isClosed_closedBall
  intro q hq
  have h3 : r ≤ 3 * r := by linarith only [hr]
  exact ⟨hx (closedBall_subset_closedBall h3 (h₁ hq)),hy (closedBall_subset_closedBall h3 (h₂ hq))⟩

/-- If the already calibrated windows cover the compact seam
closure, the same Lebesgue construction really shrinks that
closure. The calibration cover is an input, not a consequence
of any unrelated cover of the ambient range. -/
theorem exists_actualClosedSeamSubordinateRefinement
    (hP : IsCompact P) {S : Set V} (hS : S ⊆ P)
    (W : ι → Set V) (ho : ∀ i : ι, IsOpen (W i))
    (hCal : closure S ⊆ ⋃ i, W i) :
    ∃ (r : ℝ) (c : Finset (closure S)) (owner : ↥c → ι),
      0 < r ∧ closure S ⊆ ⋃ x : ↥c, ball (x.val.val : V) r ∧
      ∀ x : ↥c, closure (S ∩ ball (x.val.val : V) r) ⊆ W (owner x) := by
  have hK : IsCompact (closure S) := hP.of_isClosed_subset isClosed_closure (closure_minimal hS hP.isClosed)
  obtain ⟨r,c,owner,hr,hCov,hBig⟩ := exists_actualFiniteClosedLebesgueRefinement hK W ho hCal
  refine ⟨r,c,owner,hr,hCov,?_⟩
  intro x
  have h : r ≤ 3 * r := by linarith only [hr]
  exact (closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.2) isClosed_closedBall).trans
    ((closedBall_subset_closedBall h).trans (hBig x))

#print axioms exists_actualFiniteClosedLebesgueRefinement
#print axioms actualClosedRefinement_pair_seam_closure
#print axioms exists_actualClosedSeamSubordinateRefinement
end CannasHarness.Chapter28ActualClosedLebesgueRefinement
