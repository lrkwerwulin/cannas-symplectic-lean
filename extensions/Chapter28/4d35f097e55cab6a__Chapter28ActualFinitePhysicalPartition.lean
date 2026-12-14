import CannasHarness.Chapter28ActualClosedLebesgueRefinement
import CannasHarness.Chapter28ActualCompactPhysicalBumpCover

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Metric Function
open scoped ContDiff Topology BigOperators
namespace CannasHarness.Chapter28ActualFinitePhysicalPartition
open CannasHarness.Chapter28ActualClosedLebesgueRefinement
open CannasHarness.Chapter28ActualCompactPhysicalBumpCover

variable {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Use compactly supported nonnegative smooth numerators and
normalize only where their sum is positive. No global extension
of a physical branch function past its parent cut is required. -/
structure ActualFinitePhysicalBumpPartition (P : Set V) (U : ι → Set V) where
  bump : ι → V → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (bump i)
  support_inside : ∀ i, tsupport (bump i) ⊆ U i
  nonneg : ∀ i v, 0 ≤ bump i v
  sum_pos : ∀ v ∈ P, 0 < ∑ i, bump i v

/-- Starting from a compact literal physical range and finite
open cover, use the actual attained Lebesgue centers to assign
compact cores to their original parents. The bump numerators
are then constructed in those very windows. -/
theorem exists_actualFinitePhysicalBumpPartition [FiniteDimensional ℝ V]
    (P : Set V) (U : ι → Set V) (hP : IsCompact P)
    (ho : ∀ i, IsOpen (U i)) (hCover : P ⊆ ⋃ i, U i) :
    Nonempty (ActualFinitePhysicalBumpPartition P U) := by
  classical
  obtain ⟨r,c,own,hr,hcov,hBig⟩ := exists_actualFiniteClosedLebesgueRefinement hP U ho hCover
  let K (i : ι) : Set V := ⋃ x : {x : ↥c // own x = i}, P ∩ closedBall (x.val.val.val : V) r
  have hK (i : ι) : IsCompact (K i) := isCompact_iUnion (fun _ ↦ hP.inter_right isClosed_closedBall)
  have hKW (i : ι) : K i ⊆ U i := by
    intro v hv
    obtain ⟨x,hx⟩ := mem_iUnion.mp hv
    have h3 : r ≤ 3 * r := by linarith only [hr]
    exact x.property ▸ hBig x.val (closedBall_subset_closedBall h3 hx.2)
  have hc (v : V) (hv : v ∈ P) : ∃ i, v ∈ K i := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hcov hv)
    exact ⟨own x,mem_iUnion.mpr ⟨⟨x,rfl⟩,hv,ball_subset_closedBall hx⟩⟩
  have hex (i : ι) : ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ U i ∧
      (∀ v : V, 0 ≤ χ v) ∧ EqOn χ (fun _ ↦ 1) (K i) := by
    obtain ⟨χ,_,hχ,_,hKO,_,_,hs,hOne,hUnit⟩ :=
      exists_actualCompactPhysicalBumpCover (K i) (U i) (hK i) (ho i) (hKW i)
    exact ⟨χ,hχ,hs,fun v ↦ (hUnit v).1,hOne.mono hKO⟩
  choose χ hχ hs hn hOne using hex
  refine ⟨⟨χ,hχ,hs,hn,?_⟩⟩
  intro v hv
  obtain ⟨i,hi⟩ := hc v hv
  have hL : χ i v ≤ ∑ j, χ j v :=
    Finset.single_le_sum (f := fun j ↦ χ j v) (fun j _ ↦ hn j v) (Finset.mem_univ i)
  rw [hOne i hi] at hL
  exact zero_lt_one.trans_le hL

#print axioms exists_actualFinitePhysicalBumpPartition
end CannasHarness.Chapter28ActualFinitePhysicalPartition
