import CannasHarness.Chapter28ActualClosedLebesgueRefinement

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Metric
open scoped Topology
namespace CannasHarness.Chapter28ActualReachedAdjacentCut

variable {V : Type} [MetricSpace V] {P L R W : Set V} {q : V}

/-- Every actual open cut at the approached frontier point
has that very point in the closure of its attained seam. -/
theorem actualFrontier_mem_closure_cut (h : q ∈ closure (P ∩ L))
    {B : Set V} (hB : IsOpen B) (hq : q ∈ B) :
    q ∈ closure (P ∩ (L ∩ B)) := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z,hz⟩ := mem_closure_iff_nhds.mp h (U ∩ B)
    (Filter.inter_mem hU (hB.mem_nhds hq))
  exact ⟨z,hz.1.1,⟨hz.2.1,hz.2.2,hz.1.2⟩⟩

/-- Positive clearance in the already calibrated open window
is exactly what allows a chosen cut at the frontier to have
its whole seam closure in that window. -/
theorem actualFrontier_subordinateCut_iff (h : q ∈ closure (P ∩ L))
    (hR : IsOpen R) (hW : IsOpen W) (hqR : q ∈ R) :
    (∃ B : Set V, IsOpen B ∧ q ∈ B ∧ B ⊆ R ∧ closure (P ∩ (L ∩ B)) ⊆ W) ↔ q ∈ W := by
  constructor
  · rintro ⟨B,hB,hqB,_,hC⟩
    exact hC (actualFrontier_mem_closure_cut h hB hqB)
  · intro hqW
    obtain ⟨δ,hδ,hBig⟩ := Metric.mem_nhds_iff.mp ((hR.inter hW).mem_nhds ⟨hqR,hqW⟩)
    let r := δ / 2
    have hr : 0 < r := half_pos hδ
    have hC : closedBall q r ⊆ R ∩ W := fun _ hx ↦
      hBig (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hδ)))
    exact ⟨ball q r,isOpen_ball,mem_ball_self hr,
      fun _ hx ↦ (hC (ball_subset_closedBall hx)).1,
      fun _ hx ↦ (hC (closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.2.2) isClosed_closedBall hx)).2⟩

/-- Choose a genuinely expanding ball at an attained approached
frontier point, with an actual nonempty seam and a compact
relative closed carrier inside the larger open window. -/
theorem exists_actualReachedAdjacentBall (hP : IsCompact P)
    (hR : IsOpen R) (hW : IsOpen W)
    (hqP : q ∈ P) (hqL : q ∉ L) (hqCl : q ∈ closure (P ∩ L)) (hqR : q ∈ R) (hqW : q ∈ W) :
    ∃ r : ℝ, 0 < r ∧ q ∈ P ∩ (ball q r \ L) ∧
      (P ∩ (L ∩ ball q r)).Nonempty ∧ closedBall q r ⊆ R ∩ W ∧
      IsCompact (P ∩ closedBall q r) ∧
      closure (P ∩ (L ∩ ball q r)) ⊆ P ∩ closedBall q r := by
  obtain ⟨δ,hδ,hBig⟩ := Metric.mem_nhds_iff.mp ((hR.inter hW).mem_nhds ⟨hqR,hqW⟩)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hB : closedBall q r ⊆ R ∩ W := fun _ hx ↦
    hBig (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (half_lt_self hδ)))
  have hc : q ∈ closure (P ∩ (L ∩ ball q r)) :=
    actualFrontier_mem_closure_cut hqCl isOpen_ball (mem_ball_self hr)
  exact ⟨r,hr,⟨hqP,mem_ball_self hr,hqL⟩,closure_nonempty_iff.mp ⟨q,hc⟩,hB,
    hP.inter_right isClosed_closedBall,closure_minimal (fun _ z ↦ ⟨z.1,ball_subset_closedBall z.2.2⟩)
      (hP.isClosed.inter isClosed_closedBall)⟩

/-- A finite or infinite relative cover admits combinatorial
chains when the actual reached range is preconnected. Every edge
of the chain has a truly attained value, not just ambient overlap.
There are no claims about matching gauges along the chain. -/
theorem actualReachedOpenCover_has_overlapChain {ι : Type} (U : ι → Set V)
    (hP : IsPreconnected P) (ho : ∀ i, IsOpen (U i)) (hc : P ⊆ ⋃ i, U i)
    (ha : ∀ i, (P ∩ U i).Nonempty) (i j : ι) :
    Relation.ReflTransGen (fun i j ↦ (P ∩ (U i ∩ U j)).Nonempty) i j := by
  classical
  let adj := fun i j ↦ (P ∩ (U i ∩ U j)).Nonempty
  let Good : ι → Prop := fun j ↦ Relation.ReflTransGen adj i j
  change Good j
  by_contra hj
  let A := ⋃ k : {k : ι // Good k}, U k.val
  let B := ⋃ k : {k : ι // ¬ Good k}, U k.val
  have hA : IsOpen A := isOpen_iUnion (fun k ↦ ho k.val)
  have hB : IsOpen B := isOpen_iUnion (fun k ↦ ho k.val)
  have hAll : P ⊆ A ∪ B := by
    intro q hq
    obtain ⟨k,hqk⟩ := mem_iUnion.mp (hc hq)
    by_cases hk : Good k
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,hk⟩,hqk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,hk⟩,hqk⟩)
  obtain ⟨x,hx⟩ := ha i
  obtain ⟨y,hy⟩ := ha j
  have hxA : x ∈ A := mem_iUnion.mpr ⟨⟨i,Relation.ReflTransGen.refl⟩,hx.2⟩
  have hyB : y ∈ B := mem_iUnion.mpr ⟨⟨j,hj⟩,hy.2⟩
  obtain ⟨z,hz⟩ := hP A B hA hB hAll ⟨x,hx.1,hxA⟩ ⟨y,hy.1,hyB⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz.2.1
  obtain ⟨l,hl⟩ := mem_iUnion.mp hz.2.2
  exact l.property (k.property.tail ⟨z,hz.1,hk,hl⟩)

#print axioms actualFrontier_mem_closure_cut
#print axioms actualFrontier_subordinateCut_iff
#print axioms exists_actualReachedAdjacentBall
#print axioms actualReachedOpenCover_has_overlapChain
end CannasHarness.Chapter28ActualReachedAdjacentCut
