import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Chapter28ActualConvexPhysicalCutTopology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In an actual open cut the ambient interior of the full
convex physical range still approximates every attained value.
There is no openness assumption on the attained range itself. -/
theorem actualConvexInteriorCut_approaches {P U : Set V}
    (hP : Convex ℝ P) (hi : (interior P).Nonempty) (hU : IsOpen U) :
    P ∩ U ⊆ closure (interior P ∩ U) := by
  intro q hq
  have hq' : q ∈ closure (interior P) := by
    rw [hP.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hq.1
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨p,hp⟩ := mem_closure_iff_nhds.mp hq' (W ∩ U)
    (inter_mem hW (hU.mem_nhds hq.2))
  exact ⟨p,hp.1.1,⟨hp.2,hp.1.2⟩⟩

/-- Explicit metric approximation, simultaneously in the real
overlap and in the full-dimensional interior. It works at actual
corners of the range, not just at regular values. -/
theorem exists_actualConvexInteriorCut_approximation {P U : Set V}
    (hP : Convex ℝ P) (hi : (interior P).Nonempty) (hU : IsOpen U)
    {q : V} (hq : q ∈ P ∩ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ interior P ∩ U, dist v q < ε := by
  obtain ⟨v,hv⟩ := mem_closure_iff_nhds.mp
    (actualConvexInteriorCut_approaches hP hi hU hq) (Metric.ball q ε) (Metric.ball_mem_nhds q hε)
  exact ⟨v,hv.2,hv.1⟩

/-- Selected convex physical cuts have preconnected attained
overlap by their genuine intersection with the convex range. -/
theorem actualConvexPhysicalCuts_preconnected {P U₀ U₁ : Set V}
    (hP : Convex ℝ P) (h₀ : Convex ℝ U₀) (h₁ : Convex ℝ U₁) :
    IsPreconnected (P ∩ (U₀ ∩ U₁)) :=
  (hP.inter (h₀.inter h₁)).isPreconnected

/-- The compact carrier requirement has an exact obstruction:
an attained seam inside a compact range has a compact carrier
inside W iff its ambient closure is still inside W. -/
theorem actualCompactPhysicalSeam_carrier_iff {X : Type} [TopologicalSpace X] [T2Space X] {P A W : Set X}
    (hP : IsCompact P) (hA : A ⊆ P) :
    (∃ K : Set X, IsCompact K ∧ A ⊆ K ∧ K ⊆ W) ↔ closure A ⊆ W := by
  constructor
  · rintro ⟨K,hK,hAK,hKW⟩
    exact (closure_minimal hAK hK.isClosed).trans hKW
  · intro h
    exact ⟨closure A,hP.of_isClosed_subset isClosed_closure (closure_minimal hA hP.isClosed),
      subset_closure,h⟩

/-- A chosen small ball cut at any real attained value has a
convex/reached seam and an actual compact closed carrier strictly
inside the ambient open neighborhood. No such claim is made about
the closure of an arbitrary original overlap without shrinking. -/
theorem exists_actualNestedConvexPhysicalCut [FiniteDimensional ℝ V] {P W : Set V}
    (hP : Convex ℝ P) (hW : IsOpen W) {q : V} (hq : q ∈ P ∩ W) :
    ∃ r : ℝ, 0 < r ∧ q ∈ P ∩ Metric.ball q r ∧
      IsPreconnected (P ∩ Metric.ball q r) ∧
      closure (P ∩ Metric.ball q r) ⊆ Metric.closedBall q r ∧
      IsCompact (Metric.closedBall q r) ∧ Metric.closedBall q r ⊆ W := by
  obtain ⟨δ,hδ,hWδ⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hq.2)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  refine ⟨r,hr,⟨hq.1,Metric.mem_ball_self hr⟩,(hP.inter (convex_ball q r)).isPreconnected,
    closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall,
    isCompact_closedBall q r,?_⟩
  intro x hx
  exact hWδ (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (half_lt_self hδ)))

#print axioms actualConvexInteriorCut_approaches
#print axioms exists_actualConvexInteriorCut_approximation
#print axioms actualConvexPhysicalCuts_preconnected
#print axioms actualCompactPhysicalSeam_carrier_iff
#print axioms exists_actualNestedConvexPhysicalCut
end CannasHarness.Chapter28ActualConvexPhysicalCutTopology
