import CannasHarness.Chapter24ActualWeightedThirdBallQuotients

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 310000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.RawChapter24ActualWeightedThirdBallQuotients

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedChosenPivotOverlap Chapter24ActualWeightedSamePivotOverlap
  Chapter24ActualWeightedThirdBall

/-- The third actual ball gives genuine open embeddings into both
already-chosen models, arbitrary pivots allowed. Both native quotient
embeddings are induced by those exact affine representative maps. -/
theorem raw_actual_weighted_third_ball_refinement
    {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (u : Transverse j) (r s : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (x : ActualWeightedStabilizerBall i v r) (y : ActualWeightedStabilizerBall j u s)
    (hq : complexQuotientMk w (sliceVector i x.val) = complexQuotientMk w (sliceVector j y.val)) :
    ∃ (m : ActualWeightedChosenPivotOverlap w i j v u r s x.val y.val)
      (d : ActualWeightedThirdBall m),
      IsOpenEmbedding d.leftLift ∧ IsOpenEmbedding d.rightLift ∧
      Injective d.leftGroup ∧ Injective d.rightGroup ∧
      (∀ g, (d.rightGroup g).val.val = g.val.val) ∧
      ContDiffOn ℂ ∞ (m.map : Transverse i → Transverse j) (Metric.ball x.val d.radius) ∧
      ContDiffOn ℂ ∞ (m.map.symm : Transverse j → Transverse i)
        (m.map '' Metric.ball x.val d.radius) ∧
      IsOpenEmbedding (d.leftQuotient hi hC) ∧ IsOpenEmbedding (d.rightQuotient hi hj hD) ∧
      (∀ a : d.model,
        d.leftQuotient hi hC (actualWeightedStabilizerBallMk w i hi x.val d.radius a) =
          actualWeightedStabilizerBallMk w i hi v r (d.leftLift a) ∧
        d.rightQuotient hi hj hD (actualWeightedStabilizerBallMk w i hi x.val d.radius a) =
          actualWeightedStabilizerBallMk w j hj u s (d.rightLift a)) ∧
      IsOpen (range (d.projective hi)) ∧
      complexQuotientMk w (sliceVector i x.val) ∈ range (d.projective hi) ∧
      range (d.projective hi) ⊆ range (actualWeightedStabilizerBallChart w i hi v r hC) ∩
        range (actualWeightedStabilizerBallChart w j hj u s hD) := by
  obtain ⟨m⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i j hi hj v u r s hC hD
    x.val y.val x.property y.property hq
  obtain ⟨d⟩ := actualWeightedThirdBall_exists hi m
  refine ⟨m,d,d.leftLift_openEmbedding,d.rightLift_openEmbedding,
    d.leftGroup_injective,d.rightGroup_injective,d.rightGroup_originalUnit,
    d.rightLift_smooth.1,d.rightLift_smooth.2.1,
    d.leftQuotient_openEmbedding hi hC,d.rightQuotient_openEmbedding hi hj hD,?_,
    d.commonImage hi hj hC hD⟩
  intro a
  exact ⟨d.leftQuotient_mk hi hC a,d.rightQuotient_mk hi hj hD a⟩

#print axioms raw_actual_weighted_third_ball_refinement

end CannasHarness.RawChapter24ActualWeightedThirdBallQuotients
