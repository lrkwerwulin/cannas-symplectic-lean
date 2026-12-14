import CannasHarness.Chapter24ActualWeightedFiniteBallCover

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Topology

namespace CannasHarness.RawChapter24ActualWeightedFiniteBallCover

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedCompactLevel Chapter24ActualWeightedFiniteBallCover

/-- The actual positive-weight negative level is compact, and one
finite family of literal stabilizer-ball charts covers both of its
ordinary original quotient models, with exact normalization on each
circle-chart representative. -/
theorem raw_actual_weighted_compact_level_and_finite_stabilizer_cover
    {n : ℕ} (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (ξ : ℝ) (hξ : ξ < 0) :
    CompactSpace (WeightedLevel w ξ) ∧
    CompactSpace (CircleReducedQuotient w ξ) ∧ CompactSpace (ComplexProjectiveQuotient w) ∧
      ∃ F : Finset (ActualWeightedBallChartData w),
        (⋃ c ∈ F, range c.projectiveChart) = univ ∧
        (⋃ c ∈ F, range (c.circleChart hw ξ hξ)) = univ ∧
        (∀ c ∈ F, IsOpenEmbedding c.projectiveChart ∧ IsOpenEmbedding (c.circleChart hw ξ hξ) ∧
          ∀ a : c.model,
            c.circleChart hw ξ hξ
              (actualWeightedStabilizerBallMk w c.pivot c.weight_pos c.center c.radius a) =
                circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ (sliceVector c.pivot a.val))) := by
  obtain ⟨F,hF,hFc⟩ := actualWeightedBallChartData_finite_covers w hw ξ hξ
  refine ⟨actualWeightedLevel_compactSpace w hw ξ,actualWeightedCircleReduced_compactSpace w hw ξ,
    actualWeightedProjectiveQuotient_compactSpace w hw ξ hξ,F,hF,hFc,?_⟩
  intro c _
  exact ⟨c.projectiveChart_openEmbedding,c.circleChart_openEmbedding hw ξ hξ,
    c.circleChart_mk hw ξ hξ⟩

#print axioms raw_actual_weighted_compact_level_and_finite_stabilizer_cover

end CannasHarness.RawChapter24ActualWeightedFiniteBallCover
