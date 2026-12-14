import CannasHarness.Chapter24ActualWeightedProjectiveEffectivization

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 285000

noncomputable section
open Set Topology

namespace CannasHarness.RawChapter24ActualWeightedProjectiveEffectivization

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24EffectiveWeightedProjectivization
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedLocalEffectiveBall Chapter24ActualWeightedProjectiveEffectivization

/-- The original global complex quotient and each actual chart ball
commute with the literal identity-on-representatives effectivization. -/
theorem raw_actual_weighted_projective_effectivization_chart_square
    {n : ℕ} (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (i : Fin n)
    (v : Transverse i) (r : ℝ) (hC : ActualWeightedResidualBallSeparates w i v r) :
    ∃ (E : ComplexProjectiveQuotient w ≃ₜ ComplexProjectiveQuotient (effectiveWeights w))
      (hE : ActualWeightedResidualBallSeparates (effectiveWeights w) i v r)
      (B : ActualWeightedStabilizerBallQuotient w i (hw i) v r ≃ₜ
        ActualWeightedStabilizerBallQuotient (effectiveWeights w) i (effectiveWeights_pos w hw i) v r),
      (∀ z : NonzeroVector n, E (complexQuotientMk w z) = complexQuotientMk (effectiveWeights w) z) ∧
      (∀ a : ActualWeightedStabilizerBall i v r,
        B (actualWeightedStabilizerBallMk w i (hw i) v r a) =
          actualWeightedStabilizerBallMk (effectiveWeights w) i (effectiveWeights_pos w hw i) v r a) ∧
      IsOpenEmbedding (actualWeightedStabilizerBallChart w i (hw i) v r hC) ∧
      IsOpenEmbedding (actualWeightedStabilizerBallChart (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE) ∧
      (∀ q, E (actualWeightedStabilizerBallChart w i (hw i) v r hC q) =
        actualWeightedStabilizerBallChart (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE (B q)) ∧
      E '' range (actualWeightedStabilizerBallChart w i (hw i) v r hC) =
        range (actualWeightedStabilizerBallChart (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE) := by
  have hd := commonWeightGcd_pos w (Nat.zero_lt_of_lt i.isLt) hw
  let hE := (actualWeightedResidualBallSeparates_effective_iff w i hd v r).1 hC
  exact ⟨actualWeightedProjective_effectiveHomeo w hd,hE,
    actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r,
    actualWeightedProjective_effectiveHomeo_mk w hd,
    actualWeightedStabilizerBall_effectiveHomeo_mk w i hw hd v r,
    actualWeightedStabilizerBallChart_openEmbedding w i (hw i) v r hC,
    actualWeightedStabilizerBallChart_openEmbedding (effectiveWeights w) i (effectiveWeights_pos w hw i) v r hE,
    actualWeightedProjective_effectiveBallChart_commutes w i hw hd v r hC hE,
    actualWeightedProjective_effectiveBallChart_image w i hw hd v r hC hE⟩

#print axioms raw_actual_weighted_projective_effectivization_chart_square

end CannasHarness.RawChapter24ActualWeightedProjectiveEffectivization
