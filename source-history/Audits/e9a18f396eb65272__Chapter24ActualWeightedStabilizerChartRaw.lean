import CannasHarness.Chapter24ActualWeightedStabilizerChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function Topology
namespace CannasHarness.RawChapter24ActualWeightedStabilizerChart

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart

/-- The open embedding uses the literal residual group of the original
pivot chart and exactly the weighted orbit of each small-ball representative. -/
theorem raw_actual_weighted_local_stabilizer_open_chart
    {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) (v : Transverse i) :
    ∃ (r : ℝ) (hsep : ActualWeightedResidualBallSeparates w i v r), 0 < r ∧
      (∀ g h : Residual w i,
        ((residualScale w i g '' Metric.ball v r) ∩ (residualScale w i h '' Metric.ball v r)).Nonempty ↔
          residualScale w i (h⁻¹*g) v = v) ∧
      residualMk w i ⁻¹' (residualMk w i '' Metric.ball v r) =
        (⋃ g : Residual w i, residualScale w i g '' Metric.ball v r) ∧
      IsOpenEmbedding (actualWeightedStabilizerBallChart w i hi v r hsep) ∧
      (∀ x : {x : Transverse i // x ∈ Metric.ball v r},
        actualWeightedStabilizerBallChart w i hi v r hsep (actualWeightedStabilizerBallMk w i hi v r x) =
          complexQuotientMk w (sliceVector i x.val)) := by
  obtain ⟨r,hsep,hr,hO,_⟩ := actualWeightedStabilizerChart_exists w i hi v
  exact ⟨r,hsep,hr,fun g h => (actualWeightedResidualBall_translate_inter_iff w i v hr hsep g h).trans
    (actualWeightedAffineStabilizer_mem w i v (h⁻¹*g)),
    actualWeightedResidualBall_saturation w i v r,hO,
    actualWeightedStabilizerBallChart_mk w i hi v r hsep⟩

#print axioms raw_actual_weighted_local_stabilizer_open_chart

end CannasHarness.RawChapter24ActualWeightedStabilizerChart
