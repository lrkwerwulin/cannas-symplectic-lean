import CannasHarness.Chapter24ActualWeightedSamePivotOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open Set Topology
open scoped ContDiff

namespace CannasHarness.RawChapter24ActualWeightedSamePivotOverlap

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedMatchedPivotQuotients Chapter24ActualWeightedChosenPivotOverlap
  Chapter24ActualWeightedChosenQuotientOverlap Chapter24ActualWeightedSamePivotOverlap

/-- Native same-pivot rotation realizes the true old quotient-chart
transition on an actual common open. The lifts are the two inverse
rotations and take the supplied old representatives to one another. -/
theorem raw_actual_weighted_same_pivot_phase_clipped_quotients
    {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i)
    (v u : Transverse i) (r s : ℝ) (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w i u s)
    (x : ActualWeightedStabilizerBall i v r) (y : ActualWeightedStabilizerBall i u s)
    (hq : complexQuotientMk w (sliceVector i x.val) = complexQuotientMk w (sliceVector i y.val)) :
    ∃ (r₀ s₀ : ℝ) (m : ActualWeightedChosenPivotOverlap w i i v u r s x.val y.val),
      0 < r₀ ∧ 0 < s₀ ∧
      m.map.source = (Metric.ball v r ∩ Metric.ball x.val r₀) ∩
        residualScale w i m.phase ⁻¹' (Metric.ball u s ∩ Metric.ball y.val s₀) ∧
      m.map.target = residualScale w i m.phase '' m.map.source ∧
      (∀ a, m.map a = residualScale w i m.phase a) ∧
      (∀ b, m.map.symm b = residualScale w i m.phase⁻¹ b) ∧
      (∀ h : Residual w i, residualScale w i h x.val = y.val ↔
        h * m.phase⁻¹ ∈ actualWeightedAffineStabilizer w i y.val) ∧
      let C := actualWeightedStabilizerBallChart w i hi v r hC
      let D := actualWeightedStabilizerBallChart w i hi u s hD
      let W := actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source
      IsOpen W ∧ complexQuotientMk w (sliceVector i x.val) ∈ W ∧
      IsOpen (C ⁻¹' W) ∧ IsOpen (D ⁻¹' W) ∧
      ∃ e : (C ⁻¹' W) ≃ₜ (D ⁻¹' W),
        (e ⟨actualWeightedStabilizerBallMk w i hi v r x,
          ⟨_,⟨x,m.source_point,rfl⟩,rfl⟩⟩).val = actualWeightedStabilizerBallMk w i hi u s y := by
  obtain ⟨r₀,s₀,m,hr₀,hs₀,_,_,hF,hG,hS,hT⟩ :=
    actualWeightedChosenPivotOverlap_same_exists w i hi v u r s hC hD
      x.val y.val x.property y.property hq
  have hg : residualScale w i m.phase x.val = y.val := (hF x.val).symm.trans m.target_point_eq
  obtain ⟨hO,hW,hL,hR,e,_,hMk⟩ := actualWeightedChosen_quotient_overlap hi hi hC hD m
  refine ⟨r₀,s₀,m,hr₀,hs₀,hS,hT,hF,hG,actualWeightedSamePivot_phase_iff hg,hO,hW,hL,hR,e,?_⟩
  have h := hMk x m.source_point
  refine h.trans (congrArg (actualWeightedStabilizerBallMk w i hi u s) ?_)
  exact Subtype.ext m.target_point_eq

#print axioms raw_actual_weighted_same_pivot_phase_clipped_quotients

end CannasHarness.RawChapter24ActualWeightedSamePivotOverlap
