import CannasHarness.Chapter24ActualWeightedChosenQuotientOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open Set Topology
open scoped ContDiff

namespace CannasHarness.RawChapter24ActualWeightedChosenQuotientOverlap

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedMatchedPivotQuotients
  Chapter24ActualWeightedChosenPivotOverlap Chapter24ActualWeightedChosenQuotientOverlap

/-- On truly independent original separating balls, the matched full
affine lifts are smooth, hit the chosen actual representative, and
recover the exact transition of the supplied old quotient charts. -/
theorem raw_actual_weighted_arbitrary_pivot_overlap
    {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (u : Transverse j) (r s : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (x : ActualWeightedStabilizerBall i v r) (y : ActualWeightedStabilizerBall j u s)
    (hq : complexQuotientMk w (sliceVector i x.val) = complexQuotientMk w (sliceVector j y.val)) :
    ∃ (m : ActualWeightedChosenPivotOverlap w i j v u r s x.val y.val),
      m.map x.val = y.val ∧
      (∀ a, m.map a = residualScale w j m.phase (actualWeightedPivotForward w i j x.val a)) ∧
      (∀ b, m.map.symm b = actualWeightedPivotReverse w i j x.val (residualScale w j m.phase⁻¹ b)) ∧
      ContDiffOn ℂ ∞ (m.map : Transverse i → Transverse j) m.map.source ∧
      ContDiffOn ℂ ∞ (m.map.symm : Transverse j → Transverse i) m.map.target ∧
      (actualWeightedAffineStabilizer w i x.val ≤ actualWeightedAffineStabilizer w i v) ∧
      (actualWeightedAffineStabilizer w j y.val ≤ actualWeightedAffineStabilizer w j u) ∧
      let C := actualWeightedStabilizerBallChart w i hi v r hC
      let D := actualWeightedStabilizerBallChart w j hj u s hD
      let W := actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source
      IsOpen W ∧ complexQuotientMk w (sliceVector i x.val) ∈ W ∧
      IsOpen (C ⁻¹' W) ∧ IsOpen (D ⁻¹' W) ∧
      ∃ e : (C ⁻¹' W) ≃ₜ (D ⁻¹' W),
        (e ⟨actualWeightedStabilizerBallMk w i hi v r x,
          ⟨_,⟨x,m.source_point,rfl⟩,rfl⟩⟩).val = actualWeightedStabilizerBallMk w j hj u s y := by
  obtain ⟨m⟩ := actualWeightedChosenPivotOverlap_exists w i j hji hi hj v u r s hC hD
    x.val y.val x.property y.property hq
  obtain ⟨hO,hW,hL,hR,e,_,hMk⟩ := actualWeightedChosen_quotient_overlap hi hj hC hD m
  refine ⟨m,m.target_point_eq,m.forward_eq,m.reverse_eq,m.forward_smooth,m.reverse_smooth,
    m.left_stabilizer_le,m.right_stabilizer_le,hO,hW,hL,hR,e,?_⟩
  have h := hMk x m.source_point
  refine h.trans (congrArg (actualWeightedStabilizerBallMk w j hj u s) ?_)
  exact Subtype.ext m.target_point_eq

#print axioms raw_actual_weighted_arbitrary_pivot_overlap

end CannasHarness.RawChapter24ActualWeightedChosenQuotientOverlap
