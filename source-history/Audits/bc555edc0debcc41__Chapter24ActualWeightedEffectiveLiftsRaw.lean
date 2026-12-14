import CannasHarness.Chapter24ActualWeightedEffectiveLifts
import CannasHarness.Chapter24ActualWeightedSamePivotOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 285000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.RawChapter24ActualWeightedEffectiveLifts

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24EffectiveWeightedProjectivization Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart Chapter24ActualWeightedChosenPivotOverlap
  Chapter24ActualWeightedSamePivotOverlap Chapter24ActualWeightedEffectiveLifts

/-- The powered version of the originally chosen phase on the
effective pivot charts has precisely the original representative
maps on the old genuine matched opens, in both directions. -/
theorem raw_actual_weighted_effective_chosen_inverse_pair
    {n : ℕ} (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (i j : Fin n)
    (v : Transverse i) (u : Transverse j) (r s : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r) (hD : ActualWeightedResidualBallSeparates w j u s)
    (x : ActualWeightedStabilizerBall i v r) (y : ActualWeightedStabilizerBall j u s)
    (hq : complexQuotientMk w (sliceVector i x.val) = complexQuotientMk w (sliceVector j y.val)) :
    ∃ m : ActualWeightedChosenPivotOverlap w i j v u r s x.val y.val,
      let F := actualWeightedChosenEffectiveForward m
      let G := actualWeightedChosenEffectiveReverse m
      IsOpen m.map.source ∧ IsOpen m.map.target ∧
      F x.val = y.val ∧ G y.val = x.val ∧
      EqOn F m.map m.map.source ∧ EqOn G m.map.symm m.map.target ∧
      MapsTo F m.map.source m.map.target ∧ MapsTo G m.map.target m.map.source ∧
      EqOn (G ∘ F) id m.map.source ∧ EqOn (F ∘ G) id m.map.target ∧
      ContDiffOn ℂ ∞ F m.map.source ∧ ContDiffOn ℂ ∞ G m.map.target ∧
      F '' m.map.source = m.map.target := by
  have hd := commonWeightGcd_pos w (Nat.zero_lt_of_lt i.isLt) hw
  have hi := effectiveWeights_pos w hw i
  have hj := effectiveWeights_pos w hw j
  obtain ⟨m⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i j (hw i) (hw j) v u r s hC hD
    x.val y.val x.property y.property hq
  have hF := actualWeightedChosenEffectiveForward_eq m hd hj
  have hG := actualWeightedChosenEffectiveReverse_eq m hd hi hj
  have hx : actualWeightedChosenEffectiveForward m x.val = y.val := (hF x.val).trans m.target_point_eq
  have hy : actualWeightedChosenEffectiveReverse m y.val = x.val :=
    (hG y.val).trans
      ((congrArg (m.map.symm : Transverse j → Transverse i) m.target_point_eq.symm).trans
        (m.map.left_inv m.source_point))
  exact ⟨m,m.map.open_source,m.map.open_target,hx,hy,fun _ _ => hF _,fun _ _ => hG _,
    actualWeightedChosenEffectiveMatched m hd hi hj⟩

#print axioms raw_actual_weighted_effective_chosen_inverse_pair

end CannasHarness.RawChapter24ActualWeightedEffectiveLifts
