import CannasHarness.Chapter24ActualWeightedMatchedPivotQuotients
import CannasHarness.Chapter24ActualWeightedMatchedSmooth

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

noncomputable section
open Set Topology
open scoped ContDiff
namespace CannasHarness.RawChapter24ActualWeightedMatchedSmooth

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedPivotInverse Chapter24ActualWeightedMatchedPivot
  Chapter24ActualWeightedMatchedPivotQuotients Chapter24ActualWeightedMatchedSmooth

/-- A single common genuine projective open image has actual local lifts
that are smooth in both directions on their entire fixed open sets. -/
theorem raw_actual_weighted_matched_smooth_stabilizer_neighborhoods
    {n : ℕ} (w : Fin n → ℕ) (i j : Fin n) (hji : j ≠ i) (hi : 0 < w i) (hj : 0 < w j)
    (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
    let u := actualWeightedPivotForward w i j v v
    ∃ (r s : ℝ) (hC : ActualWeightedResidualBallSeparates w i v r)
      (hD : ActualWeightedResidualBallSeparates w j u s)
      (m : ActualWeightedMatchedPivot w i j hj v hv r s),
    let C := actualWeightedStabilizerBallChart w i hi v r hC
    let D := actualWeightedStabilizerBallChart w j hj u s hD
    let W := actualWeightedStabilizerSubpatchImage w i hi v r hC m.map.source
    ContDiffOn ℂ ∞ (m.map : Transverse i → Transverse j) m.map.source ∧
      ContDiffOn ℂ ∞ (m.map.symm : Transverse j → Transverse i) m.map.target ∧
      0 < r ∧ 0 < s ∧ IsOpen W ∧ complexQuotientMk w (sliceVector i v) ∈ W ∧
      IsOpen (C ⁻¹' W) ∧ IsOpen (D ⁻¹' W) ∧
      W = actualWeightedStabilizerSubpatchImage w j hj u s hD m.map.target ∧
      ∃ e : (C ⁻¹' W) ≃ₜ (D ⁻¹' W),
        ∀ (x : ActualWeightedStabilizerBall i v r) (hx : x.val ∈ m.map.source),
          let y : ActualWeightedStabilizerBall j u s := ⟨m.map x.val,m.target_ball (m.map.map_source hx)⟩
          let q : C ⁻¹' W := ⟨actualWeightedStabilizerBallMk w i hi v r x,⟨_,⟨x,hx,rfl⟩,rfl⟩⟩
          (e q).val = actualWeightedStabilizerBallMk w j hj u s y := by
  let u := actualWeightedPivotForward w i j v v
  obtain ⟨r,hr,hC⟩ := actualWeightedResidualBall_exists w i hi v
  obtain ⟨s,hs,hD⟩ := actualWeightedResidualBall_exists w j hj u
  obtain ⟨m₀⟩ := actualWeightedMatchedPivot_exists w i j hji hi hj v hv r s hr hs
  obtain ⟨m,_,_,hF,hG⟩ := actualWeightedMatchedPivot_smooth_refinement w i j hi hj v hv r s m₀
  have hO := actualWeightedStabilizerSubpatchImage_open w i hi v r hC m.map.open_source
  refine ⟨r,s,hC,hD,m,hF,hG,hr,hs,hO,actualWeightedMatchedPivot_image_center w i j hi hj v hv r s m hC,?_,?_,
    actualWeightedMatchedPivot_image_eq w i j hi hj v hv r s m hC hD,
    actualWeightedMatchedPivotQuotientHomeomorph w i j hi hj v hv r s m hC hD,?_⟩
  · exact hO.preimage (actualWeightedStabilizerBallChart_openEmbedding w i hi v r hC).continuous
  · exact hO.preimage (actualWeightedStabilizerBallChart_openEmbedding w j hj u s hD).continuous
  · exact actualWeightedMatchedPivotQuotientHomeomorph_mk w i j hi hj v hv r s m hC hD

#print axioms raw_actual_weighted_matched_smooth_stabilizer_neighborhoods

end CannasHarness.RawChapter24ActualWeightedMatchedSmooth
