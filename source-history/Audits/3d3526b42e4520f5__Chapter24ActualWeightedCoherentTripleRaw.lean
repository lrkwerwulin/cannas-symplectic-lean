import CannasHarness.Chapter24ActualWeightedCoherentTriple

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 315000

noncomputable section
open Set Function Topology

namespace CannasHarness.RawChapter24ActualWeightedCoherentTriple

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedChosenPivotOverlap Chapter24ActualWeightedSamePivotOverlap
  Chapter24ActualWeightedCorrectedTripleRoot Chapter24ActualWeightedCoherentTriple

/-- Compare three actual independently chosen raw ball representatives
at one original projective point. Equal or repeated pivots are allowed,
and one fixed genuine point stabilizer accounts for the two routes on
one invariant open, with both image neighborhoods true and invariant. -/
theorem raw_actual_weighted_coherent_chosen_triple
    {n : ℕ} (w : Fin n → ℕ) (i j k : Fin n) (hi : 0 < w i) (hj : 0 < w j) (hk : 0 < w k)
    (v : Transverse i) (u : Transverse j) (b : Transverse k) (r s t : ℝ)
    (hC : ActualWeightedResidualBallSeparates w i v r)
    (hD : ActualWeightedResidualBallSeparates w j u s)
    (hE : ActualWeightedResidualBallSeparates w k b t)
    (x : ActualWeightedStabilizerBall i v r) (y : ActualWeightedStabilizerBall j u s)
    (z : ActualWeightedStabilizerBall k b t)
    (h₁ : complexQuotientMk w (sliceVector i x.val) = complexQuotientMk w (sliceVector j y.val))
    (h₂ : complexQuotientMk w (sliceVector j y.val) = complexQuotientMk w (sliceVector k z.val)) :
    ∃ (m₁ : ActualWeightedChosenPivotOverlap w i j v u r s x.val y.val)
      (m₂ : ActualWeightedChosenPivotOverlap w j k u b s t y.val z.val)
      (m₃ : ActualWeightedChosenPivotOverlap w i k v b r t x.val z.val)
      (C : ActualWeightedCoherentTriple m₁ m₂ m₃),
      IsOpen C.neighborhood ∧ x.val ∈ C.neighborhood ∧
      C.neighborhood ⊆ actualWeightedChosenTripleDomain m₁ m₂ m₃ ∧
      (∀ a ∈ C.neighborhood,
        ((C.phase.val.val : ℂˣ) : ℂ) = actualWeightedChosenTripleRatio m₁ m₂ m₃ a ∧
        residualScale w k C.phase.val (m₃.map a) = m₂.map (m₁.map a)) ∧
      (∀ g, m₃.groupEquiv g = m₂.groupEquiv (m₁.groupEquiv g)) ∧
      IsOpen (m₁.map '' C.neighborhood) ∧ y.val ∈ m₁.map '' C.neighborhood ∧
      IsOpen (m₃.map '' C.neighborhood) ∧ z.val ∈ m₃.map '' C.neighborhood ∧
      (m₂.map ∘ m₁.map) '' C.neighborhood = m₃.map '' C.neighborhood := by
  obtain ⟨m₁⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i j hi hj v u r s hC hD
    x.val y.val x.property y.property h₁
  obtain ⟨m₂⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w j k hj hk u b s t hD hE
    y.val z.val y.property z.property h₂
  obtain ⟨m₃⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i k hi hk v b r t hC hE
    x.val z.val x.property z.property (h₁.trans h₂)
  obtain ⟨C⟩ := actualWeightedCoherentTriple_exists hi hj hk m₁ m₂ m₃
  exact ⟨m₁,m₂,m₃,C,C.isOpen_neighborhood,C.center_mem,C.in_common,
    fun a ha => ⟨C.ratio_eq a ha,C.comparison a ha⟩,
    actualWeightedChosen_stabilizer_transport_comp m₁ m₂ m₃,
    C.middle_open_invariant.1,C.middle_open_invariant.2.1,
    C.target_open_invariant.1,C.target_open_invariant.2.1,C.target_images_equal⟩

#print axioms raw_actual_weighted_coherent_chosen_triple

end CannasHarness.RawChapter24ActualWeightedCoherentTriple
