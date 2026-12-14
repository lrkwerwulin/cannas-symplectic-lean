import CannasHarness.Chapter24ActualWeightedCoherentFour

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

noncomputable section
open Set Function Topology

namespace CannasHarness.RawChapter24ActualWeightedCoherentFour

open Chapter24WeightedActualProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedChosenPivotOverlap Chapter24ActualWeightedSamePivotOverlap
  Chapter24ActualWeightedCoherentTriple Chapter24ActualWeightedCoherentFour

/-- Genuine four-chart phase coherence for chosen representatives in
four independently given old charts at an actual original weighted
projective point. Equal pivots and ineffective phases are allowed. -/
theorem raw_actual_weighted_coherent_four
    {n : ℕ} (w : Fin n → ℕ) (i j k l : Fin n)
    (hi : 0 < w i) (hj : 0 < w j) (hk : 0 < w k) (hl : 0 < w l)
    (v₁ : Transverse i) (v₂ : Transverse j) (v₃ : Transverse k) (v₄ : Transverse l) (r₁ r₂ r₃ r₄ : ℝ)
    (hC₁ : ActualWeightedResidualBallSeparates w i v₁ r₁)
    (hC₂ : ActualWeightedResidualBallSeparates w j v₂ r₂)
    (hC₃ : ActualWeightedResidualBallSeparates w k v₃ r₃)
    (hC₄ : ActualWeightedResidualBallSeparates w l v₄ r₄)
    (x₁ : ActualWeightedStabilizerBall i v₁ r₁) (x₂ : ActualWeightedStabilizerBall j v₂ r₂)
    (x₃ : ActualWeightedStabilizerBall k v₃ r₃) (x₄ : ActualWeightedStabilizerBall l v₄ r₄)
    (h₁₂ : complexQuotientMk w (sliceVector i x₁.val) = complexQuotientMk w (sliceVector j x₂.val))
    (h₂₃ : complexQuotientMk w (sliceVector j x₂.val) = complexQuotientMk w (sliceVector k x₃.val))
    (h₃₄ : complexQuotientMk w (sliceVector k x₃.val) = complexQuotientMk w (sliceVector l x₄.val)) :
    ∃ (m12 : ActualWeightedChosenPivotOverlap w i j v₁ v₂ r₁ r₂ x₁.val x₂.val)
      (m13 : ActualWeightedChosenPivotOverlap w i k v₁ v₃ r₁ r₃ x₁.val x₃.val)
      (m14 : ActualWeightedChosenPivotOverlap w i l v₁ v₄ r₁ r₄ x₁.val x₄.val)
      (m23 : ActualWeightedChosenPivotOverlap w j k v₂ v₃ r₂ r₃ x₂.val x₃.val)
      (m24 : ActualWeightedChosenPivotOverlap w j l v₂ v₄ r₂ r₄ x₂.val x₄.val)
      (m34 : ActualWeightedChosenPivotOverlap w k l v₃ v₄ r₃ r₄ x₃.val x₄.val)
      (C123 : ActualWeightedCoherentTriple m12 m23 m13)
      (C124 : ActualWeightedCoherentTriple m12 m24 m14)
      (C134 : ActualWeightedCoherentTriple m13 m34 m14)
      (C234 : ActualWeightedCoherentTriple m23 m34 m24),
      let U := actualWeightedCoherentFour_openDomain C123 C124 C134 C234
      m34.groupEquiv C123.phase * C134.phase = C234.phase * C124.phase ∧
      IsOpen U ∧ x₁.val ∈ U ∧
      (∀ g : actualWeightedAffineStabilizer w i x₁.val, MapsTo (residualScale w i g.val) U U) ∧
      ∀ a ∈ U,
        a ∈ m12.map.source ∧ m12.map a ∈ m23.map.source ∧
        m23.map (m12.map a) ∈ m34.map.source ∧
        a ∈ m13.map.source ∧ m13.map a ∈ m34.map.source ∧
        m12.map a ∈ m24.map.source ∧ a ∈ m14.map.source ∧
        (m34.map (m23.map (m12.map a)) =
          residualScale w l (m34.groupEquiv C123.phase * C134.phase).val (m14.map a)) ∧
        (m34.map (m23.map (m12.map a)) =
          residualScale w l (C234.phase * C124.phase).val (m14.map a)) := by
  obtain ⟨m12⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i j hi hj v₁ v₂ r₁ r₂ hC₁ hC₂
    x₁.val x₂.val x₁.property x₂.property h₁₂
  obtain ⟨m23⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w j k hj hk v₂ v₃ r₂ r₃ hC₂ hC₃
    x₂.val x₃.val x₂.property x₃.property h₂₃
  obtain ⟨m34⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w k l hk hl v₃ v₄ r₃ r₄ hC₃ hC₄
    x₃.val x₄.val x₃.property x₄.property h₃₄
  obtain ⟨m13⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i k hi hk v₁ v₃ r₁ r₃ hC₁ hC₃
    x₁.val x₃.val x₁.property x₃.property (h₁₂.trans h₂₃)
  obtain ⟨m24⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w j l hj hl v₂ v₄ r₂ r₄ hC₂ hC₄
    x₂.val x₄.val x₂.property x₄.property (h₂₃.trans h₃₄)
  obtain ⟨m14⟩ := actualWeightedChosenPivotOverlap_exists_any_pivots w i l hi hl v₁ v₄ r₁ r₄ hC₁ hC₄
    x₁.val x₄.val x₁.property x₄.property (h₁₂.trans (h₂₃.trans h₃₄))
  obtain ⟨C123⟩ := actualWeightedCoherentTriple_exists hi hj hk m12 m23 m13
  obtain ⟨C124⟩ := actualWeightedCoherentTriple_exists hi hj hl m12 m24 m14
  obtain ⟨C134⟩ := actualWeightedCoherentTriple_exists hi hk hl m13 m34 m14
  obtain ⟨C234⟩ := actualWeightedCoherentTriple_exists hj hk hl m23 m34 m24
  have hU := actualWeightedCoherentFour_open_center C123 C124 C134 C234
  refine ⟨m12,m13,m14,m23,m24,m34,C123,C124,C134,C234,
    actualWeightedCoherentFour_phase_identity C123 C124 C134 C234,
    hU.1,hU.2,actualWeightedCoherentFour_invariant C123 C124 C134 C234,?_⟩
  intro a ha
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := actualWeightedCoherentFour_route_domains C123 C124 C134 C234 a ha
  exact ⟨h1,h2,h3,h4,h5,h6,h7,actualWeightedCoherentFour_routes C123 C124 C134 C234 a ha⟩

#print axioms raw_actual_weighted_coherent_four

end CannasHarness.RawChapter24ActualWeightedCoherentFour
