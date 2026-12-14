import CannasHarness.Chapter17ActualAllDegreeMetricHodgePositivity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators Matrix
open CannasHarness.Ch17HodgeStar CannasHarness.Ch17ScalarHodge

theorem raw_Ch17_actual_oriented_positive_metric_rebase {d : ℕ}
    (G : RealMetricMatrix d) (hg : Gᵀ=G)
    (hp : ∀ v : CoordSpace d, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v)) :
    ∃ A : RealMetricMatrix d, 0<A.det ∧ A*G*Aᵀ=1 :=
  actualSPD_exists_positive_orthonormal_rows G ⟨hg,hp⟩

theorem raw_Ch17_literal_inverse_metric_coefficient_strictly_positive {d k : ℕ}
    (G : RealMetricMatrix d) (hg : Gᵀ=G)
    (hp : ∀ v : CoordSpace d, v ≠ 0 → 0 < v ⬝ᵥ (G *ᵥ v))
    (a : CoordAlt d k) (ha : a ≠ 0) :
    0 < ∑ s : CoordSubset d k, a (orderedCoordFrame s) *
      a (hodgeRowAction G⁻¹ ∘ orderedCoordFrame s) := by
  simpa only [coordinateMetricPointwisePairing,actualHodgePointwisePairing,hodgeRowPull_eval] using
    coordinateMetricPointwisePairing_pos G ⟨hg,hp⟩ a ha

theorem raw_Ch17_literal_same_metric_integrand_strictly_positive {d k l : ℕ}
    (h : k+l=d) (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G)
    (a : CoordAlt d k) (ha : a ≠ 0) :
    0 < actualTopWedge h a
      (Real.sqrt G.det • coordinateHodgeStar h (hodgeRowPull G⁻¹ k a)) euclideanAxis :=
  actualTopWedge_metricStar_self_positive_on_axes h G hG a ha

theorem raw_Ch17_literal_same_arbitrary_form_length_zero {d k : ℕ}
    (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) (a : CoordAlt d k) :
    actualHodgePointwisePairing a (hodgeRowPull G⁻¹ k a) = 0 ↔ a=0 :=
  coordinateMetricPointwisePairing_self_zero_iff G hG a

#print axioms raw_Ch17_actual_oriented_positive_metric_rebase
#print axioms raw_Ch17_literal_inverse_metric_coefficient_strictly_positive
#print axioms raw_Ch17_literal_same_metric_integrand_strictly_positive
#print axioms raw_Ch17_literal_same_arbitrary_form_length_zero
