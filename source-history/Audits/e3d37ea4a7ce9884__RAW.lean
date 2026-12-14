import CannasHarness.Chapter17ActualVariableMetricHodgePairingOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators Matrix
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_literal_signed_shuffle_is_variable_metric_pairing_volume {d k l : ℕ}
    (h : k+l=d) (G : RealMetricMatrix d) (a b : CoordAlt d k) (w : Fin d → CoordSpace d) :
    (∑ s : CoordSubset d k, orderedComplementOrientation h s *
      a (w ∘ orderedCoordIndex s) * coordinateMetricStar h G b
        (w ∘ orderedCoordIndex (complementaryCoords h s))) =
    (∑ s : CoordSubset d k, a (orderedCoordFrame s) *
      b (hodgeRowAction G⁻¹ ∘ orderedCoordFrame s)) *
        (Real.sqrt G.det * allDegreeDet d w) := by
  rw [← actualTopWedge_signed_shuffle h a (coordinateMetricStar h G b) w,
    actualTopWedge_metricStar_is_pairing_volume,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,coordinateMetricPointwisePairing,actualHodgePointwisePairing,
    actualCoordinateMetricVolume,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  simp only [hodgeRowPull_eval]

theorem raw_Ch17_1_actual_positive_independent_decomposable_pairing {d k : ℕ}
    (G : RealMetricMatrix d) (hSym : Gᵀ=G)
    (hp : ∀ w : CoordSpace d, w ≠ 0 → 0 < w ⬝ᵥ (G *ᵥ w))
    (u : Fin k → CoordSpace d) (hu : ∀ c : CoordSpace k, c ᵥ* Matrix.of u = 0 → c=0) :
    0 < actualHodgePointwisePairing (coordinateGGram G u)
      (hodgeRowPull G⁻¹ k (coordinateGGram G u)) :=
  coordinateMetricPointwisePairing_independent_dual_pos G ⟨hSym,hp⟩ u hu

theorem raw_Ch17_1_literal_pairing_under_true_overlap {d k l : ℕ}
    (h : k+l=d) (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a b : CoordSpace d → CoordAlt d k) (x : CoordSpace d) (hx : x ∈ e.source) :
    coordinateMetricPointwisePairing (actualChartPullMetric e G x)
      ((a (e x)).compContinuousLinearMap (fderiv ℝ e x))
      ((b (e x)).compContinuousLinearMap (fderiv ℝ e x)) =
    coordinateMetricPointwisePairing (G (e x)) (a (e x)) (b (e x)) :=
  coordinateMetricPointwisePairing_actual_overlap h e he G hp a b x hx

#print axioms raw_Ch17_1_literal_signed_shuffle_is_variable_metric_pairing_volume
#print axioms raw_Ch17_1_actual_positive_independent_decomposable_pairing
#print axioms raw_Ch17_1_literal_pairing_under_true_overlap
