import CannasHarness.Chapter17ActualMetricHodgeGradedLaplacian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_native_d_Laplacian_actual_Germ {d k l : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (U : Set (CoordSpace d)) (hU : IsOpen U)
    (h : (k+1)+l=d) (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a U) (x : CoordSpace d) (hx : x ∈ U) :
    ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (metricLaplacian G (lowerEdgeDegree h) a) x) =
      metricLaplacian G h (fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ a y)) x :=
  frameExterior_metricLaplacian_edge_commutes_on_open hU G h hG hp ha hx

theorem raw_Ch17_1_native_delta_Laplacian_actual_printed_sign {d k l : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (U : Set (CoordSpace d)) (hU : IsOpen U)
    (h : (k+1)+l=d) (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField d (k+1)) (ha : ContDiffOn ℝ ∞ a U) (x : CoordSpace d) (hx : x ∈ U) :
    (-1 : ℝ)^(d*((k+1)+1)+1) • coordinateMetricStar (mirrorEdgeDegree h) (G x)
      (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ
        (fun y => coordinateMetricStar h (G y) (metricLaplacian G h a y)) x)) =
    metricLaplacian G (lowerEdgeDegree h)
      (fun y => (-1 : ℝ)^(d*((k+1)+1)+1) • coordinateMetricStar (mirrorEdgeDegree h) (G y)
        (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ
          (fun z => coordinateMetricStar h (G z) (a z)) y))) x :=
  metricCodifferential_metricLaplacian_edge_commutes_on_open hU G h hG hp ha hx

theorem raw_Ch17_1_native_bottom_and_top_adjacent_edges {d : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (U : Set (CoordSpace d)) (hU : IsOpen U)
    (h : 1+0=d) (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField d 0) (b : CoordField d 1)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    Set.EqOn (frameExterior (metricLaplacian G (lowerEdgeDegree (k:=0) h) a))
      (metricLaplacian G h (frameExterior a)) U ∧
    Set.EqOn (metricCodifferential G h (metricLaplacian G h b))
      (metricLaplacian G (lowerEdgeDegree (k:=0) h) (metricCodifferential G h b)) U :=
  ⟨frameExterior_metricLaplacian_edge_commutes_on_open hU G h hG hp ha,
    metricCodifferential_metricLaplacian_edge_commutes_on_open hU G h hG hp hb⟩

theorem raw_Ch17_1_native_top_exterior_is_zero_after_Laplacian {d : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (a : CoordField d d) :
    frameExterior (metricLaplacian G (Nat.add_zero d) a) = 0 :=
  frameExterior_top _

theorem raw_Ch17_1_native_degree_one_to_zero_preserves_local_harmonic {d l : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (U : Set (CoordSpace d)) (hU : IsOpen U)
    (h : 1+l=d) (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (b : CoordField d 1) (hb : ContDiffOn ℝ ∞ b U)
    (H : ∀ x ∈ U, metricLaplacian G h b x = 0) (x : CoordSpace d) (hx : x ∈ U) :
    metricLaplacian G (lowerEdgeDegree (k:=0) h) (metricCodifferential G h b) x = 0 :=
  metricCodifferential_preserves_metric_harmonic_on_open hU G h hG hp hb (fun y hy => H y hy) hx

#print axioms raw_Ch17_1_native_d_Laplacian_actual_Germ
#print axioms raw_Ch17_1_native_delta_Laplacian_actual_printed_sign
#print axioms raw_Ch17_1_native_bottom_and_top_adjacent_edges
#print axioms raw_Ch17_1_native_top_exterior_is_zero_after_Laplacian
#print axioms raw_Ch17_1_native_degree_one_to_zero_preserves_local_harmonic
