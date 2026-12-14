import CannasHarness.Chapter17ActualHodgeWedgeLeibniz

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_actual_exterior_wedge_concat {d k l : ℕ}
    (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    actualExteriorWedge (metricGramWedge u) (metricGramWedge v) =
      metricGramWedge (Fin.append u v) :=
  actualExteriorWedge_on_gram u v

theorem raw_Ch17_1_same_actual_normalized_top_product {k l : ℕ}
    (a : CoordAlt (k+l) k) (b : CoordAlt (k+l) l) :
    actualExteriorWedge a b = actualTopWedge (rfl : k+l=k+l) a b :=
  actualExteriorWedge_top a b

theorem raw_Ch17_1_same_actual_varying_star_exterior_signed_leibniz {k l : ℕ}
    (U : Set (CoordSpace (k+l+1))) (hU : IsOpen U)
    (G : CoordSpace (k+l+1) → RealMetricMatrix (k+l+1))
    (hG : ∀ i j : Fin (k+l+1), ContDiffOn ℝ ∞ (fun y => G y i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) (k+1))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (x : CoordSpace (k+l+1)) (hx : x ∈ U) :
    ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ
      (fun y => actualExteriorWedge (a y) (coordinateMetricStar (Nat.add_right_comm k 1 l) (G y) (b y))) x) =
      actualTopWedge (Nat.add_right_comm k 1 l) (frameExterior a x)
        (coordinateMetricStar (Nat.add_right_comm k 1 l) (G x) (b x)) +
      (-1 : ℝ)^k • actualTopWedge (rfl : k+(l+1)=k+l+1) (a x)
        (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ
          (fun y => coordinateMetricStar (Nat.add_right_comm k 1 l) (G y) (b y)) x)) :=
  frameExterior_actualHodgeWedge_leibniz_on_open hU G hG hp a b ha hb hx

theorem raw_Ch17_1_same_metric_pointwise_boundary_not_integral {k l : ℕ}
    (U : Set (CoordSpace (k+l+1))) (hU : IsOpen U)
    (G : CoordSpace (k+l+1) → RealMetricMatrix (k+l+1))
    (hG : ∀ i j : Fin (k+l+1), ContDiffOn ℝ ∞ (fun y => G y i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) (k+1))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (x : CoordSpace (k+l+1)) (hx : x ∈ U) :
    frameExterior (fun y => actualExteriorWedge (a y) (coordinateMetricStar (Nat.add_right_comm k 1 l)
      (G y) (b y))) x =
      (coordinateMetricPointwisePairing (G x) (frameExterior a x) (b x) -
        coordinateMetricPointwisePairing (G x) (a x)
          (metricCodifferential G (Nat.add_right_comm k 1 l) b x)) • actualCoordinateMetricVolume (G x) :=
  actualHodgeAdjoint_boundary_density_on_open hU G hG hp a b ha hb hx

#print axioms raw_Ch17_1_actual_exterior_wedge_concat
#print axioms raw_Ch17_1_same_actual_normalized_top_product
#print axioms raw_Ch17_1_same_actual_varying_star_exterior_signed_leibniz
#print axioms raw_Ch17_1_same_metric_pointwise_boundary_not_integral
