import CannasHarness.Chapter17ActualVariableMetricLaplacianStar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Matrix
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_variable_delta_literal_signed_Frechet_stars {d k l : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (h : (k+1)+l=d)
    (a : CoordField d (k+1)) (x : CoordSpace d) :
    metricCodifferential G h a x =
      (-1 : ℝ)^(d*((k+1)+1)+1) • (Real.sqrt (G x).det •
        coordinateHodgeStar (mirrorEdgeDegree h) (hodgeRowPull (G x)⁻¹ (l+1)
          (ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (fun y =>
              Real.sqrt (G y).det • coordinateHodgeStar h (hodgeRowPull (G y)⁻¹ (k+1) (a y))) x)))) :=
  rfl

theorem raw_Ch17_1_variable_Laplacian_commutes_with_actual_star {d k l : ℕ}
    (U : Set (CoordSpace d)) (hU : IsOpen U) (G : CoordSpace d → RealMetricMatrix d)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (h : k+l=d) (a : CoordField d k) (x : CoordSpace d) (hx : x ∈ U) :
    metricLaplacian G ((Nat.add_comm l k).trans h)
      (fun y => coordinateMetricStar h (G y) (a y)) x =
      coordinateMetricStar h (G x) (metricLaplacian G h a x) :=
  metricLaplacian_star_commutes_on_open G hU hp h a hx

theorem raw_Ch17_1_variable_Laplacian_extend_outside_irrelevant {d k l : ℕ}
    (U : Set (CoordSpace d)) (hU : IsOpen U) (h : k+l=d)
    (G H : CoordSpace d → RealMetricMatrix d) (a b : CoordField d k)
    (hG : ∀ x ∈ U, G x=H x) (hab : ∀ x ∈ U, a x=b x)
    (x : CoordSpace d) (hx : x ∈ U) :
    metricLaplacian G h a x = metricLaplacian H h b x :=
  metricLaplacian_eqOn_open hU h (fun y hy => hG y hy) (fun y hy => hab y hy) hx

theorem raw_Ch17_1_variable_bottom_scalar_incoming_zero {d : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (a : CoordField d 0) :
    metricIncoming G (Nat.zero_add d) a = 0 := rfl

theorem raw_Ch17_1_variable_top_outgoing_and_literal_exterior_zero {d : ℕ}
    (G : CoordSpace d → RealMetricMatrix d) (a : CoordField d d) :
    metricOutgoing G (Nat.add_zero d) a = 0 ∧ frameExterior a = 0 :=
  ⟨rfl,frameExterior_top a⟩

theorem raw_Ch17_1_variable_dimension_zero_both_terms {G : CoordSpace 0 → RealMetricMatrix 0}
    (a : CoordField 0 0) : metricLaplacian G (rfl : 0+0=0) a = 0 := by
  simp [metricLaplacian,metricIncoming,metricOutgoing]

theorem raw_Ch17_1_variable_native_Laplacian_smooth {d k l : ℕ}
    (U : Set (CoordSpace d)) (hU : IsOpen U) (h : k+l=d)
    (G : CoordSpace d → RealMetricMatrix d) (a : CoordField d k)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (metricLaplacian G h a) U :=
  metricLaplacian_contDiffOn_open hU G h hG hp ha

#print axioms raw_Ch17_1_variable_delta_literal_signed_Frechet_stars
#print axioms raw_Ch17_1_variable_Laplacian_commutes_with_actual_star
#print axioms raw_Ch17_1_variable_Laplacian_extend_outside_irrelevant
#print axioms raw_Ch17_1_variable_bottom_scalar_incoming_zero
#print axioms raw_Ch17_1_variable_top_outgoing_and_literal_exterior_zero
#print axioms raw_Ch17_1_variable_dimension_zero_both_terms
#print axioms raw_Ch17_1_variable_native_Laplacian_smooth
