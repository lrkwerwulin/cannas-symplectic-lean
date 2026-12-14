import CannasHarness.Chapter17ActualSmoothMetricHodgeStar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Matrix
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_variable_metric_uses_actual_positive_volume {d k l : ℕ} (h : k+l=d)
    (G : RealMetricMatrix d) (hg : PositiveCoordinateMetric G)
    (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    coordinateMetricStar h G (coordinateGGram G u) v =
      Real.sqrt G.det * (Matrix.det (hodgeJoinedFrame h u v) : ℝ) := by
  rw [coordinateMetricStar_GGram h G hg,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    metricVolumeTail_eval,allDegreeDet_eval]

theorem raw_Ch17_1_actual_star_smooth_in_real_coordinate_domain {d k l : ℕ}
    (U : Set (CoordSpace d)) (G : CoordSpace d → RealMetricMatrix d)
    (α : CoordSpace d → CoordAlt d k) (h : k+l=d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hP : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞
      (fun x => Real.sqrt (G x).det • coordinateHodgeStar h (hodgeRowPull (G x)⁻¹ k (α x))) U :=
  coordinateMetricStar_contDiffOn U G α h hG hP hα

theorem raw_Ch17_1_metric_one_recovers_the_original_star {d k l : ℕ}
    (h : k+l=d) (α : CoordAlt d k) :
    coordinateMetricStar h (1 : RealMetricMatrix d) α = coordinateHodgeStar h α :=
  coordinateMetricStar_one h α

#print axioms raw_Ch17_1_variable_metric_uses_actual_positive_volume
#print axioms raw_Ch17_1_actual_star_smooth_in_real_coordinate_domain
#print axioms raw_Ch17_1_metric_one_recovers_the_original_star
