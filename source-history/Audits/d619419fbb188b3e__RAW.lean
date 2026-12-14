import CannasHarness.Chapter17ActualHodgeSmoothChartOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Matrix
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_actual_smooth_transition_star_pullback {d k l : ℕ} (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (α : CoordSpace d → CoordAlt d k) (x : CoordSpace d) (hx : x ∈ e.source) :
    (coordinateMetricStar h (G (e x)) (α (e x))).compContinuousLinearMap (fderiv ℝ e x) =
      coordinateMetricStar h (actualChartPullMetric e G x)
        ((α (e x)).compContinuousLinearMap (fderiv ℝ e x)) :=
  coordinateMetricStar_actual_overlap h e he G hp α x hx

theorem raw_Ch17_1_actual_metric_volume_density_in_chart_transition {d : ℕ}
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (x : CoordSpace d) (hx : x ∈ e.source) :
    Real.sqrt (actualChartPullMetric e G x).det =
      (coordinateDerivativeRows e x).det * Real.sqrt (G (e x)).det :=
  pulledCoordinateMetric_volume_density (coordinateDerivativeRows e x) (G (e x)) (he.2.2 x hx)

theorem raw_Ch17_1_metric_is_actual_derivative_pullback {d : ℕ}
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d))
    (G : CoordSpace d → RealMetricMatrix d) (x a b : CoordSpace d) :
    a ⬝ᵥ (actualChartPullMetric e G x *ᵥ b) =
      fderiv ℝ e x a ⬝ᵥ (G (e x) *ᵥ fderiv ℝ e x b) :=
  actualChartPullMetric_eval e G x a b

#print axioms raw_Ch17_1_actual_smooth_transition_star_pullback
#print axioms raw_Ch17_1_actual_metric_volume_density_in_chart_transition
#print axioms raw_Ch17_1_metric_is_actual_derivative_pullback
