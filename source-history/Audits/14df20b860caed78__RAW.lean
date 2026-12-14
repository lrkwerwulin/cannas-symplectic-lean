import CannasHarness.Chapter17ActualMetricLaplacianChartTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_native_signed_delta_same_actual_overlap {d k l : ℕ}
    (h : (k+1)+l=d) (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d))
    (he : PositiveSmoothOverlap e) (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d (k+1)) (ha : ContDiffOn ℝ ∞ a e.target)
    (x : CoordSpace d) (hx : x ∈ e.source) :
    (metricCodifferential G h a (e x)).compContinuousLinearMap (fderiv ℝ e x) =
      (-1 : ℝ)^(d*((k+1)+1)+1) •
        coordinateMetricStar (mirrorEdgeDegree h) (actualChartPullMetric e G x)
          (ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (fun z => coordinateMetricStar h (actualChartPullMetric e G z)
              ((a (e z)).compContinuousLinearMap (fderiv ℝ e z))) x)) :=
  metricCodifferential_actual_chart_overlap h e he G hG hp a ha hx

theorem raw_Ch17_1_native_Laplacian_actual_tangent_pullback {d k l : ℕ}
    (h : k+l=d) (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d))
    (he : PositiveSmoothOverlap e) (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a e.target)
    (x : CoordSpace d) (hx : x ∈ e.source) (v : Fin k → CoordSpace d) :
    metricLaplacian G h a (e x) (fderiv ℝ e x ∘ v) =
      metricLaplacian (actualChartPullMetric e G) h
        (fun p => (a (e p)).compContinuousLinearMap (fderiv ℝ e p)) x v :=
  congrArg (fun b : CoordAlt d k => b v) (metricLaplacian_actual_chart_overlap h e he G hG hp a ha hx)

theorem raw_Ch17_1_native_bottom_delta_d_covariance {d l : ℕ}
    (h : 0+(l+1)=d) (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d))
    (he : PositiveSmoothOverlap e) (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d 0) (ha : ContDiffOn ℝ ∞ a e.target)
    (x : CoordSpace d) (hx : x ∈ e.source) :
    (metricLaplacian G h a (e x)).compContinuousLinearMap (fderiv ℝ e x) =
      metricCodifferential (actualChartPullMetric e G) (fromLowerEdgeDegree h)
        (frameExterior (actualChartPullForm e a)) x := by
  have eq := metricLaplacian_actual_chart_overlap h e he G hG hp a ha hx
  change (metricLaplacian G h a (e x)).compContinuousLinearMap (fderiv ℝ e x) =
    metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a) x at eq
  rw [show metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a) =
    metricCodifferential (actualChartPullMetric e G) (fromLowerEdgeDegree h)
      (frameExterior (actualChartPullForm e a)) by simp [metricLaplacian,metricIncoming,metricOutgoing]] at eq
  exact eq

theorem raw_Ch17_1_native_top_d_delta_covariance {d k : ℕ}
    (h : (k+1)+0=d) (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d))
    (he : PositiveSmoothOverlap e) (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d (k+1)) (ha : ContDiffOn ℝ ∞ a e.target)
    (x : CoordSpace d) (hx : x ∈ e.source) :
    (metricLaplacian G h a (e x)).compContinuousLinearMap (fderiv ℝ e x) =
      frameExterior (metricCodifferential (actualChartPullMetric e G) h (actualChartPullForm e a)) x := by
  have eq := metricLaplacian_actual_chart_overlap h e he G hG hp a ha hx
  change (metricLaplacian G h a (e x)).compContinuousLinearMap (fderiv ℝ e x) =
    metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a) x at eq
  rw [show metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a) =
    frameExterior (metricCodifferential (actualChartPullMetric e G) h (actualChartPullForm e a))
    by simp [metricLaplacian,metricIncoming,metricOutgoing]] at eq
  exact eq

theorem raw_Ch17_1_actual_smooth_operator_in_pulled_chart {d k l : ℕ}
    (h : k+l=d) (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d))
    (he : PositiveSmoothOverlap e) (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a e.target) :
    ContDiffOn ℝ ∞ (metricLaplacian (actualChartPullMetric e G) h
      (fun p => (a (e p)).compContinuousLinearMap (fderiv ℝ e p))) e.source :=
  (metricLaplacian_actual_chart_overlap_smooth h e he G hG hp a ha).1

theorem raw_Ch17_1_native_dimension_zero_both_missing_terms
    (F : CoordSpace 0 → CoordSpace 0) (G : CoordSpace 0 → RealMetricMatrix 0)
    (a : CoordField 0 0) (x : CoordSpace 0) :
    actualChartPullForm F (metricLaplacian G (rfl : 0+0=0) a) x = 0 := by
  have eq : metricLaplacian G (rfl : 0+0=0) a = 0 := by
    simp [metricLaplacian,metricIncoming,metricOutgoing]
  rw [eq,actualChartPullForm_zero]
  rfl

#print axioms raw_Ch17_1_native_signed_delta_same_actual_overlap
#print axioms raw_Ch17_1_native_Laplacian_actual_tangent_pullback
#print axioms raw_Ch17_1_native_bottom_delta_d_covariance
#print axioms raw_Ch17_1_native_top_d_delta_covariance
#print axioms raw_Ch17_1_actual_smooth_operator_in_pulled_chart
#print axioms raw_Ch17_1_native_dimension_zero_both_missing_terms
