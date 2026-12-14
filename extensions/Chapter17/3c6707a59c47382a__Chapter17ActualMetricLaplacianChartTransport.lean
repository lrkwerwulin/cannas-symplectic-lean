import CannasHarness.Chapter17ActualVariableMetricLaplacianStar
import CannasHarness.Chapter17ActualAllDegreeExteriorChartPullback

/-! Cannas §17.1(2). The actual signed codifferential and Laplacian
are compatible with the same genuine oriented smooth open overlap. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

theorem actualChartPullForm_smul (F : CoordSpace d → CoordSpace d) (c : ℝ)
    (a : CoordField d k) :
    actualChartPullForm F (c • a) = c • actualChartPullForm F a := by
  funext x
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ F x)).map_smul c (a (F x))

theorem actualChartPullForm_add (F : CoordSpace d → CoordSpace d) (a b : CoordField d k) :
    actualChartPullForm F (a+b) = actualChartPullForm F a + actualChartPullForm F b := by
  funext x
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ F x)).map_add (a (F x)) (b (F x))

theorem actualChartPullForm_zero (F : CoordSpace d → CoordSpace d) :
    actualChartPullForm F (0 : CoordField d k) = 0 := by
  funext x
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ F x)).map_zero

theorem actualChartPullMetric_positive_on_overlap
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y)) :
    ∀ x ∈ e.source, PositiveCoordinateMetric (actualChartPullMetric e G x) := by
  intro x hx
  exact pulledCoordinateMetric_positive (coordinateDerivativeRows e x) (G (e x))
    (he.2.2 x hx).ne' (hp (e x) (e.map_source hx))

theorem metricFieldStar_actual_chart_overlap (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) :
    Set.EqOn (actualChartPullForm e (metricFieldStar G h a))
      (metricFieldStar (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source := by
  intro x hx
  exact coordinateMetricStar_actual_overlap h e he G hp a x hx

/-- Both stars and the differentiated field are those of the
actual pulled metric. The inner comparison is an open germ. -/
theorem metricCodifferential_actual_chart_overlap (h : (k+1)+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d (k+1)) (ha : ContDiffOn ℝ ∞ a e.target) :
    Set.EqOn (actualChartPullForm e (metricCodifferential G h a))
      (metricCodifferential (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source := by
  let G' := actualChartPullMetric e G
  let sa := metricFieldStar G h a
  have hsa : DifferentiableOn ℝ sa e.target :=
    (metricFieldStar_contDiffOn G h hG hp ha).differentiableOn (by simp)
  have hs := metricFieldStar_actual_chart_overlap h e he G hp a
  have hd : Set.EqOn (actualChartPullForm e (frameExterior sa))
      (frameExterior (metricFieldStar G' h (actualChartPullForm e a))) e.source :=
    (frameExterior_actualChartPullForm_overlap e he sa hsa).symm.trans
      (frameExterior_eqOn_open e.open_source hs)
  have hg' : Set.EqOn G' G' e.source := fun _ _ => rfl
  have hs' := (metricFieldStar_actual_chart_overlap (mirrorEdgeDegree h) e he G hp
    (frameExterior sa)).trans (metricFieldStar_eqOn (mirrorEdgeDegree h) hg' hd)
  unfold metricCodifferential
  rw [actualChartPullForm_smul]
  intro x hx
  exact congrArg (fun b => printedCodiffSign d (k+1) • b) (hs' hx)

/-- The lower-degree term is differentiated after comparison on
the same source germ; at input degree zero the term really is absent. -/
theorem metricIncoming_actual_chart_overlap (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a e.target) :
    Set.EqOn (actualChartPullForm e (metricIncoming G h a))
      (metricIncoming (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source := by
  cases k with
  | zero =>
    intro x hx
    exact congrFun (actualChartPullForm_zero (k:=0) e) x
  | succ k =>
    have hδs : DifferentiableOn ℝ (metricCodifferential G h a) e.target :=
      (metricCodifferential_contDiffOn_open e.open_target G h hG hp ha).differentiableOn (by simp)
    exact (frameExterior_actualChartPullForm_overlap e he (metricCodifferential G h a) hδs).symm.trans
      (frameExterior_eqOn_open e.open_source (metricCodifferential_actual_chart_overlap h e he G hG hp a ha))

/-- The upper-degree term uses a codifferential on actual equal
open germs; at the top degree no such outward term is inserted. -/
theorem metricOutgoing_actual_chart_overlap (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a e.target) :
    Set.EqOn (actualChartPullForm e (metricOutgoing G h a))
      (metricOutgoing (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source := by
  cases l with
  | zero =>
    intro x hx
    exact congrFun (actualChartPullForm_zero (k:=k) e) x
  | succ l =>
    have hE := frameExterior_actualChartPullForm_overlap e he a (ha.differentiableOn (by simp))
    have hd := metricCodifferential_actual_chart_overlap (fromLowerEdgeDegree h) e he G hG hp
      (frameExterior a) (frameExterior_contDiffOn_open e.open_target ha)
    have hG' : Set.EqOn (actualChartPullMetric e G) (actualChartPullMetric e G) e.source :=
      fun _ _ => rfl
    exact hd.trans (metricCodifferential_eqOn_open e.open_source (fromLowerEdgeDegree h) hG' hE.symm)

/-- The literal variable-metric Laplacian intertwines the actual chart
pullback at every original overlap point; both actual terms were compared. -/
theorem metricLaplacian_actual_chart_overlap (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a e.target) :
    Set.EqOn (actualChartPullForm e (metricLaplacian G h a))
      (metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source := by
  unfold metricLaplacian
  rw [actualChartPullForm_add]
  intro x hx
  exact congrArg₂ (·+·) (metricIncoming_actual_chart_overlap h e he G hG hp a ha hx)
    (metricOutgoing_actual_chart_overlap h e he G hG hp a ha hx)

theorem metricLaplacian_actual_chart_overlap_smooth (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (ha : ContDiffOn ℝ ∞ a e.target) :
    ContDiffOn ℝ ∞ (metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source ∧
      Set.EqOn (actualChartPullForm e (metricLaplacian G h a))
        (metricLaplacian (actualChartPullMetric e G) h (actualChartPullForm e a)) e.source := by
  have hm : Set.MapsTo (fun x => e x) e.source e.target := fun _ hx => e.map_source hx
  refine ⟨metricLaplacian_contDiffOn_open e.open_source (actualChartPullMetric e G) h ?_ ?_ ?_,
    metricLaplacian_actual_chart_overlap h e he G hG hp a ha⟩
  · exact actualChartPullMetric_entry_contDiffOn e.source e.target e.open_source e he.1 hm G hG
  · exact actualChartPullMetric_positive_on_overlap e he G hp
  · exact actualChartPullForm_contDiffOn e.source e.target e.open_source e he.1 hm a ha

#print axioms actualChartPullForm_smul
#print axioms actualChartPullForm_add
#print axioms actualChartPullForm_zero
#print axioms actualChartPullMetric_positive_on_overlap
#print axioms metricFieldStar_actual_chart_overlap
#print axioms metricCodifferential_actual_chart_overlap
#print axioms metricIncoming_actual_chart_overlap
#print axioms metricOutgoing_actual_chart_overlap
#print axioms metricLaplacian_actual_chart_overlap
#print axioms metricLaplacian_actual_chart_overlap_smooth
end CannasHarness.Ch17HodgeStar
