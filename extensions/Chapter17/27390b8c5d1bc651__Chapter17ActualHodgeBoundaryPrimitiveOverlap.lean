import CannasHarness.Chapter17ActualArbitraryDegreeWedgePullback
import CannasHarness.Chapter17ActualVariableMetricCodifferential

/-! Real next-to-top boundary primitive for the original signed
Hodge adjoint exercise: actual chart compatibility, no integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

/-- This is the identical actual wedge used in the pointwise
Hodge boundary-density theorem, not a supplied differential form. -/
def actualHodgeBoundaryPrimitive (h : (k+1)+l=d) (G : CoordSpace d → RealMetricMatrix d)
    (a : CoordField d k) (b : CoordField d (k+1)) : CoordField d (k+l) :=
  fun x => actualExteriorWedge (a x) (metricFieldStar G h b x)

theorem actualHodgeBoundaryPrimitive_contDiffOn {U : Set (CoordSpace d)}
    (h : (k+1)+l=d) (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (a : CoordField d k) (b : CoordField d (k+1))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (actualHodgeBoundaryPrimitive h G a b) U :=
  actualExteriorWedge_contDiffOn U a (metricFieldStar G h b) ha
    (metricFieldStar_contDiffOn G h hG hp hb)

/-- Pull back the original boundary primitive under the very same
native oriented smooth chart overlap that transports the metric. -/
theorem actualHodgeBoundaryPrimitive_overlap (h : (k+1)+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (b : CoordField d (k+1)) :
    Set.EqOn (actualChartPullForm e (actualHodgeBoundaryPrimitive h G a b))
      (actualHodgeBoundaryPrimitive h (actualChartPullMetric e G)
        (actualChartPullForm e a) (actualChartPullForm e b)) e.source := by
  intro x hx
  have hW := congrFun (actualChartPullForm_actualExteriorWedge (fun z => e z) a (metricFieldStar G h b)) x
  have hS := coordinateMetricStar_actual_overlap h e he G hp b x hx
  calc
    _ = actualExteriorWedge (actualChartPullForm e a x)
        (actualChartPullForm e (metricFieldStar G h b) x) := hW
    _ = _ := congrArg (actualExteriorWedge (actualChartPullForm e a x)) hS

/-- Both coordinate representatives actually are smooth on their
open source and target; no arbitrary global extensions enter. -/
theorem actualHodgeBoundaryPrimitive_overlap_smooth (h : (k+1)+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField d k) (b : CoordField d (k+1))
    (ha : ContDiffOn ℝ ∞ a e.target) (hb : ContDiffOn ℝ ∞ b e.target) :
    ContDiffOn ℝ ∞ (actualHodgeBoundaryPrimitive h G a b) e.target ∧
    ContDiffOn ℝ ∞ (actualHodgeBoundaryPrimitive h (actualChartPullMetric e G)
      (actualChartPullForm e a) (actualChartPullForm e b)) e.source ∧
    Set.EqOn (actualChartPullForm e (actualHodgeBoundaryPrimitive h G a b))
      (actualHodgeBoundaryPrimitive h (actualChartPullMetric e G)
        (actualChartPullForm e a) (actualChartPullForm e b)) e.source := by
  have hm : Set.MapsTo (fun x => e x) e.source e.target := fun _ hx => e.map_source hx
  exact ⟨actualHodgeBoundaryPrimitive_contDiffOn h G hG hp a b ha hb,
    actualExteriorWedge_contDiffOn e.source (actualChartPullForm e a)
      (metricFieldStar (actualChartPullMetric e G) h (actualChartPullForm e b))
      (actualChartPullForm_contDiffOn e.source e.target e.open_source e he.1 hm a ha)
      (coordinateMetricStar_actual_overlap_smooth h e he G hp hG b hb),
    actualHodgeBoundaryPrimitive_overlap h e he G hp a b⟩

#print axioms actualHodgeBoundaryPrimitive_contDiffOn
#print axioms actualHodgeBoundaryPrimitive_overlap
#print axioms actualHodgeBoundaryPrimitive_overlap_smooth
end CannasHarness.Ch17HodgeStar
