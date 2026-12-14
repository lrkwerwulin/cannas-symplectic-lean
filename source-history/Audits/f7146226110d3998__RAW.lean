import CannasHarness.Chapter17ActualHodgeBoundaryPrimitiveOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_all_degree_wedge_actual_derivative_slots {d k l : ℕ}
    (F : CoordSpace d → CoordSpace d) (a : CoordField d k) (b : CoordField d l)
    (x : CoordSpace d) (v : Fin (k+l) → CoordSpace d) :
    actualExteriorWedge (a (F x)) (b (F x)) (fderiv ℝ F x ∘ v) =
      actualExteriorWedge ((a (F x)).compContinuousLinearMap (fderiv ℝ F x))
        ((b (F x)).compContinuousLinearMap (fderiv ℝ F x)) v :=
  congrArg (fun w : CoordAlt d (k+l) => w v)
    (congrFun (actualChartPullForm_actualExteriorWedge F a b) x)

theorem raw_Ch17_1_original_next_to_top_boundary_slots_on_positive_overlap {k l : ℕ}
    (e : OpenPartialHomeomorph (CoordSpace (k+l+1)) (CoordSpace (k+l+1))) (he : PositiveSmoothOverlap e)
    (G : CoordSpace (k+l+1) → RealMetricMatrix (k+l+1)) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) (k+1))
    (x : CoordSpace (k+l+1)) (hx : x ∈ e.source) (v : Fin (k+l) → CoordSpace (k+l+1)) :
    actualExteriorWedge (a (e x)) (coordinateMetricStar (Nat.add_right_comm k 1 l) (G (e x)) (b (e x)))
        (fderiv ℝ (fun z => e z) x ∘ v) =
      actualExteriorWedge ((a (e x)).compContinuousLinearMap (fderiv ℝ (fun z => e z) x))
        (coordinateMetricStar (Nat.add_right_comm k 1 l) (actualChartPullMetric e G x)
          ((b (e x)).compContinuousLinearMap (fderiv ℝ (fun z => e z) x))) v :=
  congrArg (fun w : CoordAlt (k+l+1) (k+l) => w v)
    (actualHodgeBoundaryPrimitive_overlap (Nat.add_right_comm k 1 l) e he G hp a b hx)

theorem raw_Ch17_1_original_next_to_top_boundary_is_smooth_on_true_source {k l : ℕ}
    (e : OpenPartialHomeomorph (CoordSpace (k+l+1)) (CoordSpace (k+l+1))) (he : PositiveSmoothOverlap e)
    (G : CoordSpace (k+l+1) → RealMetricMatrix (k+l+1))
    (hG : ∀ i j : Fin (k+l+1), ContDiffOn ℝ ∞ (fun y => G y i j) e.target)
    (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a : CoordField (k+l+1) k) (b : CoordField (k+l+1) (k+1))
    (ha : ContDiffOn ℝ ∞ a e.target) (hb : ContDiffOn ℝ ∞ b e.target) :
    ContDiffOn ℝ ∞ (fun x =>
      actualExteriorWedge ((a (e x)).compContinuousLinearMap (fderiv ℝ (fun z => e z) x))
        (coordinateMetricStar (Nat.add_right_comm k 1 l) (actualChartPullMetric e G x)
          ((b (e x)).compContinuousLinearMap (fderiv ℝ (fun z => e z) x)))) e.source :=
  (actualHodgeBoundaryPrimitive_overlap_smooth (Nat.add_right_comm k 1 l) e he G hG hp a b ha hb).2.1

#print axioms raw_Ch17_1_all_degree_wedge_actual_derivative_slots
#print axioms raw_Ch17_1_original_next_to_top_boundary_slots_on_positive_overlap
#print axioms raw_Ch17_1_original_next_to_top_boundary_is_smooth_on_true_source
