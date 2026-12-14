import CannasHarness.Chapter17ActualVariableMetricHodgePairing
import CannasHarness.Chapter17ActualHodgeSmoothChartOverlap

/-! The actual variable metric pointwise integrand has the same
scalar coefficient on genuine positive smooth overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

theorem actualCoordinateMetricVolume_axes (G : RealMetricMatrix d) :
    actualCoordinateMetricVolume G euclideanAxis = Real.sqrt G.det := by
  rw [actualCoordinateMetricVolume,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,allDegreeDet_euclidean_axes,mul_one]

theorem coordinateMetricPointwisePairing_pull (h : k+l=d) (A G : RealMetricMatrix d)
    (ha : 0<A.det) (hG : PositiveCoordinateMetric G) (a b : CoordAlt d k) :
    coordinateMetricPointwisePairing (pulledCoordinateMetric A G)
      (hodgeRowPull A k a) (hodgeRowPull A k b) = coordinateMetricPointwisePairing G a b := by
  have he := hodgeRowPull_topWedge A h a (coordinateMetricStar h G b)
  rw [actualTopWedge_metricStar_is_pairing_volume,map_smul,
    hodgeRowPull_coordinate_metric_volume A G ha,coordinateMetricStar_pull h A G ha hG,
    actualTopWedge_metricStar_is_pairing_volume] at he
  have hv := congrArg (fun v : CoordAlt d d => v euclideanAxis) he
  change (coordinateMetricPointwisePairing G a b •
    actualCoordinateMetricVolume (pulledCoordinateMetric A G)) euclideanAxis =
    (coordinateMetricPointwisePairing (pulledCoordinateMetric A G)
      (hodgeRowPull A k a) (hodgeRowPull A k b) •
        actualCoordinateMetricVolume (pulledCoordinateMetric A G)) euclideanAxis at hv
  rw [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,smul_eq_mul,actualCoordinateMetricVolume_axes] at hv
  have hp := coordinateMetric_det_positive _ (pulledCoordinateMetric_positive A G ha.ne' hG)
  exact mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr hp) hv.symm

theorem coordinateMetricPointwisePairing_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Set X)
    (G : X → RealMetricMatrix d) (a b : X → CoordAlt d k)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x => coordinateMetricPointwisePairing (G x) (a x) (b x)) U := by
  have hB : ContDiffOn ℝ ∞ (fun x => hodgeRowPull (G x)⁻¹ k (b x)) U :=
    hodgeRowPull_contDiffOn U (fun x => (G x)⁻¹) b
      (coordinateMatrix_inverse_entry_contDiffOn U G hG
        (fun x hx => (coordinateMetric_det_positive (G x) (hp x hx)).ne')) hb
  unfold coordinateMetricPointwisePairing actualHodgePointwisePairing
  apply ContDiffOn.sum
  intro s _
  let E := ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)
  exact (E.contDiff.comp_contDiffOn ha).mul (E.contDiff.comp_contDiffOn hB)

theorem coordinateMetricPointwisePairing_actual_overlap (h : k+l=d)
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (G : CoordSpace d → RealMetricMatrix d) (hp : ∀ y ∈ e.target, PositiveCoordinateMetric (G y))
    (a b : CoordSpace d → CoordAlt d k) (x : CoordSpace d) (hx : x ∈ e.source) :
    coordinateMetricPointwisePairing (actualChartPullMetric e G x)
      (actualChartPullForm e a x) (actualChartPullForm e b x) =
    coordinateMetricPointwisePairing (G (e x)) (a (e x)) (b (e x)) := by
  rw [actualChartPullMetric,actualChartPullForm_by_rows,actualChartPullForm_by_rows]
  exact coordinateMetricPointwisePairing_pull h _ _ (he.2.2 x hx)
    (hp (e x) (e.map_source hx)) (a (e x)) (b (e x))

#print axioms actualCoordinateMetricVolume_axes
#print axioms coordinateMetricPointwisePairing_pull
#print axioms coordinateMetricPointwisePairing_contDiffOn
#print axioms coordinateMetricPointwisePairing_actual_overlap
end CannasHarness.Ch17HodgeStar
