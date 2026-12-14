import CannasHarness.Chapter17ActualVariableMetricHodgeStar

/-! The actual positive metric, normalized volume and Hodge star
under every positive-determinant coordinate derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000

noncomputable section
open Function
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

/-- In row-frame convention A sends coordinate vectors to their
actual old-coordinate vectors; the pulled metric is A G Aᵀ. -/
def pulledCoordinateMetric (A G : RealMetricMatrix d) : RealMetricMatrix d :=
  A*G*Aᵀ

theorem pulledCoordinateMetric_eval (A G : RealMetricMatrix d) (x y : CoordSpace d) :
    x ⬝ᵥ (pulledCoordinateMetric A G *ᵥ y) =
      hodgeRowAction A x ⬝ᵥ (G *ᵥ hodgeRowAction A y) := by
  rw [pulledCoordinateMetric,hodgeRowAction_vecMul A x,hodgeRowAction_vecMul A y,
    Matrix.mulVec_vecMul,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

theorem pulledCoordinateMetric_positive (A G : RealMetricMatrix d) (ha : A.det ≠ 0)
    (hg : PositiveCoordinateMetric G) :
    PositiveCoordinateMetric (pulledCoordinateMetric A G) := by
  refine ⟨?_,?_⟩
  · rw [pulledCoordinateMetric,Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,hg.1,Matrix.mul_assoc]
  · intro v hv
    rw [pulledCoordinateMetric_eval]
    apply hg.2
    intro hz
    have he := congrArg (hodgeRowAction A⁻¹) hz
    rw [hodgeRowAction_comp_matrix,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha),
      hodgeRowAction_one,map_zero] at he
    exact hv he

theorem pulledCoordinateMetric_det (A G : RealMetricMatrix d) :
    (pulledCoordinateMetric A G).det = A.det^2 * G.det := by
  rw [pulledCoordinateMetric,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

theorem pulledCoordinateMetric_volume_density (A G : RealMetricMatrix d) (ha : 0<A.det) :
    Real.sqrt (pulledCoordinateMetric A G).det = A.det * Real.sqrt G.det := by
  rw [pulledCoordinateMetric_det,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

theorem hodgeRowAction_volume_scale (A : RealMetricMatrix d) (v : Fin d → CoordSpace d) :
    allDegreeDet d (hodgeRowAction A ∘ v) = A.det * allDegreeDet d v := by
  rw [allDegreeDet_eval,allDegreeDet_eval]
  let V : RealMetricMatrix d := Matrix.of v
  have he : (hodgeRowAction A ∘ v : RealMetricMatrix d) = V * A := by
    ext i j
    exact congrFun (hodgeRowAction_vecMul A (v i)) j
  change Matrix.det (hodgeRowAction A ∘ v) = A.det * Matrix.det V
  rw [he,Matrix.det_mul,mul_comm]

/-- The genuine normalized metric volume covector. -/
def actualCoordinateMetricVolume (G : RealMetricMatrix d) : CoordAlt d d :=
  Real.sqrt G.det • allDegreeDet d

theorem hodgeRowPull_coordinate_metric_volume (A G : RealMetricMatrix d) (ha : 0<A.det) :
    hodgeRowPull A d (actualCoordinateMetricVolume G) =
      actualCoordinateMetricVolume (pulledCoordinateMetric A G) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,actualCoordinateMetricVolume,actualCoordinateMetricVolume,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,smul_eq_mul,hodgeRowAction_volume_scale,pulledCoordinateMetric_volume_density A G ha]
  ring

theorem hodgeRowPull_GGram_pull_metric (A G : RealMetricMatrix d) (u : Fin k → CoordSpace d) :
    hodgeRowPull A k (coordinateGGram G (hodgeRowAction A ∘ u)) =
      coordinateGGram (pulledCoordinateMetric A G) u := by
  unfold coordinateGGram
  rw [hodgeRowPull_gram_adjoint]
  congr 1
  funext j
  change hodgeRowAction Aᵀ (hodgeRowAction G (hodgeRowAction A (u j))) =
      hodgeRowAction (pulledCoordinateMetric A G) (u j)
  rw [hodgeRowAction_comp_matrix,hodgeRowAction_comp_matrix,pulledCoordinateMetric,Matrix.mul_assoc]

private theorem coordinateMetricStar_pull_gram (h : k+l=d) (A G : RealMetricMatrix d)
    (ha : 0<A.det) (hg : PositiveCoordinateMetric G) (u : Fin k → CoordSpace d) :
    hodgeRowPull A l (coordinateMetricStar h G (coordinateGGram G (hodgeRowAction A ∘ u))) =
      coordinateMetricStar h (pulledCoordinateMetric A G)
        (hodgeRowPull A k (coordinateGGram G (hodgeRowAction A ∘ u))) := by
  rw [hodgeRowPull_GGram_pull_metric,coordinateMetricStar_GGram h G hg,
    coordinateMetricStar_GGram h _ (pulledCoordinateMetric_positive A G ha.ne' hg)]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    metricVolumeTail_eval,metricVolumeTail_eval,hodgeJoinedFrame_comp,hodgeRowAction_volume_scale,
    pulledCoordinateMetric_volume_density A G ha,smul_eq_mul,smul_eq_mul]
  ring

private def coordinateMetricStarOp (h : k+l=d) (G : RealMetricMatrix d) :
    CoordAlt d k →L[ℝ] CoordAlt d l :=
  Real.sqrt G.det • (coordinateHodgeStar h).comp (hodgeRowPull G⁻¹ k)

private theorem coordinateMetricStarOp_apply (h : k+l=d) (G : RealMetricMatrix d) (α : CoordAlt d k) :
    coordinateMetricStarOp h G α = coordinateMetricStar h G α := rfl

/-- The true star and metric pullback commute under an actual
orientation-preserving matrix, not just a Euclidean isometry. -/
theorem coordinateMetricStar_pull (h : k+l=d) (A G : RealMetricMatrix d)
    (ha : 0<A.det) (hg : PositiveCoordinateMetric G) (α : CoordAlt d k) :
    hodgeRowPull A l (coordinateMetricStar h G α) =
      coordinateMetricStar h (pulledCoordinateMetric A G) (hodgeRowPull A k α) := by
  let L := (hodgeRowPull A l).comp (coordinateMetricStarOp h G)
  let R := (coordinateMetricStarOp h (pulledCoordinateMetric A G)).comp (hodgeRowPull A k)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr ha.ne'
  have hG : IsUnit G.det := isUnit_iff_ne_zero.mpr (coordinateMetric_det_positive G hg).ne'
  have htest (s : CoordSubset d k) : L (coordinateWedge s) = R (coordinateWedge s) := by
    let u : Fin k → CoordSpace d :=
      hodgeRowAction A⁻¹ ∘ hodgeRowAction G⁻¹ ∘ orderedCoordFrame s
    have he : coordinateGGram G (hodgeRowAction A ∘ u) = coordinateWedge s := by
      rw [coordinateGGram,← metricGramWedge_ordered_frame s]
      congr 1
      funext j
      change hodgeRowAction G (hodgeRowAction A (hodgeRowAction A⁻¹
        (hodgeRowAction G⁻¹ (orderedCoordFrame s j)))) = orderedCoordFrame s j
      rw [hodgeRowAction_comp_matrix A⁻¹ A,Matrix.nonsing_inv_mul A hA,
        hodgeRowAction_one,hodgeRowAction_comp_matrix G⁻¹ G,
        Matrix.nonsing_inv_mul G hG,hodgeRowAction_one]
    change hodgeRowPull A l (coordinateMetricStar h G (coordinateWedge s)) =
      coordinateMetricStar h (pulledCoordinateMetric A G) (hodgeRowPull A k (coordinateWedge s))
    rw [← he]
    exact coordinateMetricStar_pull_gram h A G ha hg u
  change L α = R α
  rw [← coordinateWedge_basis_expansion α]
  simp only [map_sum,map_smul,htest]

#print axioms pulledCoordinateMetric_eval
#print axioms pulledCoordinateMetric_positive
#print axioms pulledCoordinateMetric_det
#print axioms pulledCoordinateMetric_volume_density
#print axioms hodgeRowAction_volume_scale
#print axioms hodgeRowPull_coordinate_metric_volume
#print axioms hodgeRowPull_GGram_pull_metric
#print axioms coordinateMetricStar_pull
end CannasHarness.Ch17HodgeStar
