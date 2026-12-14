import CannasHarness.Chapter17ActualCoordinateHodgeStarSquare
import CannasHarness.Chapter17ActualMetricHodgePullback
import CannasHarness.Chapter17ActualSmoothMetricHodgeStar

/-! Cannas §17.1(1): the literal square and inverse of the actual
Hodge star of a supplied positive metric in oriented coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff Matrix

namespace CannasHarness.Ch17HodgeStar

variable {d k l : ℕ}

theorem hodgeRowPull_comp_actual (A B : RealMetricMatrix d) (α : CoordAlt d k) :
    hodgeRowPull A k (hodgeRowPull B k α) = hodgeRowPull (A*B) k α := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,hodgeRowPull_eval,hodgeRowPull_eval]
  congr 1
  funext i
  exact hodgeRowAction_comp_matrix A B (v i)

theorem coordinateMetric_inverse_positive_det (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) : 0 < G⁻¹.det := by
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  exact inv_pos.mpr (coordinateMetric_det_positive G hG)

theorem pulledCoordinateMetric_inverse_self (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) :
    pulledCoordinateMetric G⁻¹ G = G⁻¹ := by
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr (coordinateMetric_det_positive G hG).ne'
  rw [pulledCoordinateMetric,Matrix.nonsing_inv_mul G hunit,one_mul,
    Matrix.transpose_nonsing_inv,hG.1]

theorem hodgeRowPull_inverse_metricStar (h : k+l=d) (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (α : CoordAlt d k) :
    hodgeRowPull G⁻¹ l (coordinateMetricStar h G α) =
      (Real.sqrt G.det)⁻¹ • coordinateHodgeStar h α := by
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr (coordinateMetric_det_positive G hG).ne'
  rw [coordinateMetricStar_pull h G⁻¹ G (coordinateMetric_inverse_positive_det G hG) hG α,
    pulledCoordinateMetric_inverse_self G hG,coordinateMetricStar,
    Matrix.nonsing_inv_nonsing_inv G hunit,hodgeRowPull_comp_actual,
    Matrix.mul_nonsing_inv G hunit,hodgeRowPull_one,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Real.sqrt_inv]

/-- The true determinant-normalized Hodge star of the given
positive metric satisfies the original square, in its own coordinates. -/
theorem coordinateMetricStar_square (h : k+l=d) (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (α : CoordAlt d k) :
    coordinateMetricStar ((Nat.add_comm l k).trans h) G (coordinateMetricStar h G α) =
      (-1 : ℝ)^(k*l) • α := by
  let hs : l+k=d := (Nat.add_comm l k).trans h
  have hc : Real.sqrt G.det ≠ 0 := Real.sqrt_ne_zero'.mpr (coordinateMetric_det_positive G hG)
  change Real.sqrt G.det • coordinateHodgeStar hs
    (hodgeRowPull G⁻¹ l (coordinateMetricStar h G α)) = (-1 : ℝ)^(k*l) • α
  rw [hodgeRowPull_inverse_metricStar h G hG, map_smul,smul_smul,
    mul_inv_cancel₀ hc,one_smul,coordinateHodgeStar_square h]

/-- The continuous linear map is the literal metric Hodge star,
not a new operation supplied to the square theorem. -/
def coordinateMetricStarOperator (h : k+l=d) (G : RealMetricMatrix d) :
    CoordAlt d k →L[ℝ] CoordAlt d l :=
  Real.sqrt G.det • (coordinateHodgeStar h).comp (hodgeRowPull G⁻¹ k)

theorem coordinateMetricStarOperator_apply (h : k+l=d) (G : RealMetricMatrix d)
    (α : CoordAlt d k) :
    coordinateMetricStarOperator h G α = coordinateMetricStar h G α := rfl

theorem coordinateMetricStar_squareOperator (h : k+l=d) (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) :
    (coordinateMetricStarOperator ((Nat.add_comm l k).trans h) G).comp
      (coordinateMetricStarOperator h G) =
      (-1 : ℝ)^(k*l) • ContinuousLinearMap.id ℝ (CoordAlt d k) := by
  ext α : 1
  exact coordinateMetricStar_square h G hG α

private theorem metricStarSign_sq (k l : ℕ) :
    (-1 : ℝ)^(k*l) * (-1 : ℝ)^(k*l) = 1 := by
  rw [← mul_pow]
  norm_num

/-- Actual fiber isomorphism with the signed reverse star, for
every supplied positive metric and every pair of complementary degrees. -/
def coordinateMetricStarEquiv (h : k+l=d) (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) : CoordAlt d k ≃L[ℝ] CoordAlt d l :=
  let F := coordinateMetricStarOperator h G
  let hs : l+k=d := (Nat.add_comm l k).trans h
  let V := (-1 : ℝ)^(k*l) • coordinateMetricStarOperator hs G
  { toLinearEquiv :=
    { toFun := F
      invFun := V
      map_add' := F.map_add
      map_smul' := F.map_smul
      left_inv := by
        intro α
        change (-1 : ℝ)^(k*l) • coordinateMetricStar hs G (coordinateMetricStar h G α) = α
        rw [coordinateMetricStar_square h G hG,smul_smul,metricStarSign_sq,one_smul]
      right_inv := by
        intro β
        change F ((-1 : ℝ)^(k*l) • coordinateMetricStar hs G β) = β
        rw [map_smul]
        change (-1 : ℝ)^(k*l) • coordinateMetricStar h G (coordinateMetricStar hs G β) = β
        rw [coordinateMetricStar_square hs G hG,Nat.mul_comm l k,smul_smul,metricStarSign_sq,one_smul] }
    continuous_toFun := F.continuous
    continuous_invFun := V.continuous }

theorem coordinateMetricStarEquiv_apply (h : k+l=d) (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (α : CoordAlt d k) :
    coordinateMetricStarEquiv h G hG α = coordinateMetricStar h G α := rfl

theorem coordinateMetricStarEquiv_symm_apply (h : k+l=d) (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (β : CoordAlt d l) :
    (coordinateMetricStarEquiv h G hG).symm β =
      (-1 : ℝ)^(k*l) • coordinateMetricStar ((Nat.add_comm l k).trans h) G β := rfl

/-- The twice-starred actual field is smooth, and the same signed
square holds on the supplied domain of the varying smooth metric. -/
theorem coordinateMetricStar_square_smoothOn (h : k+l=d) (U : Set (CoordSpace d))
    (G : CoordSpace d → RealMetricMatrix d) (α : CoordSpace d → CoordAlt d k)
    (hG : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hp : ∀ x ∈ U, PositiveCoordinateMetric (G x)) (hα : ContDiffOn ℝ ∞ α U) :
    ContDiffOn ℝ ∞ (fun x => coordinateMetricStar ((Nat.add_comm l k).trans h) (G x)
      (coordinateMetricStar h (G x) (α x))) U ∧
    Set.EqOn (fun x => coordinateMetricStar ((Nat.add_comm l k).trans h) (G x)
      (coordinateMetricStar h (G x) (α x))) (fun x => (-1 : ℝ)^(k*l) • α x) U := by
  refine ⟨coordinateMetricStar_contDiffOn U G _ _ hG hp
    (coordinateMetricStar_contDiffOn U G α h hG hp hα),?_⟩
  intro x hx
  exact coordinateMetricStar_square h (G x) (hp x hx) (α x)

#print axioms hodgeRowPull_comp_actual
#print axioms coordinateMetric_inverse_positive_det
#print axioms pulledCoordinateMetric_inverse_self
#print axioms hodgeRowPull_inverse_metricStar
#print axioms coordinateMetricStar_square
#print axioms coordinateMetricStarOperator_apply
#print axioms coordinateMetricStar_squareOperator
#print axioms coordinateMetricStarEquiv_apply
#print axioms coordinateMetricStarEquiv_symm_apply
#print axioms coordinateMetricStar_square_smoothOn
end CannasHarness.Ch17HodgeStar
