import CannasHarness.Chapter17ActualMetricVolumeHodgeStar

/-! Actual positive orthonormal basis changes leave the previous
pointwise Euclidean Hodge star unchanged in all degrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

noncomputable section
open Function
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

/-- Coefficients in the new basis are sent to the actual vector,
by taking a linear combination of the rows of A. -/
def hodgeRowAction (A : Matrix (Fin d) (Fin d) ℝ) : CoordSpace d →L[ℝ] CoordSpace d :=
  ContinuousLinearMap.pi fun j =>
    ∑ i : Fin d, A i j • (ContinuousLinearMap.proj i : CoordSpace d →L[ℝ] ℝ)

theorem hodgeRowAction_vecMul (A : Matrix (Fin d) (Fin d) ℝ) (x : CoordSpace d) :
    hodgeRowAction A x = x ᵥ* A := by
  funext j
  simp only [hodgeRowAction,ContinuousLinearMap.pi_apply,_root_.sum_apply,
    _root_.smul_apply,ContinuousLinearMap.proj_apply,Matrix.vecMul,dotProduct,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem hodgeRowAction_axis (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    hodgeRowAction A (euclideanAxis i) = A i := by
  rw [hodgeRowAction_vecMul,euclideanAxis_eq_single]
  funext j
  exact single_one_dotProduct _ _

theorem hodgeRowAction_preserves_metric (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (x y : CoordSpace d) :
    hodgeRowAction A x ⬝ᵥ hodgeRowAction A y = x ⬝ᵥ y := by
  rw [hodgeRowAction_vecMul A x,hodgeRowAction_vecMul A y,← Matrix.mulVec_transpose A y,
    Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hA,Matrix.vecMul_one]

theorem hodgeRowAction_after_transpose (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (x : CoordSpace d) :
    hodgeRowAction A (hodgeRowAction Aᵀ x) = x := by
  have hAt : Aᵀ*A=1 := mul_eq_one_comm.mp hA
  rw [hodgeRowAction_vecMul, hodgeRowAction_vecMul,Matrix.vecMul_vecMul,hAt,Matrix.vecMul_one]

theorem hodgeRowAction_preserves_volume (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det=1) (u : Fin d → CoordSpace d) :
    allDegreeDet d (hodgeRowAction A ∘ u) = allDegreeDet d u := by
  rw [allDegreeDet_eval,allDegreeDet_eval]
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of u
  have hm : (hodgeRowAction A ∘ u : Matrix (Fin d) (Fin d) ℝ) = U * A := by
    ext i j
    exact congrFun (hodgeRowAction_vecMul A (u i)) j
  rw [hm,Matrix.det_mul,hA,mul_one]
  congr 1

/-- Literal pullback of the same alternating covectors by the
actual linear map of a new row frame. -/
def hodgeRowPull (A : Matrix (Fin d) (Fin d) ℝ) (k : ℕ) :
    CoordAlt d k →L[ℝ] CoordAlt d k :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (hodgeRowAction A)

theorem hodgeRowPull_eval (A : Matrix (Fin d) (Fin d) ℝ)
    (α : CoordAlt d k) (v : Fin k → CoordSpace d) :
    hodgeRowPull A k α v = α (hodgeRowAction A ∘ v) := rfl

theorem hodgeRowPull_inverse (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (α : CoordAlt d k) :
    hodgeRowPull Aᵀ k (hodgeRowPull A k α) = α := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,hodgeRowPull_eval]
  congr 1
  funext i
  exact hodgeRowAction_after_transpose A hA (v i)

theorem hodgeRowPull_metricGram (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (u : Fin k → CoordSpace d) :
    hodgeRowPull A k (metricGramWedge (hodgeRowAction A ∘ u)) = metricGramWedge u := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,metricGramWedge_eval,metricGramWedge_eval]
  congr 1
  ext i j
  exact hodgeRowAction_preserves_metric A hA (v i) (u j)

private theorem hodgeRowPull_star_gram (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (hDet : A.det=1) (h : k+l=d) (u : Fin k → CoordSpace d) :
    hodgeRowPull A l (coordinateHodgeStar h (metricGramWedge (hodgeRowAction A ∘ u))) =
      coordinateHodgeStar h (hodgeRowPull A k (metricGramWedge (hodgeRowAction A ∘ u))) := by
  rw [hodgeRowPull_metricGram A hA u,coordinateHodgeStar_metric_volume,
    coordinateHodgeStar_metric_volume]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,metricVolumeTail_eval,metricVolumeTail_eval,
    hodgeJoinedFrame_comp,hodgeRowAction_preserves_volume A hDet]

/-- Genuine metric and positive volume changes commute with star
on all continuous alternating forms, not only decomposable ones. -/
theorem hodgeRowPull_commutes_star (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (hDet : A.det=1) (h : k+l=d) (α : CoordAlt d k) :
    hodgeRowPull A l (coordinateHodgeStar h α) =
      coordinateHodgeStar h (hodgeRowPull A k α) := by
  have hw (s : CoordSubset d k) :
      hodgeRowPull A l (coordinateHodgeStar h (coordinateWedge s)) =
        coordinateHodgeStar h (hodgeRowPull A k (coordinateWedge s)) := by
    let u : Fin k → CoordSpace d := hodgeRowAction Aᵀ ∘ orderedCoordFrame s
    have hu : hodgeRowAction A ∘ u = orderedCoordFrame s := by
      funext j
      exact hodgeRowAction_after_transpose A hA (orderedCoordFrame s j)
    simpa only [hu,metricGramWedge_ordered_frame] using hodgeRowPull_star_gram A hA hDet h u
  rw [← coordinateWedge_basis_expansion α]
  simp only [map_sum,map_smul,hw]

/-- Transport the standard star from the coordinates of the new
frame back to the original actual vector space. -/
def starInActualRowFrame (A : Matrix (Fin d) (Fin d) ℝ) (h : k+l=d) :
    CoordAlt d k →L[ℝ] CoordAlt d l :=
  (hodgeRowPull Aᵀ l).comp ((coordinateHodgeStar h).comp (hodgeRowPull A k))

theorem positive_orthogonal_det_one (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (hp : 0<A.det) : A.det=1 := by
  have hm := Matrix.det_mul A Aᵀ
  rw [hA,Matrix.det_one,Matrix.det_transpose] at hm
  have hz : (A.det-1)*(A.det+1)=0 := by
    calc
      _ = A.det*A.det-1 := by ring
      _ = 0 := by rw [← hm,sub_self]
  rcases mul_eq_zero.mp hz with hn|hn <;> linarith

theorem starInActualRowFrame_eq_standard (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A*Aᵀ=1) (hp : 0<A.det) (h : k+l=d) :
    starInActualRowFrame A h = coordinateHodgeStar h := by
  ext α : 1
  change hodgeRowPull Aᵀ l (coordinateHodgeStar h (hodgeRowPull A k α)) = _
  rw [← hodgeRowPull_commutes_star A hA (positive_orthogonal_det_one A hA hp) h α,
    hodgeRowPull_inverse A hA]

/-- Every actual positively oriented orthonormal frame of this
Euclidean space produces exactly the same Hodge star. -/
theorem starInActualOrthonormalFrame_eq_standard (u : Fin d → CoordSpace d)
    (hu : ∀ i j : Fin d, u i ⬝ᵥ u j = if i=j then 1 else 0)
    (hp : 0 < allDegreeDet d u) (h : k+l=d) :
    starInActualRowFrame (u : Matrix (Fin d) (Fin d) ℝ) h = coordinateHodgeStar h := by
  apply starInActualRowFrame_eq_standard
  · ext i j
    change u i ⬝ᵥ u j = (1 : Matrix (Fin d) (Fin d) ℝ) i j
    rw [hu,Matrix.one_apply]
  · rwa [allDegreeDet_eval] at hp

#print axioms hodgeRowAction_axis
#print axioms hodgeRowAction_preserves_metric
#print axioms hodgeRowAction_preserves_volume
#print axioms hodgeRowPull_inverse
#print axioms hodgeRowPull_metricGram
#print axioms hodgeRowPull_commutes_star
#print axioms positive_orthogonal_det_one
#print axioms starInActualRowFrame_eq_standard
#print axioms starInActualOrthonormalFrame_eq_standard
end CannasHarness.Ch17HodgeStar
