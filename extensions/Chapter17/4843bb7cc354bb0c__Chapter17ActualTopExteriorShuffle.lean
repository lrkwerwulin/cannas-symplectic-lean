import CannasHarness.Chapter17ActualHodgePositiveFrame

/-! The genuine top-degree exterior product, characterized first
on actual determinants and then by the normalized signed shuffle
at every tuple of actual vectors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000

noncomputable section
open Function
open scoped BigOperators Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

def topWedgeCoefficient (h : k+l=d) (α : CoordAlt d k) (β : CoordAlt d l) : ℝ :=
  ∑ s : CoordSubset d k,
    orderedComplementOrientation h s * α (orderedCoordFrame s) *
      β (orderedCoordFrame (complementaryCoords h s))

/-- Genuine top alternating product; its determinant and full
normalized shuffle formulas are established below. -/
def actualTopWedge (h : k+l=d) (α : CoordAlt d k) (β : CoordAlt d l) : CoordAlt d d :=
  topWedgeCoefficient h α β • allDegreeDet d

private def actualTopWedgeLeft (h : k+l=d) (β : CoordAlt d l) :
    CoordAlt d k →L[ℝ] CoordAlt d d :=
  (∑ s : CoordSubset d k,
    (orderedComplementOrientation h s * β (orderedCoordFrame (complementaryCoords h s))) •
      ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame s)).smulRight
    (allDegreeDet d)

private theorem actualTopWedgeLeft_apply (h : k+l=d) (α : CoordAlt d k) (β : CoordAlt d l) :
    actualTopWedgeLeft h β α = actualTopWedge h α β := by
  rw [actualTopWedgeLeft,ContinuousLinearMap.smulRight_apply,actualTopWedge,topWedgeCoefficient]
  congr 1
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousAlternatingMap.apply_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

private def actualTopWedgeRight (h : k+l=d) (α : CoordAlt d k) :
    CoordAlt d l →L[ℝ] CoordAlt d d :=
  (∑ s : CoordSubset d k, (orderedComplementOrientation h s * α (orderedCoordFrame s)) •
    ContinuousAlternatingMap.apply ℝ (CoordSpace d) ℝ (orderedCoordFrame (complementaryCoords h s))
    ).smulRight (allDegreeDet d)

private theorem actualTopWedgeRight_apply (h : k+l=d) (α : CoordAlt d k) (β : CoordAlt d l) :
    actualTopWedgeRight h α β = actualTopWedge h α β := by
  rw [actualTopWedgeRight,ContinuousLinearMap.smulRight_apply,actualTopWedge,topWedgeCoefficient]
  congr 1
  simp only [_root_.sum_apply,_root_.smul_apply,ContinuousAlternatingMap.apply_apply,smul_eq_mul]

theorem actualTopWedge_sum_left {ι : Type*} (h : k+l=d) (S : Finset ι)
    (α : ι → CoordAlt d k) (β : CoordAlt d l) :
    actualTopWedge h (∑ i ∈ S, α i) β = ∑ i ∈ S, actualTopWedge h (α i) β := by
  simpa only [actualTopWedgeLeft_apply] using map_sum (actualTopWedgeLeft h β) α S

theorem actualTopWedge_sum_right {ι : Type*} (h : k+l=d) (S : Finset ι)
    (α : CoordAlt d k) (β : ι → CoordAlt d l) :
    actualTopWedge h α (∑ i ∈ S, β i) = ∑ i ∈ S, actualTopWedge h α (β i) := by
  simpa only [actualTopWedgeRight_apply] using map_sum (actualTopWedgeRight h α) β S

theorem actualTopWedge_smul_left (h : k+l=d) (c : ℝ) (α : CoordAlt d k) (β : CoordAlt d l) :
    actualTopWedge h (c • α) β = c • actualTopWedge h α β := by
  simpa only [actualTopWedgeLeft_apply] using (actualTopWedgeLeft h β).map_smul c α

theorem actualTopWedge_smul_right (h : k+l=d) (c : ℝ) (α : CoordAlt d k) (β : CoordAlt d l) :
    actualTopWedge h α (c • β) = c • actualTopWedge h α β := by
  simpa only [actualTopWedgeRight_apply] using (actualTopWedgeRight h α).map_smul c β

theorem metricGramWedge_top_as_volume (u : Fin d → CoordSpace d) :
    metricGramWedge u = allDegreeDet d u • allDegreeDet d := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [metricGramWedge_eval,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    allDegreeDet_eval,allDegreeDet_eval]
  let U : Matrix (Fin d) (Fin d) ℝ := Matrix.of u
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.of v
  have hm : (Matrix.of fun (i j : Fin d) => v i ⬝ᵥ u j) = V * Uᵀ := by
    ext i j
    rfl
  change (Matrix.of fun (i j : Fin d) => v i ⬝ᵥ u j).det = U.det * V.det
  rw [hm,Matrix.det_mul,Matrix.det_transpose,mul_comm]

private theorem topWedgeCoefficient_gram_right (h : k+l=d)
    (α : CoordAlt d k) (v : Fin l → CoordSpace d) :
    topWedgeCoefficient h α (metricGramWedge v) = coordinateHodgeStar h α v := by
  rw [topWedgeCoefficient,coordinateHodgeStar_eval]
  apply Finset.sum_congr rfl
  intro s _
  rw [metricGramWedge_swap v,metricGramWedge_ordered_frame]

/-- On actual determinants of metric covectors, the product is
the determinant of the actual concatenation of those covectors. -/
theorem actualTopWedge_on_gram (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    actualTopWedge h (metricGramWedge u) (metricGramWedge v) =
      metricGramWedge (hodgeJoinedFrame h u v) := by
  rw [actualTopWedge,topWedgeCoefficient_gram_right,coordinateHodgeStar_metric_volume,
    metricVolumeTail_eval,metricGramWedge_top_as_volume]

theorem hodgeRowAction_metric_adjoint (A : Matrix (Fin d) (Fin d) ℝ) (x y : CoordSpace d) :
    hodgeRowAction A x ⬝ᵥ y = x ⬝ᵥ hodgeRowAction Aᵀ y := by
  rw [hodgeRowAction_vecMul A x,hodgeRowAction_vecMul Aᵀ y,
    Matrix.vecMul_transpose,Matrix.dotProduct_mulVec]

theorem hodgeRowPull_gram_adjoint (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin k → CoordSpace d) :
    hodgeRowPull A k (metricGramWedge u) = metricGramWedge (hodgeRowAction Aᵀ ∘ u) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hodgeRowPull_eval,metricGramWedge_eval,metricGramWedge_eval]
  congr 1
  ext i j
  exact hodgeRowAction_metric_adjoint A (v i) (u j)

private theorem hodgeRowPull_topWedge_gram (A : Matrix (Fin d) (Fin d) ℝ)
    (h : k+l=d) (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    hodgeRowPull A d (actualTopWedge h (metricGramWedge u) (metricGramWedge v)) =
      actualTopWedge h (hodgeRowPull A k (metricGramWedge u)) (hodgeRowPull A l (metricGramWedge v)) := by
  rw [actualTopWedge_on_gram h u v,hodgeRowPull_gram_adjoint,
    hodgeRowPull_gram_adjoint,hodgeRowPull_gram_adjoint,actualTopWedge_on_gram,hodgeJoinedFrame_comp]

theorem hodgeRowPull_topWedge (A : Matrix (Fin d) (Fin d) ℝ) (h : k+l=d)
    (α : CoordAlt d k) (β : CoordAlt d l) :
    hodgeRowPull A d (actualTopWedge h α β) =
      actualTopWedge h (hodgeRowPull A k α) (hodgeRowPull A l β) := by
  have hb (s : CoordSubset d k) (t : CoordSubset d l) :
      hodgeRowPull A d (actualTopWedge h (coordinateWedge s) (coordinateWedge t)) =
        actualTopWedge h (hodgeRowPull A k (coordinateWedge s)) (hodgeRowPull A l (coordinateWedge t)) := by
    simpa only [metricGramWedge_ordered_frame] using
      hodgeRowPull_topWedge_gram A h (orderedCoordFrame s) (orderedCoordFrame t)
  have hright (s : CoordSubset d k) (γ : CoordAlt d l) :
      hodgeRowPull A d (actualTopWedge h (coordinateWedge s) γ) =
        actualTopWedge h (hodgeRowPull A k (coordinateWedge s)) (hodgeRowPull A l γ) := by
    rw [← coordinateWedge_basis_expansion γ]
    simp only [actualTopWedge_sum_right,actualTopWedge_smul_right,map_sum,map_smul,hb]
  rw [← coordinateWedge_basis_expansion α]
  simp only [actualTopWedge_sum_left,actualTopWedge_smul_left,map_sum,map_smul,hright]

theorem allDegreeDet_euclidean_axes (d : ℕ) : allDegreeDet d euclideanAxis = 1 := by
  rw [allDegreeDet_eval]
  exact Matrix.det_one

/-- The genuine normalized signed shuffle on arbitrary actual
vectors. There is one term per complementary ordered subset. -/
theorem actualTopWedge_signed_shuffle (h : k+l=d) (α : CoordAlt d k) (β : CoordAlt d l)
    (v : Fin d → CoordSpace d) :
    actualTopWedge h α β v =
      ∑ s : CoordSubset d k, orderedComplementOrientation h s *
        α (v ∘ orderedCoordIndex s) * β (v ∘ orderedCoordIndex (complementaryCoords h s)) := by
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of v
  have ha : hodgeRowAction A ∘ euclideanAxis = v := by
    funext i
    exact hodgeRowAction_axis A i
  have haslot {q : ℕ} (s : CoordSubset d q) :
      hodgeRowAction A ∘ orderedCoordFrame s = v ∘ orderedCoordIndex s := by
    funext i
    exact congrFun ha (orderedCoordIndex s i)
  calc
    _ = hodgeRowPull A d (actualTopWedge h α β) euclideanAxis := by
      rw [hodgeRowPull_eval,ha]
    _ = actualTopWedge h (hodgeRowPull A k α) (hodgeRowPull A l β) euclideanAxis := by
      rw [hodgeRowPull_topWedge]
    _ = _ := by
      rw [actualTopWedge,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
        allDegreeDet_euclidean_axes,mul_one,topWedgeCoefficient]
      apply Finset.sum_congr rfl
      intro s _
      rw [hodgeRowPull_eval,hodgeRowPull_eval,haslot,haslot]

#print axioms actualTopWedge_sum_left
#print axioms actualTopWedge_sum_right
#print axioms actualTopWedge_smul_left
#print axioms actualTopWedge_smul_right
#print axioms metricGramWedge_top_as_volume
#print axioms actualTopWedge_on_gram
#print axioms hodgeRowAction_metric_adjoint
#print axioms hodgeRowPull_gram_adjoint
#print axioms hodgeRowPull_topWedge
#print axioms actualTopWedge_signed_shuffle
end CannasHarness.Ch17HodgeStar
