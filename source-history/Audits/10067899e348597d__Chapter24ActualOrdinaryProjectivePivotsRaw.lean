import CannasHarness.Chapter24ActualOrdinaryProjectivePivots

/-! Literal audit: all affine charts on the original raw quotient, plus the full
two-pivot overlap, without pulling back a topology or using a local logarithm. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
namespace CannasHarness.Chapter24ActualOrdinaryProjectivePivots.Raw
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart

theorem raw_actual_ordinary_projective_pivots {n : ℕ} (i j : Fin (n + 1))
    (z : NonzeroVector (n + 1)) (hi : z.val i ≠ 0) (hj : z.val j ≠ 0) :
    let q := complexQuotientMk (fun _ : Fin (n + 1) ↦ 1) z
    let a := ordinaryPivotChart i q
    (ordinaryPivotChart i).symm a = q ∧
    (∀ k : {k : Fin (n + 1) // k ≠ i}, a k = z.val k.val / z.val i) ∧
    a ∈ ((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)).source ∧
    (∀ k : {k : Fin (n + 1) // k ≠ j},
      ((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)) a k =
        z.val k.val / z.val j) ∧
    AnalyticOnNhd ℂ (((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)) :
      Transverse i → Transverse j) {v | (sliceVector i v).val j ≠ 0} := by
  dsimp only
  let q := complexQuotientMk (ordinaryWeights (n + 1)) z
  have hqi : q ∈ (ordinaryPivotChart i).source := by
    rw [ordinaryPivotChart_source]
    exact (mem_coordinatePatch_mk_iff _ _ _).mpr hi
  have hqj : q ∈ (ordinaryPivotChart j).source := by
    rw [ordinaryPivotChart_source]
    exact (mem_coordinatePatch_mk_iff _ _ _).mpr hj
  have hinv := (ordinaryPivotChart i).left_inv hqi
  have hsource : ordinaryPivotChart i q ∈
      ((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(ordinaryPivotChart i).map_source hqi,by
      change (ordinaryPivotChart i).symm (ordinaryPivotChart i q) ∈ (ordinaryPivotChart j).source
      rw [hinv]
      exact hqj⟩
  refine ⟨hinv,?_,hsource,?_,ordinaryPivotTransition_analytic i j⟩
  · intro k
    exact congrFun (ordinaryPivotChart_mk i z hi) k
  · intro k
    rw [OpenPartialHomeomorph.trans_apply]
    change ordinaryPivotChart j ((ordinaryPivotChart i).symm (ordinaryPivotChart i q)) k = _
    rw [hinv]
    exact congrFun (ordinaryPivotChart_mk j z hj) k

#print axioms raw_actual_ordinary_projective_pivots
end CannasHarness.Chapter24ActualOrdinaryProjectivePivots.Raw
