import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Set Function BigOperators
namespace CannasHarness.Chapter28ActualFiniteHullSupportedProbe

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem actual_weighted_displacement_linear_read (V : Finset E)
    (a : E → ℝ) (p x : E) (ha : ∑ v ∈ V, a v = 1) (hx : ∑ v ∈ V, a v • v = x)
    (L : E →ₗ[ℝ] ℝ) :
    (∑ v ∈ V, a v * L (v-p)) = L (x-p) := by
  have hLin : (∑ v ∈ V, a v * L v) = L x := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L hx
  calc
    (∑ v ∈ V, a v * L (v-p)) = ∑ v ∈ V, (a v * L v-a v * L p) := by
      simp only [map_sub,mul_sub]
    _ = (∑ v ∈ V, a v * L v) - (∑ v ∈ V, a v) * L p := by
      rw [Finset.sum_sub_distrib,Finset.sum_mul]
    _ = L (x-p) := by rw [hLin,ha,one_mul,map_sub]

/-- Read a positive probe at a genuine point of a zero support face
using the literal barycentric weights of the given original finite
hull. A contributor with positive weight is an original vertex
on the same support face and has positive probe. No new vertex of
an auxiliary normalized section is used. -/
theorem actualFiniteHull_exists_positive_weight_vertex_on_zero_support (V : Finset E)
    (p x : E) (hx : x ∈ convexHull ℝ (V : Set E)) (L R : E →ₗ[ℝ] ℝ)
    (hSup : ∀ v ∈ V, 0 ≤ L (v-p)) (hZero : L (x-p) = 0) (hProbe : 0 < R (x-p)) :
    ∃ a : E → ℝ, (∀ v ∈ V, 0 ≤ a v) ∧ (∑ v ∈ V, a v) = 1 ∧
      (∑ v ∈ V, a v • v) = x ∧
      ∃ v ∈ V, 0 < a v ∧ L (v-p) = 0 ∧ 0 < R (v-p) := by
  classical
  obtain ⟨a,ha0,ha1,haX⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx
  have hLS : (∑ v ∈ V, a v * L (v-p)) = 0 :=
    (actual_weighted_displacement_linear_read V a p x ha1 haX L).trans hZero
  have hEach (v : E) (hv : v ∈ V) (ha : 0 < a v) : L (v-p) = 0 := by
    have hZ := (Finset.sum_eq_zero_iff_of_nonneg
      (fun v hv => mul_nonneg (ha0 v hv) (hSup v hv))).mp hLS v hv
    exact (mul_eq_zero.mp hZ).resolve_left ha.ne'
  refine ⟨a,ha0,ha1,haX,?_⟩
  by_contra hNone
  have hRNon : (∑ v ∈ V, a v * R (v-p)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro v hv
    by_cases haZ : a v = 0
    · rw [haZ,zero_mul]
    have hPos : 0 < a v := lt_of_le_of_ne (ha0 v hv) (Ne.symm haZ)
    have hRNeg : R (v-p) ≤ 0 := le_of_not_gt
      fun hRPos => hNone ⟨v,hv,hPos,hEach v hv hPos,hRPos⟩
    exact mul_nonpos_of_nonneg_of_nonpos hPos.le hRNeg
  rw [actual_weighted_displacement_linear_read V a p x ha1 haX R] at hRNon
  exact hProbe.not_ge hRNon

#print axioms actualFiniteHull_exists_positive_weight_vertex_on_zero_support
end CannasHarness.Chapter28ActualFiniteHullSupportedProbe
