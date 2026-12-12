import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter28PositiveIntegralBasisTransition

variable {E : Type} [AddCommGroup E] [Module ℤ E]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Actual integer bases with mutually nonnegative exact coordinates.
A positive term on the diagonal must be 1, and all off-diagonal
nonnegative sums that vanish force the same matching column. -/
theorem positiveIntegralBasis_each_vector_matches (B : Basis I ℤ E) (C : Basis J ℤ E)
    (hB : ∀ i j, 0≤B.repr (C j) i) (hC : ∀ j i,0≤C.repr (B i) j)
    (j : J) : ∃ i, C j=B i := by
  classical
  let a (i:I) (j:J) := B.repr (C j) i
  let c (j:J) (i:I) := C.repr (B i) j
  have hd : ∑ i,c j i*a i j=1 := by
    have h := C.sum_repr_mul_repr B (C j) j
    rw [C.repr_self_apply,if_pos rfl] at h
    exact h
  have hNZ : (∑ i,c j i*a i j) ≠ 0 := by rw [hd]; norm_num
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNZ
  have hs : c j i*a i j≤∑ k,c j k*a k j := Finset.single_le_sum
    (fun k _ => mul_nonneg (hC j k) (hB k j)) (Finset.mem_univ i)
  have ha : 1≤a i j := by
    by_contra! h
    have h0 : a i j=0 := le_antisymm (by omega) (hB i j)
    exact hi (by rw [h0,mul_zero])
  have hc : 1≤c j i := by
    by_contra! h
    have h0 : c j i=0 := le_antisymm (by omega) (hC j i)
    exact hi (by rw [h0,zero_mul])
  rw [hd] at hs
  have ha1 : a i j=1 := le_antisymm ((by
    calc
      a i j=1*a i j := (one_mul _).symm
      _ ≤ c j i*a i j := mul_le_mul_of_nonneg_right hc (hB i j)
      _ ≤ 1 := hs)) ha
  have hc1 : c j i=1 := by
    rw [ha1,mul_one] at hs
    exact le_antisymm hs hc
  refine ⟨i,B.repr.injective (Finsupp.ext fun k => ?_)⟩
  by_cases hk : k=i
  · subst k
    rw [B.repr_self_apply,if_pos rfl]
    exact ha1
  · have he : ∑ t,a k t*c t i=0 := by
      have h := B.sum_repr_mul_repr C (B i) k
      rw [B.repr_self_apply,if_neg (Ne.symm hk)] at h
      exact h
    have ho : a k j*c j i≤∑ t,a k t*c t i := Finset.single_le_sum
      (fun t _ => mul_nonneg (hB k t) (hC t i)) (Finset.mem_univ j)
    rw [he,hc1,mul_one] at ho
    rw [B.repr_self_apply,if_neg (Ne.symm hk)]
    exact le_antisymm ho (hB k j)

/-- The matching is an actual permutation of the original bases: it is
not just positive proportionality of their real rays. -/
theorem positiveIntegralBasis_exact_reindex (B : Basis I ℤ E) (C : Basis J ℤ E)
    (hB : ∀ i j, 0≤B.repr (C j) i) (hC : ∀ j i,0≤C.repr (B i) j) :
    ∃ e : J≃I,∀ j,C j=B (e j) := by
  classical
  choose f hf using positiveIntegralBasis_each_vector_matches B C hB hC
  have hfi : Injective f := by
    intro j k hjk
    apply C.injective
    rw [hf j,hf k,hjk]
  have hfs : Surjective f := by
    intro i
    obtain ⟨j,hj⟩ := positiveIntegralBasis_each_vector_matches C B hC hB i
    exact ⟨j,B.injective ((hf j).symm.trans hj.symm)⟩
  exact ⟨Equiv.ofBijective f ⟨hfi,hfs⟩,hf⟩

end CannasHarness.Chapter28PositiveIntegralBasisTransition
