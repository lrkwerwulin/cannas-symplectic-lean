import CannasHarness.Chapter26ActualCompactSymplecticAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Actual compact quaternionic invariant pairing. The real part of the
quaternionic trace is cyclic, proved over the noncommutative scalar ring. -/

open Matrix
open scoped Matrix Quaternion BigOperators

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CannasHarness.Smooth.Ch26CompactSymplectic

private def qReal : ℍ[ℝ] →ₗ[ℝ] ℝ where
  toFun a := a.re
  map_add' a b := Quaternion.re_add a b
  map_smul' t a := Quaternion.re_smul a t

private theorem q_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum qReal f s

/-- The real component, not the full quaternionic product, commutes. -/
theorem quaternion_real_mul_comm (a b : ℍ[ℝ]) : (a*b).re = (b*a).re := by
  simp only [Quaternion.re_mul]
  ring

variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℍ[ℝ]

theorem sp_real_trace_mul_comm (A B : Mat) :
    (Matrix.trace (A*B)).re = (Matrix.trace (B*A)).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, q_re_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  exact Fintype.sum_congr _ _ (fun j => quaternion_real_mul_comm _ _)

theorem sp_real_trace_mul_cycle (A B C : Mat) :
    (Matrix.trace (A*B*C)).re = (Matrix.trace (C*A*B)).re := by
  rw [sp_real_trace_mul_comm (A*B) C, Matrix.mul_assoc C A B]

/-- The real-valued negative trace pairing on the actual algebra. -/
def spTracePairing (A B : ActualSp n) : ℝ := -(Matrix.trace (A.1*B.1)).re

def spPairingWith (B : ActualSp n) : ActualSp n →ₗ[ℝ] ℝ where
  toFun A := spTracePairing A B
  map_add' A C := by
    change -(Matrix.trace ((A.1+C.1)*B.1)).re =
      -(Matrix.trace (A.1*B.1)).re + -(Matrix.trace (C.1*B.1)).re
    rw [add_mul, Matrix.trace_add, Quaternion.re_add, neg_add]
  map_smul' t A := by
    change -(Matrix.trace ((t • A.1)*B.1)).re = t • (-(Matrix.trace (A.1*B.1)).re)
    rw [quaternion_mat_real_smul_mul, Matrix.trace_smul, Quaternion.re_smul, smul_neg]

theorem sp_trace_pairing_symm (A B : ActualSp n) :
    spTracePairing A B = spTracePairing B A := by
  unfold spTracePairing
  rw [sp_real_trace_mul_comm]

theorem sp_trace_pairing_invariant (A B C : ActualSp n) :
    spTracePairing ⁅A,B⁆ C = -spTracePairing B ⁅A,C⁆ := by
  simp only [spTracePairing, sp_lie_val, sub_mul, mul_sub, Matrix.trace_sub,
    Quaternion.re_sub, neg_neg, ← Matrix.mul_assoc]
  rw [sp_real_trace_mul_cycle B.1 C.1 A.1]
  ring

theorem sp_trace_pairing_self (A : ActualSp n) :
    spTracePairing A A = ∑ i : n, ∑ j : n, Quaternion.normSq (A.1 j i) := by
  rw [spTracePairing, ← Quaternion.re_neg, ← Matrix.trace_neg, ← neg_mul, ← sp_conjTranspose A]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    q_re_sum, Quaternion.star_mul_self, Quaternion.re_coe]

theorem sp_trace_pairing_nonneg (A : ActualSp n) : 0 ≤ spTracePairing A A := by
  rw [sp_trace_pairing_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Quaternion.normSq_nonneg

theorem sp_trace_pairing_definite (A : ActualSp n) (h : spTracePairing A A = 0) : A = 0 := by
  rw [sp_trace_pairing_self] at h
  have hn (i : n) : 0 ≤ ∑ j : n, Quaternion.normSq (A.1 j i) :=
    Finset.sum_nonneg fun j _ => Quaternion.normSq_nonneg
  have hi := (Fintype.sum_eq_zero_iff_of_nonneg hn).mp h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hJ : (∑ k : n, Quaternion.normSq (A.1 k j)) = 0 := congrFun hi j
  have hK (k : n) : 0 ≤ Quaternion.normSq (A.1 k j) := Quaternion.normSq_nonneg
  have hh := (Fintype.sum_eq_zero_iff_of_nonneg hK).mp hJ
  exact Quaternion.normSq_eq_zero.mp (congrFun hh i)

end CannasHarness.Smooth.Ch26CompactSymplectic

#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_real_trace_mul_comm
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_trace_pairing_invariant
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_trace_pairing_self
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_trace_pairing_definite
