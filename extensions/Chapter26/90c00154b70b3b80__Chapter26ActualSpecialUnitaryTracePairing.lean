import CannasHarness.Chapter26ActualSpecialUnitaryAlgebra
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The true positive invariant real pairing on traceless skew-Hermitian
matrices is the negative real trace pairing. Its quadratic form is exactly
the sum of the squared complex entry norms of the original matrix. -/

open Matrix Complex
open scoped Matrix BigOperators

namespace CannasHarness.Smooth.Ch26SpecialUnitary

variable {n : Type*} [Fintype n]

def suTracePairing (A B : ActualSU n) : ℝ := -(Matrix.trace (A.1 * B.1)).re

/-- The actual pairing with its second argument fixed, as a real covector. -/
def suPairingWith (B : ActualSU n) : ActualSU n →ₗ[ℝ] ℝ where
  toFun A := suTracePairing A B
  map_add' A C := by
    change -(Matrix.trace ((A.1 + C.1) * B.1)).re =
      -(Matrix.trace (A.1 * B.1)).re + -(Matrix.trace (C.1 * B.1)).re
    rw [add_mul, Matrix.trace_add, Complex.add_re, neg_add]
  map_smul' r A := by
    change -(Matrix.trace ((r • A.1) * B.1)).re =
      r • (-(Matrix.trace (A.1 * B.1)).re)
    rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_neg]

@[simp] theorem suPairingWith_apply (A B : ActualSU n) :
    suPairingWith B A = suTracePairing A B := rfl

theorem su_trace_pairing_symm (A B : ActualSU n) :
    suTracePairing A B = suTracePairing B A := by
  unfold suTracePairing
  rw [Matrix.trace_mul_comm]

theorem su_trace_pairing_invariant (A B C : ActualSU n) :
    suTracePairing ⁅A,B⁆ C = -suTracePairing B ⁅A,C⁆ := by
  simp only [suTracePairing, su_lie_val, sub_mul, mul_sub, Matrix.trace_sub,
    Complex.sub_re, neg_neg, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle B.1 C.1 A.1]
  ring

theorem su_trace_pairing_self (A : ActualSU n) :
    suTracePairing A A = ∑ i : n, ∑ j : n, Complex.normSq (A.1 j i) := by
  rw [suTracePairing, ← Complex.neg_re, ← Matrix.trace_neg, ← neg_mul, ← su_conjTranspose A]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.re_sum]
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem su_trace_pairing_nonneg (A : ActualSU n) : 0 ≤ suTracePairing A A := by
  rw [su_trace_pairing_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem su_trace_pairing_definite (A : ActualSU n) (h : suTracePairing A A = 0) : A = 0 := by
  rw [su_trace_pairing_self] at h
  have hn (i : n) : 0 ≤ ∑ j : n, Complex.normSq (A.1 j i) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hi := (Fintype.sum_eq_zero_iff_of_nonneg hn).mp h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hJ : (∑ k : n, Complex.normSq (A.1 k j)) = 0 := congrFun hi j
  have hK (k : n) : 0 ≤ Complex.normSq (A.1 k j) := Complex.normSq_nonneg _
  have hh := (Fintype.sum_eq_zero_iff_of_nonneg hK).mp hJ
  exact Complex.normSq_eq_zero.mp (congrFun hh i)

end CannasHarness.Smooth.Ch26SpecialUnitary

#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_trace_pairing_invariant
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_trace_pairing_self
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_trace_pairing_definite
