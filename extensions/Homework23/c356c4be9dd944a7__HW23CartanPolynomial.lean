import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Cannas, Homework 23.1(a), p.197. Real tensor product with complex
polynomials; the ordinary-form algebra need not be commutative. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped TensorProduct
open Polynomial

namespace CannasHarness.HW23

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- All real linear combinations of pure monomials with the given total degree.
The polynomial coefficient is arbitrary in ℂ, not just in ℝ. -/
def pure (g : ℕ → Submodule ℝ A) (n : ℕ) : Submodule ℝ (A ⊗[ℝ] Polynomial ℂ) :=
  Submodule.span ℝ {t | ∃ (i j : ℕ) (a : A) (c : ℂ),
    i + 2 * j = n ∧ a ∈ g i ∧ t = a ⊗ₜ[ℝ] monomial j c}

theorem pure_monomial (g : ℕ → Submodule ℝ A) {i : ℕ} {a : A} (ha : a ∈ g i)
    (j : ℕ) (c : ℂ) : a ⊗ₜ[ℝ] monomial j c ∈ pure g (i + 2 * j) :=
  Submodule.subset_span ⟨i,j,a,c,rfl,ha,rfl⟩

theorem pure_mul (g : ℕ → Submodule ℝ A)
    (h : ∀ {i k : ℕ} {a b : A}, a ∈ g i → b ∈ g k → a * b ∈ g (i+k))
    {m n : ℕ} {x y : A ⊗[ℝ] Polynomial ℂ} (hx : x ∈ pure g m) (hy : y ∈ pure g n) :
    x * y ∈ pure g (m+n) := by
  unfold pure at hx hy
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ pure g (m+n))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i,j,a,c,rfl,ha,rfl⟩ ⟨k,l,b,d,rfl,hb,rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, monomial_mul_monomial]
    exact Submodule.subset_span ⟨i+k,j+l,a*b,c*d,by omega,h ha hb,rfl⟩
  · intro y _; rw [zero_mul]; exact Submodule.zero_mem _
  · intro x _; rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y z _ _ _ u v; rw [add_mul]; exact Submodule.add_mem _ u v
  · intro x y z _ _ _ u v; rw [mul_add]; exact Submodule.add_mem _ u v
  · intro r x y _ _ u; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r u
  · intro r x y _ _ u; rw [mul_smul_comm]; exact Submodule.smul_mem _ r u

theorem total_sign (i j k l : ℕ) :
    (-1:ℝ)^((i + 2*j)*(k + 2*l)) = (-1:ℝ)^(i*k) := by
  rw [add_mul, mul_add, mul_left_comm i 2 l, mul_assoc 2 j _, pow_add, pow_add,
    pow_mul (-1:ℝ) 2, pow_mul (-1:ℝ) 2, neg_one_sq, one_pow, one_pow, mul_one, mul_one]

/-- Bilinear extension to the entire pure degree, not just simple tensors. -/
theorem pure_swap (g : ℕ → Submodule ℝ A)
    (h : ∀ {i k : ℕ} {a b : A}, a ∈ g i → b ∈ g k → a * b = (-1:ℝ)^(i*k) • (b*a))
    {m n : ℕ} {x y : A ⊗[ℝ] Polynomial ℂ} (hx : x ∈ pure g m) (hy : y ∈ pure g n) :
    x * y = (-1:ℝ)^(m*n) • (y*x) := by
  unfold pure at hx hy
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y = (-1:ℝ)^(m*n) • (y*x))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨i,j,a,c,rfl,ha,rfl⟩ ⟨k,l,b,d,rfl,hb,rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      total_sign, h ha hb, mul_comm (monomial j c), TensorProduct.smul_tmul']
  · intro y _; rw [zero_mul, mul_zero, smul_zero]
  · intro x _; rw [mul_zero, zero_mul, smul_zero]
  · intro x y z _ _ _ u v; rw [add_mul, mul_add, smul_add, u, v]
  · intro x y z _ _ _ u v; rw [mul_add, add_mul, smul_add, u, v]
  · intro r x y _ _ u; rw [smul_mul_assoc, mul_smul_comm, u, smul_comm r]
  · intro r x y _ _ u; rw [mul_smul_comm, smul_mul_assoc, u, smul_comm r]

#print axioms pure_monomial
#print axioms pure_mul
#print axioms total_sign
#print axioms pure_swap

end CannasHarness.HW23
