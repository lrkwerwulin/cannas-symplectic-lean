import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Analysis.Complex.Basic

/-! The fibre sign calculation takes place in the actual exterior algebra.
No graded-commutativity law for arbitrary forms is assumed. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.HW23

open ExteriorAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem one_covector_swap (w : V) {k : ℕ} {b : ExteriorAlgebra ℝ V}
    (hb : b ∈ ⋀[ℝ]^k V) :
    ι ℝ w * b = (-1:ℝ)^k • (b * ι ℝ w) := by
  induction hb using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [pow_zero, one_smul, Algebra.commutes]
  | add x y _ _ _ hx hy => rw [mul_add, add_mul, smul_add, hx, hy]
  | mem_mul v hv i x _ ih =>
    obtain ⟨u, rfl⟩ := hv
    have h : ι ℝ w * ι ℝ u = -(ι ℝ u * ι ℝ w) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)
    rw [← mul_assoc, h, neg_mul, mul_assoc, ih, mul_smul_comm,
      ← mul_assoc, pow_succ', mul_smul, neg_one_smul]

theorem fibre_swap {i k : ℕ} {a b : ExteriorAlgebra ℝ V}
    (ha : a ∈ ⋀[ℝ]^i V) (hb : b ∈ ⋀[ℝ]^k V) :
    a * b = (-1:ℝ)^(i*k) • (b * a) := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [zero_mul, pow_zero, one_smul, Algebra.commutes]
  | add x y _ _ _ hx hy => rw [add_mul, mul_add, smul_add, hx, hy]
  | mem_mul v hv j x _ ih =>
    obtain ⟨u, rfl⟩ := hv
    rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, one_covector_swap u hb,
      smul_mul_assoc, mul_assoc, Nat.succ_mul, pow_add, mul_smul]

theorem fibre_wedge {i k : ℕ} {a b : ExteriorAlgebra ℝ V}
    (ha : a ∈ ⋀[ℝ]^i V) (hb : b ∈ ⋀[ℝ]^k V) : a * b ∈ ⋀[ℝ]^(i+k) V := by
  unfold exteriorPower
  rw [pow_add]
  exact Submodule.mul_mem_mul ha hb

#print axioms one_covector_swap
#print axioms fibre_swap
#print axioms fibre_wedge

end CannasHarness.HW23
