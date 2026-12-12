import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! The actual real trace form on complex Hermitian matrices in HW16 (2).
Nondegeneracy follows from the exact sum of squared entry norms. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators Matrix
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℂ

def hw16Hermitian : Submodule ℝ M where
  carrier := {X | Xᴴ = X}
  zero_mem' := Matrix.conjTranspose_zero
  add_mem' := fun hx hy => by
    change (_+_)ᴴ = _+_
    rw [Matrix.conjTranspose_add,hx,hy]
  smul_mem' := fun a X hx => by
    change (a • X)ᴴ = a • X
    rw [Matrix.conjTranspose_smul,star_trivial,hx]

theorem hw16_trace_mul_hermitian_real {X Y : M} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (Matrix.trace (X*Y)).im = 0 := by
  have h : star (Matrix.trace (X*Y)) = Matrix.trace (X*Y) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hX,hY,Matrix.trace_mul_comm Y X]
  have he := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at he
  linarith

def hw16ActualTracePairing : LinearMap.BilinForm ℝ M where
  toFun X :=
    { toFun := fun Y => (Matrix.trace (X*Y)).re
      map_add' := fun Y Z => by
        simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
      map_smul' := fun a Y => by
        simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re] }
  map_add' X Y := by
    apply LinearMap.ext
    intro Z
    change (Matrix.trace ((X+Y)*Z)).re = (Matrix.trace (X*Z)).re+(Matrix.trace (Y*Z)).re
    rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  map_smul' a X := by
    apply LinearMap.ext
    intro Y
    change (Matrix.trace ((a • X)*Y)).re = a • (Matrix.trace (X*Y)).re
    rw [Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re]

theorem hw16ActualTracePairing_symmetric (X Y : M) :
    hw16ActualTracePairing X Y = hw16ActualTracePairing Y X :=
  congrArg Complex.re (Matrix.trace_mul_comm X Y)

theorem hw16ActualTracePairing_self {X : M} (hX : Xᴴ = X) :
    hw16ActualTracePairing X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  change (Matrix.trace (X*X)).re = _
  have he : (Matrix.trace (X*X)).re = (Matrix.trace (X*Xᴴ)).re :=
    congrArg (fun Y : M => (Matrix.trace (X*Y)).re) hX.symm
  rw [he]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.re_sum,Complex.ofReal_re]

theorem hw16ActualTracePairing_self_eq_zero_iff {X : M} (hX : Xᴴ = X) :
    hw16ActualTracePairing X X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    rw [hw16ActualTracePairing_self hX] at h0
    have hrow i : (∑ j, Complex.normSq (X i j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
        Complex.normSq_nonneg (X i j))).1 h0 i (Finset.mem_univ i)
    ext i j
    change X i j = 0
    exact Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (X i j))).1
        (hrow i) j (Finset.mem_univ j))
  · rintro rfl
    rw [map_zero]

theorem homework16_2_hermitian_trace_nondegenerate {X : M} (hX : Xᴴ = X) :
    (∀ Y : M, Yᴴ = Y → hw16ActualTracePairing X Y = 0) ↔ X = 0 := by
  constructor
  · intro h
    exact (hw16ActualTracePairing_self_eq_zero_iff hX).1 (h X hX)
  · rintro rfl Y _
    rw [map_zero]
    rfl

#print axioms hw16_trace_mul_hermitian_real
#print axioms hw16ActualTracePairing_self
#print axioms homework16_2_hermitian_trace_nondegenerate
end CannasHarness.Smooth.Ch21HW16
