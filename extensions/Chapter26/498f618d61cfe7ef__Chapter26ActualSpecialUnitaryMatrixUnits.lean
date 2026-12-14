import CannasHarness.Chapter26ActualSpecialUnitaryAlgebra
import Mathlib.Data.Matrix.Basis

/-! Actual skew-Hermitian trace-zero matrix units and their three signed
commutators, obtained by ordinary multiplication of the complex matrices. -/

open Matrix Complex
open scoped Matrix

namespace CannasHarness.Smooth.Ch26SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

/-- The real antisymmetric generator of an ij-plane. -/
def unitF (i j : n) : ActualSU n :=
  ⟨single i j 1 - single j i 1, by
    apply su_mem_iff.mpr
    constructor
    · simp [Matrix.conjTranspose_sub, neg_sub]
    · by_cases h : i = j
      · subst j; simp
      · simp [Matrix.trace_sub, h, Ne.symm h]⟩

/-- The imaginary symmetric off-diagonal generator of the same plane. -/
def unitG (i j : n) : ActualSU n :=
  ⟨if i = j then 0 else single i j I + single j i I, by
    apply su_mem_iff.mpr
    by_cases h : i = j
    · simp [h]
    · rw [if_neg h]
      constructor
      · simp [Matrix.conjTranspose_add, Complex.star_def, Matrix.single_neg, add_comm]
      · simp [Matrix.trace_add, h, Ne.symm h]⟩

/-- The imaginary diagonal difference, with exactly zero complex trace. -/
def unitH (i j : n) : ActualSU n :=
  ⟨single i i I - single j j I, by
    apply su_mem_iff.mpr
    constructor
    · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_single, Complex.star_def,
        Complex.conj_I, ← Matrix.single_neg, neg_sub]
      abel
    · simp [Matrix.trace_sub]⟩

@[simp] theorem unitF_val (i j : n) : (unitF i j).1 = single i j (1 : ℂ) - single j i 1 := rfl
@[simp] theorem unitG_val (i j : n) :
    (unitG i j).1 = (if i = j then 0 else single i j I + single j i I) := rfl
@[simp] theorem unitH_val (i j : n) : (unitH i j).1 = single i i I - single j j I := rfl

theorem unitF_diag (i : n) : unitF i i = 0 := Subtype.ext (by simp)
theorem unitG_diag (i : n) : unitG i i = 0 := Subtype.ext (by simp)
theorem unitH_diag (i : n) : unitH i i = 0 := Subtype.ext (by simp)

theorem su_bracket_FG (i j : n) (h : i ≠ j) : ⁅unitF i j, unitG i j⁆ = (2 : ℝ) • unitH i j := by
  apply Subtype.ext
  change (⁅unitF i j, unitG i j⁆ : ActualSU n).1 = (2 : ℝ) • (unitH i j).1
  simp only [su_lie_val, unitF_val, unitG_val, unitH_val, if_neg h, two_smul]
  simp [sub_mul, add_mul, mul_sub, mul_add, h, Ne.symm h]
  abel

theorem su_bracket_HF (i j : n) (h : i ≠ j) : ⁅unitH i j, unitF i j⁆ = (2 : ℝ) • unitG i j := by
  apply Subtype.ext
  change (⁅unitH i j, unitF i j⁆ : ActualSU n).1 = (2 : ℝ) • (unitG i j).1
  simp only [su_lie_val, unitF_val, unitG_val, unitH_val, if_neg h, two_smul]
  simp [sub_mul, mul_sub, h, Ne.symm h]
  abel

theorem su_bracket_GH (i j : n) (h : i ≠ j) : ⁅unitG i j, unitH i j⁆ = (2 : ℝ) • unitF i j := by
  apply Subtype.ext
  change (⁅unitG i j, unitH i j⁆ : ActualSU n).1 = (2 : ℝ) • (unitF i j).1
  simp only [su_lie_val, unitF_val, unitG_val, unitH_val, if_neg h, two_smul]
  simp [sub_mul, add_mul, mul_sub, mul_add, h, Ne.symm h, Complex.I_mul_I, ← Matrix.single_neg]
  abel

end CannasHarness.Smooth.Ch26SpecialUnitary

#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_bracket_FG
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_bracket_HF
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_bracket_GH
