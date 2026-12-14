import CannasHarness.Chapter26ActualCompactSymplecticAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NormNum

/-! Exact quaternionic diagonal and paired off-diagonal skew-adjoint
matrix units, including the noncommutative quaternion order in their brackets. -/

open Matrix
open scoped Matrix Quaternion

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CannasHarness.Smooth.Ch26CompactSymplectic

def qi : ℍ[ℝ] := ⟨0,1,0,0⟩
def qj : ℍ[ℝ] := ⟨0,0,1,0⟩
def qk : ℍ[ℝ] := ⟨0,0,0,1⟩

theorem qi_star : star qi = -qi := Quaternion.star_eq_neg.mpr rfl
theorem qj_star : star qj = -qj := Quaternion.star_eq_neg.mpr rfl
theorem qk_star : star qk = -qk := Quaternion.star_eq_neg.mpr rfl

theorem qi_square : qi * qi = -1 := by
  apply Quaternion.ext <;> norm_num [qi]

theorem quaternion_IJ : qi*qj-qj*qi = (2 : ℝ) • qk := by
  apply Quaternion.ext <;> norm_num [qi,qj,qk]

theorem quaternion_JK : qj*qk-qk*qj = (2 : ℝ) • qi := by
  apply Quaternion.ext <;> norm_num [qi,qj,qk]

theorem quaternion_KI : qk*qi-qi*qk = (2 : ℝ) • qj := by
  apply Quaternion.ext <;> norm_num [qi,qj,qk]

variable {n : Type*} [DecidableEq n]

def spDiagonal (i : n) (q : ℍ[ℝ]) (h : star q = -q) : ActualSp n :=
  ⟨single i i q, sp_mem_iff.mpr (by rw [Matrix.conjTranspose_single (α := ℍ[ℝ]) i i q, h, Matrix.single_neg (α := ℍ[ℝ])])⟩

def spPairedUnit (i j : n) (q : ℍ[ℝ]) : ActualSp n :=
  ⟨single i j q - single j i (star q), sp_mem_iff.mpr (by
    simp only [Matrix.conjTranspose_sub (α := ℍ[ℝ]), Matrix.conjTranspose_single (α := ℍ[ℝ]),
      star_star q, neg_sub])⟩

@[simp] theorem spDiagonal_val (i : n) (q : ℍ[ℝ]) (h : star q = -q) :
    (spDiagonal i q h).1 = single i i q := rfl

@[simp] theorem spPairedUnit_val (i j : n) (q : ℍ[ℝ]) :
    (spPairedUnit i j q).1 = single i j q - single j i (star q) := rfl

abbrev spI (i : n) := spDiagonal i qi qi_star
abbrev spJ (i : n) := spDiagonal i qj qj_star
abbrev spK (i : n) := spDiagonal i qk qk_star

variable [Fintype n]

theorem sp_bracket_two_diagonals (i : n) (q r : ℍ[ℝ]) (hq : star q = -q) (hr : star r = -r) :
    (⁅spDiagonal i q hq, spDiagonal i r hr⁆ : ActualSp n).1 =
      single i i (q*r-r*q) := by
  simp only [sp_lie_val, spDiagonal_val, Matrix.single_mul_single_same (α := ℍ[ℝ])]
  exact (map_sub (Matrix.singleLinearMap ℝ i i) _ _).symm

theorem sp_bracket_IJ (i : n) : ⁅spI i, spJ i⁆ = (2 : ℝ) • spK i := by
  apply Subtype.ext
  change (⁅spDiagonal i qi qi_star, spDiagonal i qj qj_star⁆ : ActualSp n).1 =
    (2 : ℝ) • single i i qk
  rw [sp_bracket_two_diagonals, quaternion_IJ, Matrix.smul_single (R := ℝ) (α := ℍ[ℝ])]

theorem sp_bracket_JK (i : n) : ⁅spJ i, spK i⁆ = (2 : ℝ) • spI i := by
  apply Subtype.ext
  change (⁅spDiagonal i qj qj_star, spDiagonal i qk qk_star⁆ : ActualSp n).1 =
    (2 : ℝ) • single i i qi
  rw [sp_bracket_two_diagonals, quaternion_JK, Matrix.smul_single (R := ℝ) (α := ℍ[ℝ])]

theorem sp_bracket_KI (i : n) : ⁅spK i, spI i⁆ = (2 : ℝ) • spJ i := by
  apply Subtype.ext
  change (⁅spDiagonal i qk qk_star, spDiagonal i qi qi_star⁆ : ActualSp n).1 =
    (2 : ℝ) • single i i qj
  rw [sp_bracket_two_diagonals, quaternion_KI, Matrix.smul_single (R := ℝ) (α := ℍ[ℝ])]

/-- The quaternion used to generate an off-diagonal direction is multiplied
on the left. The reverse matrix entry is its negative conjugate. -/
theorem sp_bracket_diag_paired (i j : n) (h : i ≠ j) (a q : ℍ[ℝ]) (ha : star a = -a) :
    ⁅spDiagonal i a ha, spPairedUnit i j q⁆ = spPairedUnit i j (a*q) := by
  apply Subtype.ext
  simp [sp_lie_val, mul_sub, sub_mul, h, Ne.symm h, star_mul, ha]
  rw [mul_neg (star q) a, ← Matrix.single_neg (α := ℍ[ℝ]) j i (star q*a), sub_neg_eq_add]

end CannasHarness.Smooth.Ch26CompactSymplectic

#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.quaternion_IJ
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_bracket_KI
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_bracket_diag_paired
