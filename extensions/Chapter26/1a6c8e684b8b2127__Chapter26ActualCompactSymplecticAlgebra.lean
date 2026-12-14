import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing

/-! The compact symplectic matrix Lie algebra on the stock real
quaternions, with the genuine quaternion conjugate transpose and
matrix commutator. This is not the split symplectic algebra. -/

open scoped Matrix Quaternion
open Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CannasHarness.Smooth.Ch26CompactSymplectic

variable {n : Type*}
local notation "Mat" => Matrix n n ℍ[ℝ]

def spSubmodule (n : Type*) : Submodule ℝ (Matrix n n ℍ[ℝ]) where
  carrier := {A | Aᴴ = -A}
  zero_mem' := by
    change (0 : Matrix n n ℍ[ℝ])ᴴ = -(0 : Matrix n n ℍ[ℝ])
    rw [neg_zero]
    exact Matrix.conjTranspose_zero (α := ℍ[ℝ])
  add_mem' := by
    intro A B hA hB
    change Aᴴ = -A at hA
    change Bᴴ = -B at hB
    change (A+B)ᴴ = -(A+B)
    rw [Matrix.conjTranspose_add (α := ℍ[ℝ]) A B, hA, hB, neg_add]
  smul_mem' := by
    intro r A hA
    change Aᴴ = -A at hA
    change (r • A)ᴴ = -(r • A)
    apply Matrix.ext
    intro i j
    have e := congrArg (fun B : Matrix n n ℍ[ℝ] => B i j) hA
    change star (A j i) = -A i j at e
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Quaternion.star_smul, e, smul_neg]

abbrev ActualSp (n : Type*) := ↥(spSubmodule n)

theorem sp_mem_iff {A : Mat} : A ∈ spSubmodule n ↔ Aᴴ = -A := Iff.rfl
theorem sp_conjTranspose (A : ActualSp n) : (A.1 : Mat)ᴴ = -(A.1 : Mat) := A.2

variable [Fintype n]

def spBracket (A B : ActualSp n) : ActualSp n :=
  ⟨A.1*B.1 - B.1*A.1, sp_mem_iff.mpr (by
    simp only [Matrix.conjTranspose_sub (α := ℍ[ℝ]), Matrix.conjTranspose_mul (α := ℍ[ℝ]),
      sp_conjTranspose, neg_sub]
    rw [neg_mul_neg B.1 A.1, neg_mul_neg A.1 B.1])⟩

@[simp] theorem spBracket_val (A B : ActualSp n) :
    (spBracket A B).1 = A.1*B.1 - B.1*A.1 := rfl

instance actualSpLieRing : LieRing (ActualSp n) where
  bracket := spBracket
  add_lie A B C := by
    apply Subtype.ext
    change (A.1+B.1)*C.1 - C.1*(A.1+B.1) =
      (A.1*C.1-C.1*A.1) + (B.1*C.1-C.1*B.1)
    noncomm_ring
  lie_add A B C := by
    apply Subtype.ext
    change A.1*(B.1+C.1) - (B.1+C.1)*A.1 =
      (A.1*B.1-B.1*A.1) + (A.1*C.1-C.1*A.1)
    noncomm_ring
  lie_self A := by
    apply Subtype.ext
    exact sub_self (A.1 * A.1)
  leibniz_lie A B C := by
    apply Subtype.ext
    simp only [spBracket_val, Submodule.coe_add, mul_sub, sub_mul, ← Matrix.mul_assoc]
    abel

/-- Scalar multiplication by actual real quaternions is central. These
are the two matrix laws in the exact quaternion scalar instance. -/
theorem quaternion_mat_mul_real_smul (A B : Mat) (r : ℝ) :
    A * (r • B) = r • (A * B) := by
  letI : SMulCommClass ℝ ℍ[ℝ] ℍ[ℝ] := ⟨fun r a q => by
    change r • (a*q) = a*(r • q)
    rw [← Quaternion.coe_mul_eq_smul r (a*q), ← Quaternion.coe_mul_eq_smul r q,
      ← mul_assoc, Quaternion.coe_commutes r a, mul_assoc]⟩
  exact Matrix.mul_smul (α := ℍ[ℝ]) A r B

theorem quaternion_mat_real_smul_mul (A B : Mat) (r : ℝ) :
    (r • A) * B = r • (A * B) := by
  letI : IsScalarTower ℝ ℍ[ℝ] ℍ[ℝ] := ⟨fun r a q => by
    change (r • a)*q = r • (a*q)
    rw [← Quaternion.coe_mul_eq_smul r a, mul_assoc, Quaternion.coe_mul_eq_smul r (a*q)]⟩
  exact Matrix.smul_mul (α := ℍ[ℝ]) r A B

instance actualSpLieAlgebra : LieAlgebra ℝ (ActualSp n) where
  lie_smul r A B := by
    apply Subtype.ext
    change A.1*(r • B.1) - (r • B.1)*A.1 = r • (A.1*B.1-B.1*A.1)
    rw [quaternion_mat_mul_real_smul, quaternion_mat_real_smul_mul, smul_sub]

@[simp] theorem sp_lie_val (A B : ActualSp n) :
    (⁅A,B⁆ : ActualSp n).1 = A.1*B.1 - B.1*A.1 := rfl

end CannasHarness.Smooth.Ch26CompactSymplectic

#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_lie_val
