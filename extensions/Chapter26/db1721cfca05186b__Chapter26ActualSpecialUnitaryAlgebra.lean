import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

/-! The actual compact special-unitary matrix Lie algebra: traceless
skew-Hermitian complex matrices over the real scalars. The native operations
are the real matrix-linear operations and the genuine matrix commutator. -/

open scoped Matrix
open Matrix

namespace CannasHarness.Smooth.Ch26SpecialUnitary

variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℂ

def suSubmodule (n : Type*) [Fintype n] : Submodule ℝ (Matrix n n ℂ) where
  carrier := {A | Aᴴ = -A ∧ Matrix.trace A = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change Aᴴ = -A ∧ Matrix.trace A = 0 at hA
    change Bᴴ = -B ∧ Matrix.trace B = 0 at hB
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add]
    · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  smul_mem' := by
    intro r A hA
    change Aᴴ = -A ∧ Matrix.trace A = 0 at hA
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, hA.1, smul_neg]
      rfl
    · rw [Matrix.trace_smul, hA.2, smul_zero]

abbrev ActualSU (n : Type*) [Fintype n] := ↥(suSubmodule n)

theorem su_mem_iff {A : Mat} :
    A ∈ suSubmodule n ↔ Aᴴ = -A ∧ Matrix.trace A = 0 := Iff.rfl

theorem su_conjTranspose (A : ActualSU n) : (A.1 : Mat)ᴴ = -(A.1 : Mat) := A.2.1

theorem su_trace (A : ActualSU n) : Matrix.trace A.1 = 0 := A.2.2

/-- Actual commutator, closed under the original skew-Hermitian and trace conditions. -/
def suBracket (A B : ActualSU n) : ActualSU n :=
  ⟨A.1 * B.1 - B.1 * A.1, by
    refine su_mem_iff.mpr ⟨?_, ?_⟩
    · simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        su_conjTranspose, neg_sub]
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm A.1 B.1, sub_self]⟩

@[simp] theorem suBracket_val (A B : ActualSU n) :
    (suBracket A B).1 = A.1 * B.1 - B.1 * A.1 := rfl

instance actualSULieRing : LieRing (ActualSU n) where
  bracket := suBracket
  add_lie A B C := by
    apply Subtype.ext
    change (A.1 + B.1) * C.1 - C.1 * (A.1 + B.1) =
      (A.1 * C.1 - C.1 * A.1) + (B.1 * C.1 - C.1 * B.1)
    noncomm_ring
  lie_add A B C := by
    apply Subtype.ext
    change A.1 * (B.1 + C.1) - (B.1 + C.1) * A.1 =
      (A.1 * B.1 - B.1 * A.1) + (A.1 * C.1 - C.1 * A.1)
    noncomm_ring
  lie_self A := by
    apply Subtype.ext
    exact sub_self (A.1 * A.1)
  leibniz_lie A B C := by
    apply Subtype.ext
    simp only [suBracket_val, Submodule.coe_add]
    noncomm_ring

instance actualSULieAlgebra : LieAlgebra ℝ (ActualSU n) where
  lie_smul r A B := by
    apply Subtype.ext
    change A.1 * (r • B.1) - (r • B.1) * A.1 = r • (A.1 * B.1 - B.1 * A.1)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The native Lean Lie bracket really evaluates to the matrix commutator. -/
@[simp] theorem su_lie_val (A B : ActualSU n) :
    ⁅A, B⁆.1 = A.1 * B.1 - B.1 * A.1 := rfl

end CannasHarness.Smooth.Ch26SpecialUnitary

#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_lie_val
