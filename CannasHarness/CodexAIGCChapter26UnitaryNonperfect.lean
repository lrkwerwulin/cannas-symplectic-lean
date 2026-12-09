import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Basic

/-! §26.3 PDF175:b002: trace obstruction in the actual real matrix
Lie algebra of skew-Hermitian complex matrices. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch26UnitaryExamples
open scoped Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The usual real matrix model of the unitary Lie algebra. No installed
charted-space structure on the unitary group is required for this definition. -/
def unitaryMatrixLieAlgebra : LieSubalgebra ℝ (Matrix n n ℂ) where
  __ := skewAdjoint.submodule ℝ (Matrix n n ℂ)
  lie_mem' := by
    intro A B hA hB
    change star A = -A at hA
    change star B = -B at hB
    change star ⁅A,B⁆ = -⁅A,B⁆
    rw [Ring.lie_def, star_sub, star_mul, star_mul, hA, hB, neg_mul_neg, neg_mul_neg, neg_sub]

@[simp] theorem mem_unitaryMatrixLieAlgebra (A : Matrix n n ℂ) :
    A ∈ unitaryMatrixLieAlgebra n ↔ Aᴴ = -A := Iff.rfl

/-- Infinitesimal imaginary scalar, corresponding to the scalar circle. -/
def imaginaryIdentity : unitaryMatrixLieAlgebra n :=
  ⟨Complex.I • (1 : Matrix n n ℂ), by
    change star (Complex.I • (1 : Matrix n n ℂ)) = -(Complex.I • (1 : Matrix n n ℂ))
    rw [star_smul,star_one,Complex.star_def,Complex.conj_I,neg_smul]⟩

theorem imaginaryIdentity_central (A : unitaryMatrixLieAlgebra n) :
    ⁅imaginaryIdentity n,A⁆ = 0 := by
  apply Subtype.ext
  change Complex.I • (1 : Matrix n n ℂ) * (A : Matrix n n ℂ) -
    (A : Matrix n n ℂ) * (Complex.I • (1 : Matrix n n ℂ)) = 0
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, sub_self]

/-- Trace of an actual bracket in the matrix model vanishes. -/
theorem trace_unitaryMatrix_bracket (A B : unitaryMatrixLieAlgebra n) :
    Matrix.trace (↑⁅A,B⁆ : Matrix n n ℂ) = 0 := by
  change Matrix.trace ((A : Matrix n n ℂ) * (B : Matrix n n ℂ) -
    (B : Matrix n n ℂ) * (A : Matrix n n ℂ)) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm (A : Matrix n n ℂ) (B : Matrix n n ℂ),sub_self]

def unitaryMatrixCommutatorSpan : Submodule ℝ (unitaryMatrixLieAlgebra n) :=
  Submodule.span ℝ {X | ∃ A B : unitaryMatrixLieAlgebra n, ⁅A,B⁆ = X}

private def unitaryMatrixTrace : unitaryMatrixLieAlgebra n →ₗ[ℝ] ℂ :=
  (Matrix.traceLinearMap n ℝ ℂ).comp (unitaryMatrixLieAlgebra n).toSubmodule.subtype

theorem unitaryMatrixCommutatorSpan_le_traceKer :
    unitaryMatrixCommutatorSpan n ≤ LinearMap.ker (unitaryMatrixTrace n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,B,rfl⟩
  exact trace_unitaryMatrix_bracket n A B

theorem trace_imaginaryIdentity [Nonempty n] :
    Matrix.trace (imaginaryIdentity n : Matrix n n ℂ) ≠ 0 := by
  change Matrix.trace (Complex.I • (1 : Matrix n n ℂ)) ≠ 0
  rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  exact mul_ne_zero Complex.I_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))

/-- The printed U(n) obstruction: for positive size, the usual real
skew-Hermitian Lie algebra is not perfect. -/
theorem unitaryMatrixLieAlgebra_not_perfect [Nonempty n] :
    unitaryMatrixCommutatorSpan n ≠ ⊤ := by
  intro h
  have hx : imaginaryIdentity n ∈ unitaryMatrixCommutatorSpan n := by rw [h]; trivial
  exact trace_imaginaryIdentity n (unitaryMatrixCommutatorSpan_le_traceKer n hx)

/-- Scalar unitary matrices lie in the actual Mathlib unitary group. -/
def scalarUnitary (z : ℂ) (hz : z * star z = 1) : Matrix.unitaryGroup n ℂ :=
  ⟨z • (1 : Matrix n n ℂ), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_smul,star_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,hz,one_smul])⟩

theorem scalarUnitary_central (z : ℂ) (hz : z * star z = 1)
    (U : Matrix.unitaryGroup n ℂ) : Commute (scalarUnitary n z hz) U := by
  show scalarUnitary n z hz * U = U * scalarUnitary n z hz
  apply Subtype.ext
  change (z • (1 : Matrix n n ℂ)) * (U : Matrix n n ℂ) = (↑U : Matrix n n ℂ) * (z • 1)
  rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

#print axioms trace_unitaryMatrix_bracket
#print axioms unitaryMatrixLieAlgebra_not_perfect
#print axioms scalarUnitary_central
end CannasHarness.Smooth.Ch26UnitaryExamples
