import CannasHarness.Chapter26ActualOrthogonalMatrixRadical
import Mathlib.Algebra.Lie.Basic

/-! The existing real skew-matrix commutator now supplies the native
Lean Lie algebra interface on its exact original carrier. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

variable {n : Type*} [Fintype n]

instance actualSOLieRing : LieRing (ActualSkew n) where
  bracket := actualSkewBracket
  add_lie A B C := by
    apply Subtype.ext
    simp only [actualSkewBracket_value,Submodule.coe_add]
    noncomm_ring
  lie_add A B C := by
    apply Subtype.ext
    simp only [actualSkewBracket_value,Submodule.coe_add]
    noncomm_ring
  lie_self A := by
    apply Subtype.ext
    exact sub_self (A.1 * A.1)
  leibniz_lie A B C := by
    apply Subtype.ext
    simp only [actualSkewBracket_value,Submodule.coe_add]
    noncomm_ring

instance actualSOLieAlgebra : LieAlgebra ℝ (ActualSkew n) where
  lie_smul r A B := by
    apply Subtype.ext
    change A.1 * (r • B.1) - (r • B.1) * A.1 = r • (A.1 * B.1 - B.1 * A.1)
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_sub]

@[simp] theorem actual_so_native_lie (A B : ActualSkew n) : ⁅A,B⁆ = actualSkewBracket A B := rfl

#print axioms actualSOLieRing
#print axioms actualSOLieAlgebra
end CannasHarness.Smooth.Ch26Orthogonal
