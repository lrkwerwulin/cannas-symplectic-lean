import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Module
namespace CannasHarness.Chapter28IntegerEdgeRealExtension
variable {n : ℕ}
abbrev IntegerEdgeVector (n : ℕ) := Fin n→ℤ
abbrev RealEdgeVector (n : ℕ) := Fin n→ℝ
/-- Literal standard lattice inclusion. No real spanning assumption. -/
def actualIntegerVectorCast (z : IntegerEdgeVector n) : RealEdgeVector n := fun i↦(z i : ℝ)
variable (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
def actualIntegerEdgeMatrix : Matrix (Fin n) (Fin n) ℤ := (Pi.basisFun ℤ (Fin n)).toMatrix B
def actualIntegerEdgeInverse : Matrix (Fin n) (Fin n) ℤ := B.toMatrix (Pi.basisFun ℤ (Fin n))
theorem actualIntegerEdgeMatrix_inverse : actualIntegerEdgeMatrix B*actualIntegerEdgeInverse B=1 :=
  Basis.toMatrix_mul_toMatrix_flip _ _
theorem actualIntegerEdgeInverse_matrix : actualIntegerEdgeInverse B*actualIntegerEdgeMatrix B=1 :=
  Basis.toMatrix_mul_toMatrix_flip _ _
def actualIntegerEdgeRealMatrix : Matrix (Fin n) (Fin n) ℝ :=
  (actualIntegerEdgeMatrix B).map (Int.castRingHom ℝ)
def actualIntegerEdgeRealInverse : Matrix (Fin n) (Fin n) ℝ :=
  (actualIntegerEdgeInverse B).map (Int.castRingHom ℝ)
theorem actualIntegerEdgeRealMatrix_inverse :
    actualIntegerEdgeRealMatrix B*actualIntegerEdgeRealInverse B=1 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ↦A.map (Int.castRingHom ℝ))
    (actualIntegerEdgeMatrix_inverse B)
  rw [Matrix.map_mul (f := Int.castRingHom ℝ)] at h
  simpa [actualIntegerEdgeRealMatrix,actualIntegerEdgeRealInverse] using h
theorem actualIntegerEdgeRealInverse_matrix :
    actualIntegerEdgeRealInverse B*actualIntegerEdgeRealMatrix B=1 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℤ↦A.map (Int.castRingHom ℝ))
    (actualIntegerEdgeInverse_matrix B)
  rw [Matrix.map_mul (f := Int.castRingHom ℝ)] at h
  simpa [actualIntegerEdgeRealMatrix,actualIntegerEdgeRealInverse] using h
/-- Actual real invertibility is CONSTRUCTED by casting the two-sided
integer inverse. It is not inferred from an unproved lattice claim. -/
def actualIntegerEdgeRealEquiv : RealEdgeVector n≃ₗ[ℝ]RealEdgeVector n :=
  Matrix.toLin'OfInv (actualIntegerEdgeRealInverse_matrix B) (actualIntegerEdgeRealMatrix_inverse B)
/-- True complete real basis whose vectors are the literal original
integer edge directions,inside the unchanged standard ambient R^n. -/
def actualIntegerEdgeRealBasis : Basis (Fin n) ℝ (RealEdgeVector n) :=
  (Pi.basisFun ℝ (Fin n)).map (actualIntegerEdgeRealEquiv B)
theorem actualIntegerEdgeRealBasis_value (i : Fin n) :
    actualIntegerEdgeRealBasis B i=actualIntegerVectorCast (B i) := by
  change Matrix.toLin' (actualIntegerEdgeRealMatrix B) ((Pi.basisFun ℝ (Fin n)) i)=_
  rw [Matrix.toLin'_apply,Pi.basisFun_apply,Matrix.mulVec_single_one]
  ext j
  simp [actualIntegerEdgeRealMatrix,actualIntegerEdgeMatrix,Basis.toMatrix_apply,
    actualIntegerVectorCast,Matrix.col_apply]
/-- Genuine real expansion of ANY original integer vector,from the
original integer basis coefficients. Cast preserves the actual sum. -/
theorem actualIntegerVectorCast_expansion (z : IntegerEdgeVector n) :
    actualIntegerVectorCast z=
      ∑i : Fin n,(B.repr z i : ℝ)•actualIntegerEdgeRealBasis B i := by
  ext j
  simp_rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,actualIntegerEdgeRealBasis_value]
  change (z j : ℝ)=∑i : Fin n,(B.repr z i : ℝ)*(B i j : ℝ)
  have h := congr_fun (B.sum_repr z) j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  exact_mod_cast h.symm
/-- Real coordinates on the literal lattice agree with the original
integer coordinates,not merely an unspecified change of basis. -/
theorem actualIntegerEdgeRealBasis_repr (z : IntegerEdgeVector n) (i : Fin n) :
    (actualIntegerEdgeRealBasis B).repr (actualIntegerVectorCast z) i=(B.repr z i : ℝ) := by
  rw [actualIntegerVectorCast_expansion B z,map_sum]
  simp [Basis.repr_self,Finsupp.single_apply]
end CannasHarness.Chapter28IntegerEdgeRealExtension
