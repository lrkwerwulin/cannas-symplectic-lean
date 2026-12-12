import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Determinant of a reduced form with a genuine principal angle
and transverse moment column. The base-angle chart need not be horizontal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Smooth.Ch30BookCircle
open Matrix

def principalAngleMixedColumns {ι : Type*} (a : ι→ℝ) : Matrix ι (Fin 2) ℝ :=
  fun i j => if j=1 then a i else 0

def principalAngleMixedRows {ι : Type*} (a : ι→ℝ) : Matrix (Fin 2) ι ℝ :=
  -(principalAngleMixedColumns a).transpose

def principalAngleVerticalBlock (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,k;-k,0]

def principalAngleBlockMatrix {ι : Type*} (A : Matrix ι ι ℝ) (a : ι→ℝ) (k : ℝ) :
    Matrix (ι⊕Fin 2) (ι⊕Fin 2) ℝ :=
  fromBlocks A (principalAngleMixedColumns a) (principalAngleMixedRows a)
    (principalAngleVerticalBlock k)

/-- Cancel the mixed connection column by a shear, with no
hypothesis that the base coefficients give an invertible matrix. -/
theorem principal_angle_block_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a : ι→ℝ) (k : ℝ) (hk : k≠0) :
    (principalAngleBlockMatrix A a k).det=k^2*A.det := by
  let B := principalAngleMixedColumns a
  let C := principalAngleMixedRows a
  let J := principalAngleVerticalBlock k
  let P : Matrix ι (Fin 2) ℝ := fun i j => if j=0 then -(a i)/k else 0
  let S : Matrix (ι⊕Fin 2) (ι⊕Fin 2) ℝ := fromBlocks 1 P 0 1
  have hPC : P*C=0 := by
    ext i j
    simp [Matrix.mul_apply,P,C,principalAngleMixedRows,
      principalAngleMixedColumns]
  have hPJ : P*J= -B := by
    ext i j
    fin_cases j
    · simp [Matrix.mul_apply,P,J,principalAngleVerticalBlock,B,
        principalAngleMixedColumns]
    · simp [Matrix.mul_apply,P,J,principalAngleVerticalBlock,B,
        principalAngleMixedColumns,hk]
  have hJ : J.det=k^2 := by
    change (Matrix.det !![(0:ℝ),k;-k,0])=k^2
    rw [Matrix.det_fin_two_of]
    ring
  have hS : S.det=1 := by simp [S,Matrix.det_fromBlocks_zero₂₁]
  have hElim : S*(principalAngleBlockMatrix A a k)=fromBlocks A 0 C J := by
    change fromBlocks 1 P 0 1 * fromBlocks A B C J=fromBlocks A 0 C J
    rw [Matrix.fromBlocks_multiply]
    simp [hPC,hPJ]
  have h := congrArg Matrix.det hElim
  rw [Matrix.det_mul,hS,one_mul,Matrix.det_fromBlocks_zero₁₂,hJ,mul_comm A.det] at h
  exact h

/-- The nonnegative volume coefficient of the same matrix and
the actual angular scale, including an orientation-reversing marking. -/
theorem principal_angle_block_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (a : ι→ℝ) (k : ℝ) (hk : k≠0) :
    Real.sqrt ((principalAngleBlockMatrix A a k).det)= |k| * Real.sqrt A.det := by
  rw [principal_angle_block_det A a k hk,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq_eq_abs]

#print axioms principal_angle_block_det
#print axioms principal_angle_block_density
end CannasHarness.Smooth.Ch30BookCircle
