import CannasHarness.Chapter26ActualOrthogonalMatrixBracket
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.NormNum

/-! Cayley and inverse Cayley maps on the actual determinant-one orthogonal
matrices and the accepted skew-real matrices. Equations are checked in the
noncommuting ambient matrix ring. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Matrix
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

abbrev ActualSO (n : Type*) [Fintype n] [DecidableEq n] :=
  Matrix.specialOrthogonalGroup n ℝ

/-- Cayley map from a real skew matrix to an actual determinant-one matrix. -/
def cayleyPlus (A : Mat) : Mat := (1+A)*(1-A)⁻¹

/-- Its actual inverse on group elements for which Q+I is invertible. -/
def cayleyMinus (Q : Mat) : Mat := (Q-1)*(Q+1)⁻¹

private theorem cancelRight {X Y B : Mat} (hB : IsUnit B.det) (h : X*B = Y*B) : X=Y :=
  Matrix.mul_left_injective_of_inv B B⁻¹ (Matrix.mul_nonsing_inv B hB) h

private theorem cancelLeft {X Y B : Mat} (hB : IsUnit B.det) (h : B*X = B*Y) : X=Y :=
  Matrix.mul_right_injective_of_inv B⁻¹ B (Matrix.nonsing_inv_mul B hB) h

theorem cayleyPlus_mul (A : Mat) (hA : IsUnit (1-A).det) :
    cayleyPlus A * (1-A) = 1+A :=
  Matrix.nonsing_inv_mul_cancel_right (1-A) (1+A) hA

theorem cayleyMinus_mul (Q : Mat) (hQ : IsUnit (Q+1).det) :
    cayleyMinus Q * (Q+1) = Q-1 :=
  Matrix.nonsing_inv_mul_cancel_right (Q+1) (Q-1) hQ

theorem det_two_ones_unit : IsUnit (1+1 : Mat).det := by
  apply Matrix.isUnit_det_of_right_inverse (B := (1/2 : ℝ) • (1:Mat))
  rw [Matrix.mul_smul,Matrix.mul_one,smul_add,← add_smul]
  norm_num

private theorem goodLeft_of_mul_two {B C : Mat} (e : B*C = 1+1) : IsUnit B.det := by
  have hz : B.det*C.det ≠ 0 := by
    rw [← Matrix.det_mul,e]
    exact det_two_ones_unit.ne_zero
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hz)

theorem cayleyPlus_add_one_mul (A : Mat) (hA : IsUnit (1-A).det) :
    (cayleyPlus A + 1)*(1-A) = 1+1 := by
  rw [add_mul,cayleyPlus_mul A hA,Matrix.one_mul]
  noncomm_ring

theorem one_sub_cayleyMinus_mul (Q : Mat) (hQ : IsUnit (Q+1).det) :
    (1-cayleyMinus Q)*(Q+1) = 1+1 := by
  rw [sub_mul,cayleyMinus_mul Q hQ,Matrix.one_mul]
  noncomm_ring

theorem cayleyPlus_domain_to_inverse (A : Mat) (hA : IsUnit (1-A).det) :
    IsUnit (cayleyPlus A + 1).det := goodLeft_of_mul_two (cayleyPlus_add_one_mul A hA)

theorem cayleyMinus_domain_to_inverse (Q : Mat) (hQ : IsUnit (Q+1).det) :
    IsUnit (1-cayleyMinus Q).det := goodLeft_of_mul_two (one_sub_cayleyMinus_mul Q hQ)

theorem cayleyMinus_cayleyPlus (A : Mat) (hA : IsUnit (1-A).det) :
    cayleyMinus (cayleyPlus A) = A := by
  apply cancelRight (cayleyPlus_domain_to_inverse A hA)
  rw [cayleyMinus_mul _ (cayleyPlus_domain_to_inverse A hA)]
  apply cancelRight hA
  calc
    (cayleyPlus A - 1)*(1-A) = A+A := by
      rw [sub_mul,cayleyPlus_mul A hA,Matrix.one_mul]
      noncomm_ring
    _ = A * ((cayleyPlus A+1)*(1-A)) := by
      rw [cayleyPlus_add_one_mul A hA, mul_add, Matrix.mul_one]
    _ = (A*(cayleyPlus A+1))*(1-A) := (Matrix.mul_assoc _ _ _).symm

theorem cayleyPlus_cayleyMinus (Q : Mat) (hQ : IsUnit (Q+1).det) :
    cayleyPlus (cayleyMinus Q) = Q := by
  apply cancelRight (cayleyMinus_domain_to_inverse Q hQ)
  rw [cayleyPlus_mul _ (cayleyMinus_domain_to_inverse Q hQ)]
  apply cancelRight hQ
  calc
    (1+cayleyMinus Q)*(Q+1) = Q+Q := by
      rw [add_mul,cayleyMinus_mul Q hQ,Matrix.one_mul]
      noncomm_ring
    _ = Q * ((1-cayleyMinus Q)*(Q+1)) := by
      rw [one_sub_cayleyMinus_mul Q hQ, mul_add, Matrix.mul_one]
    _ = (Q*(1-cayleyMinus Q))*(Q+1) := (Matrix.mul_assoc _ _ _).symm

theorem cayleyPlus_is_orthogonal (A : Mat) (hA : IsUnit (1-A).det) (hskew : Aᵀ = -A) :
    (cayleyPlus A)ᵀ * cayleyPlus A = 1 := by
  apply cancelRight hA
  apply cancelLeft (Matrix.isUnit_det_transpose (1-A) hA)
  calc
    (1-A)ᵀ*((cayleyPlus A)ᵀ*cayleyPlus A*(1-A)) =
        (cayleyPlus A*(1-A))ᵀ*(cayleyPlus A*(1-A)) := by
      simp [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = (1+A)ᵀ*(1+A) := by rw [cayleyPlus_mul A hA]
    _ = (1-A)ᵀ*(1*(1-A)) := by
      simp [Matrix.transpose_add,Matrix.transpose_sub,hskew]
      noncomm_ring

theorem cayleyPlus_det_one (A : Mat) (hA : IsUnit (1-A).det) (hskew : Aᵀ = -A) :
    (cayleyPlus A).det = 1 := by
  have hd : (1+A).det = (1-A).det := by
    rw [← Matrix.det_transpose (1+A),Matrix.transpose_add,Matrix.transpose_one,hskew,sub_eq_add_neg]
  rw [cayleyPlus,Matrix.det_mul,hd,mul_comm]
  exact Matrix.det_nonsing_inv_mul_det _ hA

theorem cayleyPlus_mem_actualSO (A : ActualSkew n) (hA : IsUnit (1-A.val).det) :
    cayleyPlus A.val ∈ Matrix.specialOrthogonalGroup n ℝ := by
  have hl := cayleyPlus_is_orthogonal A.val hA A.2
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_,cayleyPlus_det_one A.val hA A.2⟩
  exact ⟨hl,_root_.mul_eq_one_comm.mp hl⟩

theorem cayleyMinus_is_skew (Q : Mat) (hQ : IsUnit (Q+1).det) (horth : Qᵀ*Q=1) :
    (cayleyMinus Q)ᵀ = -(cayleyMinus Q) := by
  apply cancelRight hQ
  apply cancelLeft (Matrix.isUnit_det_transpose (Q+1) hQ)
  have htr : (Q+1)ᵀ*(cayleyMinus Q)ᵀ = (Q-1)ᵀ := by
    rw [← Matrix.transpose_mul,cayleyMinus_mul Q hQ]
  calc
    (Q+1)ᵀ*((cayleyMinus Q)ᵀ*(Q+1)) = (Q-1)ᵀ*(Q+1) := by
      rw [← Matrix.mul_assoc,htr]
    _ = Qᵀ-Q := by
      rw [Matrix.transpose_sub,Matrix.transpose_one]
      simp only [sub_mul,mul_add,Matrix.one_mul,Matrix.mul_one,horth]
      noncomm_ring
    _ = -((Q+1)ᵀ*(Q-1)) := by
      rw [Matrix.transpose_add,Matrix.transpose_one]
      simp only [add_mul,mul_sub,Matrix.one_mul,Matrix.mul_one,horth]
      noncomm_ring
    _ = (Q+1)ᵀ*((-cayleyMinus Q)*(Q+1)) := by
      rw [Matrix.neg_mul,Matrix.mul_neg,cayleyMinus_mul Q hQ]

theorem cayleyMinus_mem_actualSkew (Q : ActualSO n) (hQ : IsUnit (Q.val+1).det) :
    cayleyMinus Q.val ∈ actualSkewMatrices n :=
  cayleyMinus_is_skew Q.val hQ
    Q.2.1.1

#print axioms cayleyMinus_cayleyPlus
#print axioms cayleyPlus_cayleyMinus
#print axioms cayleyPlus_mem_actualSO
#print axioms cayleyMinus_mem_actualSkew

end
end CannasHarness.Smooth.Ch26Orthogonal
