import CannasHarness.Chapter26ActualComplexDeterminantDerivative
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! On the true determinant-positive neighborhood of the identity, the
special-unitary carrier is the zero set of the Hermitian defect and the
imaginary determinant. Their actual joint linearization has an explicit
right inverse along Hermitian matrices and a single imaginary diagonal
direction. This is the local submersion input, not a supplied atlas. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Matrix Set
open scoped Matrix Matrix.Norms.Operator ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem actualSU_positiveDet_open : IsOpen {A : Mat | 0 < A.det.re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_id.matrix_det)

theorem actualSU_unitary_positiveDet_eq_one (A : Mat)
    (hU : A ∈ Matrix.unitaryGroup n ℂ) (hpos : 0 < A.det.re) (him : A.det.im = 0) :
    A.det = 1 := by
  have hd := (Matrix.det_of_mem_unitary hU).1
  have hh : (Complex.normSq A.det : ℂ) = 1 := Complex.normSq_eq_conj_mul_self.trans hd
  have hr : A.det.re * A.det.re = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re, Complex.normSq_apply, him, mul_zero, add_zero]
      using congrArg Complex.re hh
  have hh' : A.det.re * A.det.re = (1:ℝ) * 1 := by simpa using hr
  obtain h | h := mul_self_eq_mul_self_iff.mp hh'
  · exact Complex.ext (h.trans Complex.one_re.symm) (him.trans Complex.one_im.symm)
  · rw [h] at hpos
    exact ((neg_lt_zero.mpr zero_lt_one).not_gt hpos).elim

theorem actualSU_mem_iff_normal_zero_positive (A : Mat) (hpos : 0 < A.det.re) :
    A ∈ Matrix.specialUnitaryGroup n ℂ ↔ Aᴴ * A = 1 ∧ A.det.im = 0 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rintro ⟨hU,hd⟩
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp hU, by rw [hd,Complex.one_im]⟩
  · rintro ⟨ho,hi⟩
    have hU : A ∈ Matrix.unitaryGroup n ℂ := Matrix.mem_unitaryGroup_iff'.mpr ho
    exact ⟨hU, actualSU_unitary_positiveDet_eq_one A hU hpos hi⟩

def suRealAdjointCLM : Mat →L[ℝ] Mat where
  toLinearMap :=
    { toFun := fun A => Aᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A => Matrix.conjTranspose_smul r A }
  cont := continuous_id.matrix_conjTranspose

omit [Fintype n] [DecidableEq n] in
@[simp] theorem suRealAdjointCLM_apply (A : Mat) : suRealAdjointCLM A = Aᴴ := rfl

def suHermitianNormalCLM : Mat →L[ℝ] Mat :=
  (1/2:ℝ) • (suRealAdjointCLM + ContinuousLinearMap.id ℝ Mat)

theorem actualSU_hermitian_defect_hasFDerivAt_one :
    HasFDerivAt (fun A : Mat => (1/2:ℝ) • (Aᴴ*A-1)) suHermitianNormalCLM (1:Mat) := by
  have ha : HasFDerivAt (fun A : Mat => Aᴴ) suRealAdjointCLM (1:Mat) :=
    suRealAdjointCLM.hasFDerivAt
  have hi : HasFDerivAt (fun A : Mat => A) (ContinuousLinearMap.id ℝ Mat) (1:Mat) :=
    (ContinuousLinearMap.id ℝ Mat).hasFDerivAt
  have hprod : HasFDerivAt (fun A : Mat => Aᴴ * A)
      (suRealAdjointCLM + ContinuousLinearMap.id ℝ Mat) (1:Mat) := by
    refine (ha.mul' hi).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro X
    change (1:Mat)ᴴ * X + Xᴴ * (1:Mat) = Xᴴ + X
    simp [add_comm]
  exact (hprod.sub_const (1:Mat)).const_smul (1/2:ℝ)

def suImaginaryDiagonal (j : n) : Mat := Matrix.single j j Complex.I

omit [Fintype n] in
theorem suImaginaryDiagonal_skew (j : n) :
    (suImaginaryDiagonal j)ᴴ = -(suImaginaryDiagonal j) := by
  simpa [suImaginaryDiagonal,Complex.conj_I] using (Matrix.single_neg j j Complex.I).symm

omit [DecidableEq n] in
theorem suHermitian_im_trace_zero (Y : Mat) (hY : Yᴴ = Y) :
    Y.trace.im = 0 := by
  have h : star Y.trace = Y.trace := by rw [← Matrix.trace_conjTranspose,hY]
  have hi := congrArg Complex.im h
  change -Y.trace.im = Y.trace.im at hi
  exact CharZero.neg_eq_self_iff.mp hi

/-- A right inverse for both real normal components at I. The ambient input
is the actual matrix Y + r i Eⱼⱼ, with Y Hermitian; it is not a coordinate
model with its normal derivative stipulated. -/
theorem actualSU_joint_normal_derivative_right_inverse (j : n) (Y : Mat) (hY : Yᴴ = Y) (r : ℝ) :
    let X := Y + r • suImaginaryDiagonal j
    fderiv ℝ (fun A : Mat => (1/2:ℝ) • (Aᴴ*A-1)) (1:Mat) X = Y ∧
      fderiv ℝ (fun A : Mat => A.det.im) (1:Mat) X = r := by
  dsimp only
  constructor
  · rw [actualSU_hermitian_defect_hasFDerivAt_one.fderiv]
    change (1/2:ℝ) • ((Y + r • suImaginaryDiagonal j)ᴴ + (Y + r • suImaginaryDiagonal j)) = Y
    have h : (Y + r • suImaginaryDiagonal j)ᴴ + (Y + r • suImaginaryDiagonal j) = Y + Y := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hY, suImaginaryDiagonal_skew, star_trivial, smul_neg]
      abel
    rw [h, ← two_smul ℝ Y, smul_smul]
    norm_num
  · rw [actualComplexDet_im_hasRealFDerivAt_one.fderiv]
    simp [suImaginaryDiagonal, Matrix.trace_add, suHermitian_im_trace_zero Y hY]

/-- The exact kernel of the actual two-component normal derivative is the
space of traceless, skew-Hermitian matrices. Only the imaginary trace is
a separate normal equation, since the real trace is zero on skew matrices. -/
theorem actualSU_joint_normal_derivative_kernel (X : Mat) :
    (fderiv ℝ (fun A : Mat => (1/2:ℝ) • (Aᴴ*A-1)) (1:Mat) X = 0 ∧
      fderiv ℝ (fun A : Mat => A.det.im) (1:Mat) X = 0) ↔ Xᴴ = -X ∧ X.trace = 0 := by
  rw [actualSU_hermitian_defect_hasFDerivAt_one.fderiv,
    actualComplexDet_im_hasRealFDerivAt_one.fderiv]
  change ((1/2:ℝ) • (Xᴴ + X) = 0 ∧ (complexMatrixTraceCLM X).im = 0) ↔ _
  rw [complexMatrixTraceCLM_apply]
  constructor
  · rintro ⟨hH,hI⟩
    have hz : Xᴴ + X = 0 := (smul_eq_zero.mp hH).resolve_left (by norm_num)
    have hs : Xᴴ = -X := calc
      Xᴴ = (Xᴴ + X) - X := (add_sub_cancel_right _ _).symm
      _ = -X := by rw [hz, zero_sub]
    have ht : star X.trace = -X.trace := by rw [← Matrix.trace_conjTranspose, hs, Matrix.trace_neg]
    have hr0 := congrArg Complex.re ht
    change X.trace.re = -X.trace.re at hr0
    have hR := CharZero.neg_eq_self_iff.mp hr0.symm
    exact ⟨hs,Complex.ext (hR.trans Complex.zero_re.symm) (hI.trans Complex.zero_im.symm)⟩
  · rintro ⟨hs,ht⟩
    simp [hs,ht]

#print axioms actualSU_positiveDet_open
#print axioms actualSU_unitary_positiveDet_eq_one
#print axioms actualSU_mem_iff_normal_zero_positive
#print axioms actualSU_hermitian_defect_hasFDerivAt_one
#print axioms actualSU_joint_normal_derivative_right_inverse
#print axioms actualSU_joint_normal_derivative_kernel

end
end CannasHarness.Smooth.Ch26SpecialUnitary
