import CannasHarness.Chapter26ActualSUDeterminantNormalSlice

/-! Independent checks on the literal stock determinant and both normal
equations on the original complex matrix subtype. -/

namespace CannasRaw.Ch26ActualSUDeterminant

open Matrix Set
open scoped Matrix Matrix.Norms.Operator ContDiff
open CannasHarness.Smooth.Ch26SpecialUnitary
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem raw_actual_complex_det_identity (X : Mat) :
    fderiv ℂ (fun A : Mat => Matrix.det A) (1:Mat) X = X.trace := by
  rw [actualComplexDet_hasFDerivAt_one.fderiv, complexMatrixTraceCLM_apply]

theorem raw_actual_real_det_identity (X : Mat) :
    fderiv ℝ (fun A : Mat => Matrix.det A) (1:Mat) X = X.trace := by
  rw [actualComplexDet_hasRealFDerivAt_one.fderiv]
  exact complexMatrixTraceCLM_apply X

theorem raw_actual_real_imaginary_det_identity (X : Mat) :
    fderiv ℝ (fun A : Mat => (Matrix.det A).im) (1:Mat) X = X.trace.im := by
  rw [actualComplexDet_im_hasRealFDerivAt_one.fderiv]
  change (complexMatrixTraceCLM X).im = X.trace.im
  rw [complexMatrixTraceCLM_apply]

theorem raw_actual_det_smooth_real : ContDiff ℝ ∞ (fun A : Mat => Matrix.det A) :=
  actualComplexDet_contDiff_real

theorem raw_actual_su_positive_normal_slice :
    IsOpen {A : Mat | 0 < A.det.re} ∧ (1:Mat) ∈ {A : Mat | 0 < A.det.re} ∧
      ∀ A : Mat, 0 < A.det.re →
        (A ∈ Matrix.specialUnitaryGroup n ℂ ↔ Aᴴ*A = 1 ∧ A.det.im = 0) := by
  refine ⟨actualSU_positiveDet_open, ?_, actualSU_mem_iff_normal_zero_positive⟩
  change 0 < (Matrix.det (1:Mat)).re
  simp

theorem raw_actual_su_normal_joint_split (j : n) (Y : Mat) (hY : Yᴴ = Y) (r : ℝ) :
    let X := Y + r • Matrix.single j j Complex.I
    fderiv ℝ (fun A : Mat => (1/2:ℝ) • (Aᴴ*A-1)) (1:Mat) X = Y ∧
      fderiv ℝ (fun A : Mat => (Matrix.det A).im) (1:Mat) X = r :=
  actualSU_joint_normal_derivative_right_inverse j Y hY r

theorem raw_actual_su_normal_kernel (X : Mat) :
    (fderiv ℝ (fun A : Mat => (1/2:ℝ) • (Aᴴ*A-1)) (1:Mat) X = 0 ∧
      fderiv ℝ (fun A : Mat => (Matrix.det A).im) (1:Mat) X = 0) ↔
      Xᴴ = -X ∧ X.trace = 0 :=
  actualSU_joint_normal_derivative_kernel X

#print axioms raw_actual_complex_det_identity
#print axioms raw_actual_real_det_identity
#print axioms raw_actual_real_imaginary_det_identity
#print axioms raw_actual_det_smooth_real
#print axioms raw_actual_su_positive_normal_slice
#print axioms raw_actual_su_normal_joint_split
#print axioms raw_actual_su_normal_kernel

end
end CannasRaw.Ch26ActualSUDeterminant
