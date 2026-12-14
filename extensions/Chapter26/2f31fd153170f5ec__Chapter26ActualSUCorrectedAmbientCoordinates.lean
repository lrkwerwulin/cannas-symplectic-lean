import CannasHarness.Chapter26ActualSUDeterminantNormalSlice
import CannasHarness.Chapter26ActualSpecialUnitaryAlgebra

/-! Corrected ambient coordinates for the actual determinant-one
unitary matrices. The map keeps the tangential part of A-I and
inserts the *nonlinear*, normalized Hermitian and determinant defects
into the already verified complementary real directions. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Matrix Set
open scoped Matrix Matrix.Norms.Operator ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.specialUnitaryGroup n ℂ

def suImagTraceCLM : Mat →L[ℝ] ℝ :=
  Complex.imCLM.comp (complexMatrixTraceCLM.restrictScalars ℝ)

omit [DecidableEq n] in
@[simp] theorem suImagTraceCLM_apply (A : Mat) : suImagTraceCLM A = A.trace.im := by
  change (complexMatrixTraceCLM A).im = A.trace.im
  rw [complexMatrixTraceCLM_apply]

theorem suLinearNormals_right_inverse (j : n) (Y : Mat) (hY : Yᴴ = Y) (r : ℝ) :
    suHermitianNormalCLM (Y + r • suImaginaryDiagonal j) = Y ∧
      suImagTraceCLM (Y + r • suImaginaryDiagonal j) = r := by
  have h := actualSU_joint_normal_derivative_right_inverse j Y hY r
  dsimp only at h
  rw [actualSU_hermitian_defect_hasFDerivAt_one.fderiv,
    actualComplexDet_im_hasRealFDerivAt_one.fderiv] at h
  exact h

theorem suModel_mem_iff_linear_normals (A : Mat) :
    A ∈ suSubmodule n ↔ suHermitianNormalCLM A = 0 ∧ suImagTraceCLM A = 0 := by
  have h := actualSU_joint_normal_derivative_kernel A
  rw [actualSU_hermitian_defect_hasFDerivAt_one.fderiv,
    actualComplexDet_im_hasRealFDerivAt_one.fderiv] at h
  exact h.symm

omit [Fintype n] [DecidableEq n] in
theorem suHermitianNormal_selfAdjoint (A : Mat) :
    (suHermitianNormalCLM A)ᴴ = suHermitianNormalCLM A := by
  change ((1/2:ℝ) • (Aᴴ+A))ᴴ = (1/2:ℝ) • (Aᴴ + A)
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm A Aᴴ]

def suTangentProjectionCLM (j : n) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.id ℝ Mat -
    (suHermitianNormalCLM + suImagTraceCLM.smulRight (suImaginaryDiagonal j))

theorem suTangentProjection_mem (j : n) (X : Mat) :
    suTangentProjectionCLM j X ∈ suSubmodule n := by
  rw [suModel_mem_iff_linear_normals]
  have hr := suLinearNormals_right_inverse j (suHermitianNormalCLM X)
    (suHermitianNormal_selfAdjoint X) (suImagTraceCLM X)
  change suHermitianNormalCLM (X - (suHermitianNormalCLM X + suImagTraceCLM X • suImaginaryDiagonal j)) = 0 ∧
    suImagTraceCLM (X - (suHermitianNormalCLM X + suImagTraceCLM X • suImaginaryDiagonal j)) = 0
  rw [map_sub, map_sub, hr.1, hr.2, sub_self, sub_self]
  exact ⟨rfl,rfl⟩

theorem suTangentProjection_fixes_model (j : n) {X : Mat} (hX : X ∈ suSubmodule n) :
    suTangentProjectionCLM j X = X := by
  rcases (suModel_mem_iff_linear_normals X).mp hX with ⟨hH,hI⟩
  change X - (suHermitianNormalCLM X + suImagTraceCLM X • suImaginaryDiagonal j) = X
  rw [hH,hI,zero_smul,add_zero,sub_zero]

def suTangentModelProjectionCLM (j : n) : Mat →L[ℝ] ActualSU n :=
  (suTangentProjectionCLM j).codRestrict (suSubmodule n) (suTangentProjection_mem j)

@[simp] theorem suTangentModelProjection_value (j : n) (A : Mat) :
    (suTangentModelProjectionCLM j A).val = suTangentProjectionCLM j A := rfl

def suHermitianDefect (A : Mat) : Mat := (1/2:ℝ) • (Aᴴ*A-1)

theorem suHermitianDefect_selfAdjoint (A : Mat) : (suHermitianDefect A)ᴴ = suHermitianDefect A := by
  unfold suHermitianDefect
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one]

def suCorrectedPhi (j : n) (A : Mat) : Mat :=
  suTangentProjectionCLM j (A-1) + (suHermitianDefect A + A.det.im • suImaginaryDiagonal j)

@[simp] theorem suCorrectedPhi_one (j : n) : suCorrectedPhi j (1:Mat) = 0 := by
  simp [suCorrectedPhi,suHermitianDefect]

theorem suCorrectedPhi_mem_iff (j : n) (A : Mat) (hpos : 0 < A.det.re) :
    suCorrectedPhi j A ∈ suSubmodule n ↔ A ∈ G := by
  rw [suModel_mem_iff_linear_normals, actualSU_mem_iff_normal_zero_positive A hpos]
  have hp := (suModel_mem_iff_linear_normals _).mp (suTangentProjection_mem j (A-1))
  have hr := suLinearNormals_right_inverse j (suHermitianDefect A)
    (suHermitianDefect_selfAdjoint A) A.det.im
  have hH : suHermitianNormalCLM (suCorrectedPhi j A) = suHermitianDefect A :=
    (map_add suHermitianNormalCLM _ _).trans (by rw [hp.1,hr.1,zero_add])
  have hI : suImagTraceCLM (suCorrectedPhi j A) = A.det.im :=
    (map_add suImagTraceCLM _ _).trans (by rw [hp.2,hr.2,zero_add])
  rw [hH,hI]
  have hz : suHermitianDefect A = 0 ↔ Aᴴ * A = 1 := by
    unfold suHermitianDefect
    exact (smul_eq_zero_iff_right (by norm_num : (1/2:ℝ) ≠ 0)).trans sub_eq_zero
  exact and_congr_left' hz

theorem suCorrectedPhi_contDiff (j : n) : ContDiff ℝ ∞ (suCorrectedPhi j) := by
  have hA : ContDiff ℝ ∞ (fun A : Mat => Aᴴ) := by
    change ContDiff ℝ ∞ (suRealAdjointCLM (n:=n))
    exact (suRealAdjointCLM (n:=n)).contDiff
  have hH : ContDiff ℝ ∞ (suHermitianDefect (n:=n)) :=
    ((hA.mul contDiff_id).sub contDiff_const).const_smul (1/2:ℝ)
  have hd : ContDiff ℝ ∞ (fun A : Mat => A.det.im) :=
    Complex.imCLM.contDiff.comp actualComplexDet_contDiff_real
  exact ((suTangentProjectionCLM j).contDiff.comp (contDiff_id.sub contDiff_const)).add
    (hH.add (hd.smul contDiff_const))

theorem suCorrectedPhi_hasFDerivAt_one (j : n) :
    HasFDerivAt (suCorrectedPhi j) (ContinuousLinearMap.id ℝ Mat) (1:Mat) := by
  have ht : HasFDerivAt (fun A : Mat => suTangentProjectionCLM j (A-1))
      (suTangentProjectionCLM j) (1:Mat) := by
    have hlin : HasFDerivAt (fun A : Mat => A-1) (ContinuousLinearMap.id ℝ Mat) (1:Mat) :=
      (ContinuousLinearMap.id ℝ Mat).hasFDerivAt.sub_const (1:Mat)
    exact ((suTangentProjectionCLM j).hasFDerivAt.comp (1:Mat) hlin).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  have hx : HasFDerivAt (fun A : Mat => A.det.im) suImagTraceCLM (1:Mat) :=
    actualComplexDet_im_hasRealFDerivAt_one
  have hn := hx.smul_const (suImaginaryDiagonal j)
  refine (ht.add (actualSU_hermitian_defect_hasFDerivAt_one.add hn)).congr_fderiv ?_
  change suTangentProjectionCLM j +
    (suHermitianNormalCLM + suImagTraceCLM.smulRight (suImaginaryDiagonal j)) =
    ContinuousLinearMap.id ℝ Mat
  exact sub_add_cancel _ _

#print axioms suModel_mem_iff_linear_normals
#print axioms suTangentProjection_mem
#print axioms suCorrectedPhi_mem_iff
#print axioms suCorrectedPhi_contDiff
#print axioms suCorrectedPhi_hasFDerivAt_one

end
end CannasHarness.Smooth.Ch26SpecialUnitary
