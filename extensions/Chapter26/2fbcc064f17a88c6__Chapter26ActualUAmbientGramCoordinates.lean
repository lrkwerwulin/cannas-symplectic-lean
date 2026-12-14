import CannasHarness.Chapter26ActualSUDeterminantNormalSlice
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Corrected real ambient Gram coordinates for the actual full unitary
group. Unlike the determinant-one slice there is no imaginary trace
condition or determinant-positive cut, so the skew model has its true
scalar direction. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Matrix Ch26SpecialUnitary
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev uSkewModel (n : Type*) : Submodule ℝ (Matrix n n ℂ) :=
  skewAdjoint.submodule ℝ (Matrix n n ℂ)

abbrev URealSkew (n : Type*) := ↥(uSkewModel n)

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n

omit [Fintype n] [DecidableEq n] in
theorem uHermitianNormal_selfAdjoint (A : Mat) :
    (suHermitianNormalCLM A)ᴴ = suHermitianNormalCLM A := by
  change ((1/2:ℝ) • (Aᴴ+A))ᴴ = (1/2:ℝ) • (Aᴴ + A)
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_add,
    Matrix.conjTranspose_conjTranspose, add_comm A Aᴴ]

omit [Fintype n] [DecidableEq n] in
theorem uHermitianNormal_fixes {Y : Mat} (hY : Yᴴ = Y) :
    suHermitianNormalCLM Y = Y := by
  change (1/2:ℝ) • (Yᴴ+Y) = Y
  rw [hY,← two_smul ℝ Y,smul_smul]
  norm_num

omit [Fintype n] [DecidableEq n] in
theorem uSkewModel_mem_iff_normal (A : Mat) :
    A ∈ uSkewModel n ↔ suHermitianNormalCLM A = 0 := by
  change Aᴴ = -A ↔ (1/2:ℝ) • (Aᴴ+A) = 0
  rw [smul_eq_zero_iff_right (by norm_num : (1/2:ℝ) ≠ 0)]
  exact eq_neg_iff_add_eq_zero

def uSkewProjectionAmbient : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.id ℝ Mat - suHermitianNormalCLM

omit [Fintype n] [DecidableEq n] in
theorem uSkewProjectionAmbient_mem (A : Mat) : uSkewProjectionAmbient A ∈ uSkewModel n := by
  rw [uSkewModel_mem_iff_normal]
  change suHermitianNormalCLM (A - suHermitianNormalCLM A) = 0
  rw [map_sub,uHermitianNormal_fixes (uHermitianNormal_selfAdjoint A),sub_self]

omit [Fintype n] [DecidableEq n] in
theorem uSkewProjectionAmbient_fixes {A : Mat} (hA : A ∈ uSkewModel n) :
    uSkewProjectionAmbient A = A := by
  change A - suHermitianNormalCLM A = A
  rw [(uSkewModel_mem_iff_normal A).mp hA,sub_zero]

def uSkewProjection : Mat →L[ℝ] K :=
  uSkewProjectionAmbient.codRestrict (uSkewModel n) uSkewProjectionAmbient_mem

def uGramDefect (A : Mat) : Mat := (1/2:ℝ) • (Aᴴ*A-1)

theorem uGramDefect_selfAdjoint (A : Mat) : (uGramDefect A)ᴴ = uGramDefect A := by
  unfold uGramDefect
  rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_one]

def uNormalPhi (A : Mat) : Mat := uSkewProjectionAmbient (A-1) + uGramDefect A

@[simp] theorem uNormalPhi_one : uNormalPhi (1:Mat) = 0 := by
  simp [uNormalPhi,uGramDefect]

/-- The zero-normal condition is equivalent to membership in the
actual unitary subgroup, for every complex square matrix. -/
theorem uNormalPhi_mem_iff (A : Mat) : uNormalPhi A ∈ uSkewModel n ↔ A ∈ G := by
  rw [uSkewModel_mem_iff_normal,Matrix.mem_unitaryGroup_iff']
  have ht := (uSkewModel_mem_iff_normal _).mp (uSkewProjectionAmbient_mem (A-1))
  change suHermitianNormalCLM (uSkewProjectionAmbient (A-1) + uGramDefect A) = 0 ↔ Aᴴ*A=1
  rw [map_add,ht,zero_add,uHermitianNormal_fixes (uGramDefect_selfAdjoint A)]
  unfold uGramDefect
  exact (smul_eq_zero_iff_right (by norm_num : (1/2:ℝ) ≠ 0)).trans sub_eq_zero

theorem uNormalPhi_contDiff : ContDiff ℝ ∞ (uNormalPhi (n:=n)) := by
  have hA : ContDiff ℝ ∞ (fun A : Mat => Aᴴ) := (suRealAdjointCLM (n:=n)).contDiff
  have hH : ContDiff ℝ ∞ (uGramDefect (n:=n)) :=
    ((hA.mul contDiff_id).sub contDiff_const).const_smul (1/2:ℝ)
  exact (uSkewProjectionAmbient.contDiff.comp (contDiff_id.sub contDiff_const)).add hH

theorem uNormalPhi_hasFDerivAt_one :
    HasFDerivAt (uNormalPhi (n:=n)) (ContinuousLinearMap.id ℝ Mat) (1:Mat) := by
  have ht : HasFDerivAt (fun A : Mat => uSkewProjectionAmbient (A-1))
      uSkewProjectionAmbient (1:Mat) := by
    have hlin : HasFDerivAt (fun A : Mat => A-1) (ContinuousLinearMap.id ℝ Mat) (1:Mat) :=
      (ContinuousLinearMap.id ℝ Mat).hasFDerivAt.sub_const (1:Mat)
    exact (uSkewProjectionAmbient.hasFDerivAt.comp (1:Mat) hlin).congr_fderiv
      (ContinuousLinearMap.comp_id _)
  refine (ht.add actualSU_hermitian_defect_hasFDerivAt_one).congr_fderiv ?_
  exact sub_add_cancel _ _

#print axioms uNormalPhi_mem_iff
#print axioms uNormalPhi_contDiff
#print axioms uNormalPhi_hasFDerivAt_one

end
end CannasHarness.Smooth.Ch26FullUnitary
