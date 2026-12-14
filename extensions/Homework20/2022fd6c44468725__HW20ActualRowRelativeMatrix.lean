import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! The actual relative matrix product B Cᴴ appearing in the complete
HW20(1) row trivialization, with its true real Fréchet derivative in
both matrix variables. Conjugate transpose is used over ℝ, not ℂ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.HW20ActualRowRelativeMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ

private def relativeRight (B : R) : R →L[ℝ] S :=
  (show R →ₗ[ℝ] S from
    { toFun := fun C ↦ B * Cᴴ
      map_add' := by
        intro C D
        rw [Matrix.conjTranspose_add,Matrix.mul_add]
      map_smul' := by
        intro a C
        change B * (a • C)ᴴ = a • (B * Cᴴ)
        rw [Matrix.conjTranspose_smul,star_trivial,Matrix.mul_smul] }).toContinuousLinearMap

variable (ι κ) in
/-- The genuine product, bundled as a native continuous ℝ-bilinear map. -/
def actualRowRelativeMatrixBilinear : R →L[ℝ] R →L[ℝ] S :=
  (show R →ₗ[ℝ] R →L[ℝ] S from
    { toFun := relativeRight
      map_add' := by
        intro B C
        apply ContinuousLinearMap.ext
        intro D
        change (B+C) * Dᴴ = B * Dᴴ + C * Dᴴ
        exact Matrix.add_mul B C Dᴴ
      map_smul' := by
        intro a B
        apply ContinuousLinearMap.ext
        intro D
        change (a • B) * Dᴴ = a • (B * Dᴴ)
        exact Matrix.smul_mul a B Dᴴ }).toContinuousLinearMap

theorem actualRowRelativeMatrixBilinear_apply (B C : R) :
    actualRowRelativeMatrixBilinear ι κ B C = B * Cᴴ := rfl

theorem actualRowRelativeMatrix_isBoundedBilinear :
    IsBoundedBilinearMap ℝ (fun p : R × R ↦ p.1 * p.2ᴴ) :=
  (actualRowRelativeMatrixBilinear ι κ).isBoundedBilinearMap

theorem actualRowRelativeMatrix_smooth :
    ContDiff ℝ ∞ (fun p : R × R ↦ p.1 * p.2ᴴ) :=
  (actualRowRelativeMatrix_isBoundedBilinear (ι := ι) (κ := κ)).contDiff

/-- Actual real derivative in arbitrary ambient directions at arbitrary
matrices, with no requirement that either input already be unitary. -/
theorem actualRowRelativeMatrix_fderiv_apply (B C H K : R) :
    fderiv ℝ (fun p : R × R ↦ p.1 * p.2ᴴ) (B,C) (H,K) =
      H * Cᴴ + B * Kᴴ := by
  rw [(actualRowRelativeMatrix_isBoundedBilinear (ι := ι) (κ := κ)).fderiv,
    IsBoundedBilinearMap.deriv_apply,add_comm]

#print axioms actualRowRelativeMatrixBilinear_apply
#print axioms actualRowRelativeMatrix_smooth
#print axioms actualRowRelativeMatrix_fderiv_apply
end CannasHarness.Smooth.HW20ActualRowRelativeMatrix
