import CannasHarness.HW20ActualRowQuotientOrbitKernel
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Two independent exact inputs for the original §25.2 rectangular
curvature normalization: the literal matrix trace sign and unchanged
quotient derivative on the actual horizontal representative. This
module does not import or assume the new exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceInputs

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowQuotientOrbitKernel

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "R" => Matrix ι κ ℂ

/-- The exact scalar (1/2i) trace on an actual signed exterior matrix,
with its positive imaginary part in the original rectangular convention. -/
theorem actualRectangularTrace_exterior_div_twoI (H K : R) :
    Matrix.trace (K * Hᴴ - H * Kᴴ) / (2 * Complex.I) =
      ((Matrix.trace (K * Hᴴ)).im : ℂ) := by
  have hAdj : H * Kᴴ = (K * Hᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [hAdj,Matrix.trace_sub,Matrix.trace_conjTranspose]
  let a := Matrix.trace (K * Hᴴ)
  change (a - star a) / (2 * Complex.I) = (a.im : ℂ)
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply (div_eq_iff hI).2
  apply Complex.ext <;>
    simp only [Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] <;> ring

/-- The same exact normalization as a real functional on square
matrices, useful without introducing a global curvature class. -/
theorem actualRectangularTrace_exterior_half_im (H K : R) :
    (Matrix.trace (K * Hᴴ - H * Kᴴ)).im / 2 = (Matrix.trace (K * Hᴴ)).im := by
  have hAdj : H * Kᴴ = (K * Hᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  rw [hAdj,Matrix.trace_sub,Matrix.trace_conjTranspose,Complex.sub_im,Complex.star_def,Complex.conj_im]
  ring

variable [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ

/-- The existing projection removes exactly an orbit direction, hence
does not change the true differential of the same quotient projection. -/
theorem actualRectangularHorizontal_preserves_quotientDifferential (A : Z) (v : M) :
    actualRowQuotientDifferential A (actualRowHorizontalProjection A v).val =
      actualRowQuotientDifferential A v := by
  have hv :
      actualUnitaryOrbitDerivative A (actualRowOrbitRetraction A v) ∈
        (actualRowQuotientDifferential A).ker := by
    rw [actualRowQuotientDifferential_ker]
    exact ⟨actualRowOrbitRetraction A v,rfl⟩
  have hz : actualRowQuotientDifferential A (actualUnitaryOrbitDerivative A
      (actualRowOrbitRetraction A v)) = 0 := hv
  rw [actualRowHorizontalProjection_val,map_sub,hz,sub_zero]

#print axioms actualRectangularTrace_exterior_div_twoI
#print axioms actualRectangularTrace_exterior_half_im
#print axioms actualRectangularHorizontal_preserves_quotientDifferential
end CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceInputs
