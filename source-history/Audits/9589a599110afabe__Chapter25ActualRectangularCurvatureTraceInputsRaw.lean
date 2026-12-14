import CannasHarness.Chapter25ActualRectangularCurvatureTraceInputs

/-! Literal scalar sign and unchanged actual quotient derivative,
independently of any connection/exterior derivative dependency. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise

namespace CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceInputsRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceInputs

theorem literal_normalization_no_sign_change {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H K : Matrix ι κ ℂ) :
    Matrix.trace (K * Hᴴ - H * Kᴴ) / (2 * Complex.I) =
      ((Matrix.trace (K * Hᴴ)).im : ℂ) :=
  actualRectangularTrace_exterior_div_twoI H K

theorem literal_projection_differential {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ActualRowZero ι κ) (v : ActualRowFixedModel ι κ) :
    actualRowQuotientDifferential A (actualRowHorizontalProjection A v).val =
      actualRowQuotientDifferential A v :=
  actualRectangularHorizontal_preserves_quotientDifferential A v

#print axioms literal_normalization_no_sign_change
#print axioms literal_projection_differential
end CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceInputsRaw
