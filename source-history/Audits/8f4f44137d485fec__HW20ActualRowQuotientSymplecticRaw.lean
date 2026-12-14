import CannasHarness.HW20ActualRowQuotientSymplectic

/-! Original signed chart coefficient and actual within-chart exterior
derivative on the same native stock quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set ContinuousAlternatingMap
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Audit.HW20ActualRowQuotientSymplectic

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates
open CannasHarness.Smooth.HW20ActualRowQuotientSymplectic

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "E" => Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

theorem raw_HW20_actual_form_coefficient_trace
    {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
    {e : ActualRowActionSliceCoordinateChart A d}
    (w : ActualRowSaturatedSliceWindow A d e) (x u v : E)
    (hx : x ∈ (actualRowQuotientFixedChart w).target) :
    let D := fderiv ℝ (actualRowQuotientCoordinateMatrix w) x
    actualRowQuotientFormInChart (actualRowQuotientFixedChart w) x ![u,v] =
      (Matrix.trace (D v * (D u)ᴴ)).im := by
  rw [actualRowQuotientFormInChart_eq w x hx]
  rw [CannasHarness.Smooth.HW20ActualRowRestrictedInvariant.nativeRowTwoForm_comp_eval,
    actualRectangularStandardForm_trace]

theorem raw_HW20_actual_native_exterior_zero (C : OpenPartialHomeomorph Q E)
    (hC : C ∈ atlas E Q) (x : E) (hx : x ∈ C.target) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (actualRowQuotientFormInChart C) C.target x) = 0 :=
  actualRowQuotientForm_nativeAtlas_exterior_zero C hC x hx

#print axioms raw_HW20_actual_form_coefficient_trace
#print axioms raw_HW20_actual_native_exterior_zero
end CannasHarness.Audit.HW20ActualRowQuotientSymplectic
