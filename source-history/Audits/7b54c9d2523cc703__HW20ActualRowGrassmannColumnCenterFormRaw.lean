import CannasHarness.HW20ActualRowGrassmannColumnCenterForm

/-! Independently unfold the same descended form applied to the actual
column chart's inverse derivative and test its exact sign and scale. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise Manifold BigOperators

namespace CannasHarness.Smooth.HW20ActualRowGrassmannColumnCenterFormRaw

open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas
open CannasHarness.Smooth.HW20ActualRowGrassmannColumnCenterForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "V" => Matrix Jidx ι ℂ
local notation "IW" => (𝓘(ℝ,W))
local notation "IV" => (𝓘(ℝ,V))
local instance oldCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

theorem literal_original_form_column_center (s : ActualRowColumnAtlasSpec ι κ) (U V' : V) :
    let D : V →L[ℝ] W := mfderiv IV IW ((actualRowColumnGraphChart s).symm : V → Q) (0 : V)
    actualRowQuotientPointwiseTwoForm (actualRowOrbitProject s.center) ![D U,D V'] =
      -(Matrix.trace (V' * Uᴴ)).im := by
  simpa only [actualRowColumnFormInChart,actualRowColumnGraphChart_inverse_zero,nativeRowTwoForm_comp_eval,
    actualRectangularStandardForm_trace] using actualRowColumnFormInChart_center s U V'

theorem literal_original_form_column_phase (s : ActualRowColumnAtlasSpec ι κ) (U : V) :
    let D : V →L[ℝ] W := mfderiv IV IW ((actualRowColumnGraphChart s).symm : V → Q) (0 : V)
    actualRowQuotientPointwiseTwoForm (actualRowOrbitProject s.center) ![D U,D (Complex.I • U)] =
      -(∑ i : ι, ∑ j : Jidx, Complex.normSq (U j i)) := by
  simpa only [actualRowColumnFormInChart,actualRowColumnGraphChart_inverse_zero,nativeRowTwoForm_comp_eval]
    using actualRowColumnFormInChart_center_self_phase s U

#print axioms literal_original_form_column_center
#print axioms literal_original_form_column_phase
end CannasHarness.Smooth.HW20ActualRowGrassmannColumnCenterFormRaw
