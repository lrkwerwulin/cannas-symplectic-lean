import CannasHarness.HW20ActualRowSaturatedSlice

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- An original actual row-level open saturation meets each whole orbit
in precisely one horizontal parameter; actual translated chart images
cover it. No smooth structure on a quotient is posited. -/
theorem raw_HW20_actual_full_orbit_saturation
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)})
    (d : ActualRowGaugeCoordinateChart A) (e : ActualRowActionSliceCoordinateChart A d) :
    ∃ w : ActualRowSaturatedSliceWindow A d e,
      let W := actualRowSaturatedSliceNeighborhood A d e w
      IsOpen W ∧ A ∈ W ∧
      W = (⋃ g : Matrix.unitaryGroup ι ℂ, (actualRowSaturatedSliceTranslatedChart A d e w g).target) ∧
      ∀ B ∈ W, ∃! x : ActualRowHorizontal A, x ∈ w.horizontal ∧
        ∃ g : Matrix.unitaryGroup ι ℂ,
          actualUnitaryRowMultiply g (actualRowGaugeSliceParameter A d x) = B := by
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  exact ⟨w,actualRowSaturatedSliceNeighborhood_open A d e w,
    actualRowSaturatedSliceNeighborhood_center A d e w,
    actualRowSaturatedSliceTranslatedChart_cover A d e w,
    actualRowSaturatedSliceNeighborhood_unique A d e w⟩

#print axioms raw_HW20_actual_full_orbit_saturation
