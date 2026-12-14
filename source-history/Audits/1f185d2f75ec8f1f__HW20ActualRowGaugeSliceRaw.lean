import CannasHarness.HW20ActualRowGaugeSlice

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- A neighborhood of the actual rectangular row level admits the
literal Hermitian cross-Gram slice with an open horizontal parameter. -/
theorem raw_HW20_actual_row_gauge_slice
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)}) :
    ∃ d : ActualRowGaugeCoordinateChart A,
      0 ∈ actualRowGaugeSliceDomain A d ∧ IsOpen (actualRowGaugeSliceDomain A d) ∧
      ContDiffOn ℝ ∞ (fun x ↦ (actualRowGaugeSliceParameter A d x).val)
        (actualRowGaugeSliceDomain A d) ∧
      ∀ B : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)},
        (∃ x ∈ actualRowGaugeSliceDomain A d, actualRowGaugeSliceParameter A d x = B) ↔
          B ∈ (actualRowGaugeChart A d).source ∧ (B.val * A.valᴴ)ᴴ = B.val * A.valᴴ := by
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  exact ⟨d,actualRowGaugeSliceDomain_zero A d,actualRowGaugeSliceDomain_open A d,
    actualRowGaugeSliceParameter_smooth A d,actualRowGaugeSliceParameter_range A d⟩

#print axioms raw_HW20_actual_row_gauge_slice
