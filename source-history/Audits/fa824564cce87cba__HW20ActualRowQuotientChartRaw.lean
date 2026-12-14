import CannasHarness.HW20ActualRowQuotientTransition

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientTransition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ

theorem raw_HW20_actual_original_quotient_chart
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)})
    (d : ActualRowGaugeCoordinateChart A) (e : ActualRowActionSliceCoordinateChart A d)
    (w : ActualRowSaturatedSliceWindow A d e) :
    IsOpen (actualRowOrbitNeighborhood w) ∧
      ∃ h : ↥w.horizontal ≃ₜ ↥(actualRowOrbitNeighborhood w),
        ∀ x : ↥w.horizontal,
          (h x).val = actualRowOrbitProject (actualRowGaugeSliceParameter A d x.val) :=
  ⟨actualRowOrbitNeighborhood_open w,actualRowOrbitNeighborhoodHomeomorph w,
    actualRowOrbitNeighborhoodHomeomorph_apply w⟩

theorem raw_HW20_actual_quotient_overlap_smooth
    {A B : ActualRowZero ι κ} {dA : ActualRowGaugeCoordinateChart A} {dB : ActualRowGaugeCoordinateChart B}
    {eA : ActualRowActionSliceCoordinateChart A dA} {eB : ActualRowActionSliceCoordinateChart B dB}
    (a : ActualRowSaturatedSliceWindow A dA eA) (b : ActualRowSaturatedSliceWindow B dB eB) :
    ContDiffOn ℝ ∞ (fun x ↦ actualRowSaturationReadout b (actualRowGaugeSliceParameter A dA x))
      (a.horizontal ∩ (actualRowOrbitProject ∘ actualRowGaugeSliceParameter A dA) ⁻¹'
        actualRowOrbitNeighborhood b) := by
  rw [← actualRowQuotientTransitionDomain_quotient a b]
  exact actualRowQuotientTransition_smooth a b

#print axioms raw_HW20_actual_original_quotient_chart
#print axioms raw_HW20_actual_quotient_overlap_smooth
