import CannasHarness.HW20ActualRowActionSliceProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- An actual native diffeomorphism on open parameter windows, with
matrix multiplication literally using the stock U(k) inverse chart and
the original transverse slice. -/
theorem raw_HW20_actual_action_slice_product
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)})
    (d : ActualRowGaugeCoordinateChart A) :
    letI := actualRowLevelChartedSpace ι κ
    ∃ e : ActualRowActionSliceCoordinateChart A d,
      let F := actualRowActionSliceProduct A d e
      0 ∈ F.source ∧ F 0 = A ∧ A ∈ F.target ∧
      (∀ p ∈ F.source,
        (F p).val = ((actualUnitaryIdentityChart ι).symm p.2).val *
          (actualRowGaugeSliceParameter A d p.1).val) ∧
      ContMDiffOn 𝓘(ℝ,ActualRowHorizontal A × ActualRowFixedModel ι ι)
        𝓘(ℝ,ActualRowFixedModel ι κ) ∞ F F.source ∧
      ContMDiffOn 𝓘(ℝ,ActualRowFixedModel ι κ)
        𝓘(ℝ,ActualRowHorizontal A × ActualRowFixedModel ι ι) ∞ F.symm F.target := by
  letI := actualRowLevelChartedSpace ι κ
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨hs,h0,ht⟩ := actualRowActionSliceProduct_center A d e
  refine ⟨e,hs,h0,ht,?_,actualRowActionSliceProduct_smooth A d e,
    actualRowActionSliceProduct_inverse_smooth A d e⟩
  intro p hp
  rw [actualRowActionSliceProduct_apply A d e p hp]
  rfl

#print axioms raw_HW20_actual_action_slice_product
