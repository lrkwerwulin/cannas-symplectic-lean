import CannasHarness.HW20ActualUnitaryRows

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowInitial
open CannasHarness.Smooth.HW20ActualUnitaryRows

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The tested source is literally stock U(k) and the literal AAᴴ=1 matrix
subtype. The jointly smooth map is characterized by actual left product. -/
theorem raw_HW20_joint_smooth_unitary_matrix_product :
    letI := actualUnitaryGramChartedSpace ι
    letI := actualRowLevelChartedSpace ι κ
    ∃ a : (Matrix.unitaryGroup ι ℂ) ×
        {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)} →
        {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)},
      (∀ q, (a q).val = q.1.val * q.2.val) ∧
      ContMDiff ((𝓘(ℝ,ActualRowFixedModel ι ι)).prod (𝓘(ℝ,ActualRowFixedModel ι κ)))
        (𝓘(ℝ,ActualRowFixedModel ι κ)) ∞ a := by
  letI := actualUnitaryGramChartedSpace ι
  letI := actualRowLevelChartedSpace ι κ
  exact ⟨fun p ↦ actualUnitaryRowMultiply p.1 p.2,
    fun p ↦ actualUnitaryRowMultiply_val p.1 p.2,actualUnitaryRowMultiply_smooth⟩

#print axioms raw_HW20_joint_smooth_unitary_matrix_product
