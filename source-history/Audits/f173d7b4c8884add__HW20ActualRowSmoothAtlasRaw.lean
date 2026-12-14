import CannasHarness.HW20ActualRowAtlas

/-! Literal row matrices with their inherited subtype topology. The same
native atlas has fixed dimension found from Gram rank and a smooth inclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas

theorem actualHW20RowSmoothAtlas_RAW (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    let Z := {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}
    let M := Fin (actualRowModelDim ι κ) → ℝ
    (∀ z : Z, Module.finrank ℝ (ActualRowGramKernel z.val) = actualRowModelDim ι κ) ∧
    ∃ atlas : ChartedSpace M Z,
      letI := atlas
      IsManifold (𝓘(ℝ,M)) ∞ Z ∧
        ContMDiff (𝓘(ℝ,M)) (𝓘(ℝ,Matrix ι κ ℂ)) ∞ (Subtype.val : Z → Matrix ι κ ℂ) := by
  exact ⟨fun z ↦ actualRowKernel_finrank z.val z.property,actualRowLevelChartedSpace ι κ,
    actualRowLevel_isManifold ι κ,actualRowLevel_inclusion_smooth ι κ⟩

#print axioms actualHW20RowSmoothAtlas_RAW
