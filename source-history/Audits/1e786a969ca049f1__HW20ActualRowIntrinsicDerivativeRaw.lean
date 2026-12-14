import CannasHarness.HW20ActualRowIntrinsic

/-! Native mfderiv of the literal matrix inclusion from the original row
level: injective, and its entire image is the printed Gram tangent equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise Manifold

open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic

theorem actualHW20RowIntrinsicDerivative_RAW (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι]
    (z : {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}) :
    let Z := {A : Matrix ι κ ℂ // A * Aᴴ = (1 : Matrix ι ι ℂ)}
    let M := Fin (actualRowModelDim ι κ) → ℝ
    letI := actualRowLevelChartedSpace ι κ
    let D : M →L[ℝ] Matrix ι κ ℂ :=
      mfderiv (𝓘(ℝ,M)) (𝓘(ℝ,Matrix ι κ ℂ)) (Subtype.val : Z → Matrix ι κ ℂ) z
    Injective D ∧ ∀ X : Matrix ι κ ℂ, (∃ u : M, D u = X) ↔ z.val * Xᴴ + X * z.valᴴ = 0 :=
  ⟨actualRowInclusionDifferential_injective z,actualRowInclusionDifferential_range_iff z⟩

#print axioms actualHW20RowIntrinsicDerivative_RAW
