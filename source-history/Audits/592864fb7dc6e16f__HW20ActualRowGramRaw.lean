import CannasHarness.HW20ActualRowGram

/-! The printed row level: the actual derivative onto all Hermitian matrices,
and literal right inverse by half-left-multiplication on the chosen row frame. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise
open CannasHarness.Smooth.HW20ActualRowGram

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

local instance : NormedAddCommGroup (selfAdjoint (Matrix ι ι ℂ)) :=
  (selfAdjoint.submodule ℝ (Matrix ι ι ℂ)).normedAddCommGroup

local instance : NormedSpace ℝ (selfAdjoint (Matrix ι ι ℂ)) :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ (Matrix ι ι ℂ)))

theorem actualHW20RowZeroRegular_RAW (A : Matrix ι κ ℂ)
    (hA : A * Aᴴ = (1 : Matrix ι ι ℂ)) :
    (∀ B : Matrix ι κ ℂ,
      ((fderiv ℝ actualRowGram A) B : Matrix ι ι ℂ) = A * Bᴴ + B * Aᴴ) ∧
    ∀ H : selfAdjoint (Matrix ι ι ℂ),
      (fderiv ℝ actualRowGram A) ((1 / 2 : ℝ) • ((H : Matrix ι ι ℂ) * A)) = H := by
  rw [(actualRowGram_hasFDerivAt A).fderiv]
  refine ⟨actualRowGramDerivative_coe A,?_⟩
  intro H
  rw [← actualRowGramRightSplit_apply]
  exact actualRowGramDerivative_rightInverse A hA H

#print axioms actualHW20RowZeroRegular_RAW
end
