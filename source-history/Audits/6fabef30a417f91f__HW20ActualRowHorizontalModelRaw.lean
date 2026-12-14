import CannasHarness.HW20ActualRowHorizontalModel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix Matrix.Norms.Elementwise

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The original actual frame admits an honest orthonormal complement
matrix and the intrinsic native horizontal has exactly its coordinate
model, in terms of the actual inclusion of row tangent vectors. -/
theorem raw_HW20_actual_horizontal_matrix_model [DecidableEq κ]
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)}) :
    ∃ J : Matrix κ (Fin (Fintype.card κ - Fintype.card ι)) ℂ,
      A.val * J = 0 ∧ Jᴴ * J = 1 ∧ J * Jᴴ + A.valᴴ * A.val = 1 ∧
      ∃ E : ActualRowHorizontal A ≃L[ℝ] Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ,
        (∀ v, E v = actualRowInclusionDifferential A v.val * J) ∧
        ∀ C, actualRowInclusionDifferential A (E.symm C).val = C * Jᴴ :=
  ⟨actualRowComplementColumns A,actualRowComplementColumns_annihilated A,
    actualRowComplementColumns_isometric A,actualRowComplementColumns_resolution A,
    actualNativeRowHorizontalEquiv A,actualNativeRowHorizontalEquiv_apply A,
    actualNativeRowHorizontalEquiv_symm_matrix A⟩

theorem raw_HW20_actual_horizontal_matrix_complex_rank
    (A : {B : Matrix ι κ ℂ // B * Bᴴ = (1 : Matrix ι ι ℂ)}) :
    Module.finrank ℂ (ActualRowHorizontalComplex A) =
      Fintype.card ι * (Fintype.card κ - Fintype.card ι) := actualRowHorizontalComplex_finrank A

#print axioms raw_HW20_actual_horizontal_matrix_model
#print axioms raw_HW20_actual_horizontal_matrix_complex_rank
