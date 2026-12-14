import CannasHarness.Chapter21ActualRealMatrixAdjoint

/- Literal real GL units, ambient chart and actual matrix commutator. -/
set_option autoImplicit false
set_option warningAsError true

open Set Topology NormedSpace
open scoped Matrix Matrix.Norms.Operator

namespace CannasHarness.RAW.Chapter21ActualRealMatrixAdjoint

open CannasHarness.Chapter21ActualRealMatrixAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ

theorem raw_actual_real_gl_open_matrix_chart_and_adjoint_derivative (g : G) (Y : M) :
    IsOpenEmbedding ((↑) : G → M) ∧
    fderivWithin ℝ (fun A : M => (g : M) * A * (↑(g⁻¹) : M))
      (Set.range ((↑) : G → M)) (1 : M) Y = (g : M) * Y * (↑(g⁻¹) : M) := by
  refine ⟨gl_matrix_open_embedding,?_⟩
  exact congrArg (fun A : M →L[ℝ] M => A Y) (glConjugation_fderivWithin_chart g)

theorem raw_book_real_matrix_exponential_adjoint_derivative (X Y : M) :
    ∃ E : ℝ → G, (∀ t : ℝ, (E t : M) = exp (t • X)) ∧ E 0 = 1 ∧
      (∀ s t : ℝ, E (s+t) = E s * E t) ∧
      HasDerivAt (fun t : ℝ => (E t : M) * Y * (↑((E t)⁻¹) : M)) (X * Y - Y * X) 0 :=
  ⟨glExp X,fun _ => rfl,glExp_zero X,glExp_add X,
    original_ch21_matrix_group_adjoint_commutator X Y⟩

#print axioms raw_actual_real_gl_open_matrix_chart_and_adjoint_derivative
#print axioms raw_book_real_matrix_exponential_adjoint_derivative

end CannasHarness.RAW.Chapter21ActualRealMatrixAdjoint
