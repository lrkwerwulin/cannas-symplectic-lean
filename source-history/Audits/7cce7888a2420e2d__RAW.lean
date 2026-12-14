import CannasHarness.Chapter26AlgebraicCESquare
import CannasHarness.Chapter26AlgebraicCEOriginalIndices

/-! Independent original-scope statement: arbitrary real Lie algebra, actual scalar
alternating multilinear maps, and the author's full signed strict-pair formula. -/

open Finset
open scoped BigOperators

namespace CannasHarness.Chapter26AlgebraicCERaw

theorem raw_arbitrary_real_lie_algebra_book_exercise (𝔤 : Type*) [LieRing 𝔤]
    [LieAlgebra ℝ 𝔤] :
    ∃ D : (k : ℕ) → (𝔤 [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] (𝔤 [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ),
      (∀ c : 𝔤 [⋀^Fin 0]→ₗ[ℝ] ℝ, D 0 c = 0) ∧
      (∀ (n : ℕ) (c : 𝔤 [⋀^Fin (n + 1)]→ₗ[ℝ] ℝ) (X : Fin (n + 2) → 𝔤),
        D (n + 1) c X = ∑ i : Fin (n + 2), ∑ j ∈ Ioi i,
          if hj : j ≠ 0 then
            (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
              c (Fin.cons ⁅X i, X j⁆ ((j.pred hj).removeNth (i.removeNth X)))
          else 0) ∧
      (∀ (k : ℕ) (c : 𝔤 [⋀^Fin k]→ₗ[ℝ] ℝ), D (k + 1) (D k c) = 0) := by
  exact ⟨Chapter26AlgebraicCE.delta, Chapter26AlgebraicCE.delta_zero,
    Chapter26AlgebraicCE.delta_succ_apply_original_indices,
    Chapter26AlgebraicCE.original_delta_square⟩

end CannasHarness.Chapter26AlgebraicCERaw

#print axioms CannasHarness.Chapter26AlgebraicCERaw.raw_arbitrary_real_lie_algebra_book_exercise
