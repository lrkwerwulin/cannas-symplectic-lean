import CannasHarness.Chapter26ActualSO2NotPerfect
import CannasHarness.Chapter26ActualSO2RotationGenerator
import CannasHarness.Chapter26ActualOrthogonalMatrixRadical

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch26Orthogonal.Raw

attribute [local instance] actualSO2Atlas
local notation "ID" => 𝓘(ℝ,SO2Model)
local notation "TG" => GroupLieAlgebra ID (Matrix.specialOrthogonalGroup (Fin 2) ℝ)

theorem raw_author_orthogonal_counterexample :
    CompactSpace (Matrix.specialOrthogonalGroup (Fin 2) ℝ) ∧
      Submodule.span ℝ (Set.range (fun xy : TG × TG => (⁅xy.1,xy.2⁆ : TG))) ≠ ⊤ :=
  actual_SO2_original_example_refuted

theorem raw_corrected_real_matrix_brackets (n : ℕ) (hn : 3 ≤ n) :
    Submodule.span ℝ (Set.range (fun xy : ActualSkew (Fin n) × ActualSkew (Fin n) =>
      actualSkewBracket xy.1 xy.2)) = ⊤ := by
  exact actual_so_brackets_span (show (2 : ℕ) < Fintype.card (Fin n) by rw [Fintype.card_fin]; exact Nat.lt_of_succ_le hn)

theorem raw_corrected_ordinary_semisimple (n : ℕ) (hn : 3 ≤ n)
    (S : Submodule ℝ (ActualSkew (Fin n)))
    (hS : ∀ A B, B ∈ S → actualSkewBracket A B ∈ S)
    (hsolvable : ∃ k, actualSkewDerivedSeries k S = ⊥) : S = ⊥ :=
  actual_skew_solvable_ideal_zero (show (2 : ℕ) < Fintype.card (Fin n) by rw [Fintype.card_fin]; exact Nat.lt_of_succ_le hn)
    S hS hsolvable

#print axioms raw_author_orthogonal_counterexample
#print axioms raw_corrected_real_matrix_brackets
#print axioms raw_corrected_ordinary_semisimple
end CannasHarness.Smooth.Ch26Orthogonal.Raw
