import CannasHarness.Chapter26ActualSpecialUnitaryRadical

/-! Independent original-scope audit for the literal special-unitary matrix
algebra in the author's positive size range. No Lie-group atlas is assumed. -/

open Set Matrix Complex
open scoped Matrix BigOperators

namespace CannasHarness.Audit.Ch26SpecialUnitary

open CannasHarness.Smooth.Ch26SpecialUnitary

theorem raw_special_unitary_shape_bracket (n : Type*) [Fintype n] :
    (∀ A : Matrix n n ℂ, A ∈ suSubmodule n ↔ Aᴴ = -A ∧ Matrix.trace A = 0) ∧
    (∀ A B : ActualSU n, (⁅A,B⁆ : ActualSU n).1 = A.1 * B.1 - B.1 * A.1) ∧
    (∀ A : ActualSU n, -(Matrix.trace (A.1 * A.1)).re =
      ∑ i : n, ∑ j : n, Complex.normSq (A.1 j i)) :=
  ⟨fun _ => su_mem_iff, su_lie_val, su_trace_pairing_self⟩

theorem raw_special_unitary_bracket_radical (n : Type*) [Fintype n] (hn : 1 < Fintype.card n) :
    (Submodule.span ℝ (Set.range (fun p : ActualSU n × ActualSU n => ⁅p.1,p.2⁆)) = ⊤) ∧
    (∀ S : Submodule ℝ (ActualSU n),
      (∀ A B : ActualSU n, B ∈ S → ⁅A,B⁆ ∈ S) →
      (∃ k : ℕ, suIdealDerivedSeries k S = ⊥) → S = ⊥) ∧
    sSup {S : Submodule ℝ (ActualSU n) |
      (∀ A B : ActualSU n, B ∈ S → ⁅A,B⁆ ∈ S) ∧
        (∃ k : ℕ, suIdealDerivedSeries k S = ⊥)} = ⊥ := by
  classical
  exact ⟨su_perfect hn, fun S => su_solvable_ideal_zero hn S, su_radical_zero hn⟩

end CannasHarness.Audit.Ch26SpecialUnitary

#print axioms CannasHarness.Audit.Ch26SpecialUnitary.raw_special_unitary_shape_bracket
#print axioms CannasHarness.Audit.Ch26SpecialUnitary.raw_special_unitary_bracket_radical
