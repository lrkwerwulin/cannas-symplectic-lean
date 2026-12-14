import CannasHarness.Chapter26ActualCompactSymplecticRadical

/-! Independent exact algebraic scope check on actual Hamilton quaternions.
No realization as the tangent algebra of a chosen group atlas is assumed. -/

open Set Matrix
open scoped Matrix Quaternion BigOperators

namespace CannasHarness.Audit.Ch26CompactSymplectic

open CannasHarness.Smooth.Ch26CompactSymplectic

theorem raw_compact_quaternion_shape_pairing (n : Type*) [Fintype n] :
    (∀ A : Matrix n n ℍ[ℝ], A ∈ spSubmodule n ↔ Aᴴ = -A) ∧
    (∀ A B : ActualSp n, (⁅A,B⁆ : ActualSp n).1 = A.1*B.1-B.1*A.1) ∧
    (∀ A B C : ActualSp n, (Matrix.trace ((A.1*B.1)*C.1)).re =
      (Matrix.trace ((C.1*A.1)*B.1)).re) ∧
    (∀ A : ActualSp n, -(Matrix.trace (A.1*A.1)).re =
      ∑ i : n, ∑ j : n, Quaternion.normSq (A.1 j i)) :=
  ⟨fun _ => sp_mem_iff, sp_lie_val, fun A B C => sp_real_trace_mul_cycle A.1 B.1 C.1,
    sp_trace_pairing_self⟩

theorem raw_compact_quaternion_perfect_and_radical (n : Type*) [Fintype n] :
    (Submodule.span ℝ (Set.range (fun p : ActualSp n × ActualSp n => ⁅p.1,p.2⁆)) = ⊤) ∧
    (∀ S : Submodule ℝ (ActualSp n),
      (∀ A B : ActualSp n, B ∈ S → ⁅A,B⁆ ∈ S) →
      (∃ k : ℕ, spIdealDerivedSeries k S = ⊥) → S = ⊥) ∧
    sSup {S : Submodule ℝ (ActualSp n) |
      (∀ A B : ActualSp n, B ∈ S → ⁅A,B⁆ ∈ S) ∧
        (∃ k : ℕ, spIdealDerivedSeries k S = ⊥)} = ⊥ := by
  classical
  exact ⟨sp_perfect, fun S => sp_solvable_ideal_zero S, sp_radical_zero⟩

end CannasHarness.Audit.Ch26CompactSymplectic

#print axioms CannasHarness.Audit.Ch26CompactSymplectic.raw_compact_quaternion_shape_pairing
#print axioms CannasHarness.Audit.Ch26CompactSymplectic.raw_compact_quaternion_perfect_and_radical
