import CannasHarness.Chapter26ActualOrthogonalNativeLieAlgebra
import CannasHarness.Chapter26ActualSpecialUnitaryRadical
import CannasHarness.Chapter26ActualCompactSymplecticRadical
import CannasHarness.Chapter26FiniteLieProductSemisimple

/-! Apply the genuine algebraic dependent-product result to any mixed finite
family of the actual special-unitary, special-orthogonal and compact
quaternionic symplectic matrix Lie algebras (with corrected SO size). -/

namespace CannasHarness.Smooth.Ch26LieProduct

open Ch26Orthogonal Ch26SpecialUnitary Ch26CompactSymplectic

noncomputable section

inductive ClassicalFactor where
  | su (n : ℕ)
  | so (n : ℕ)
  | sp (n : ℕ)

/-- Literal matrix algebra carriers, not a supplied Lie-equivalence. -/
abbrev ClassicalAlgebra : ClassicalFactor → Type
  | .su n => ActualSU (Fin n)
  | .so n => ActualSkew (Fin n)
  | .sp n => ActualSp (Fin n)

instance classicalLieRing : (a : ClassicalFactor) → LieRing (ClassicalAlgebra a)
  | .su _ => actualSULieRing
  | .so _ => actualSOLieRing
  | .sp _ => actualSpLieRing

instance classicalLieAlgebra : (a : ClassicalFactor) → LieAlgebra ℝ (ClassicalAlgebra a)
  | .su _ => actualSULieAlgebra
  | .so _ => actualSOLieAlgebra
  | .sp _ => actualSpLieAlgebra

def ValidCorrectedRange : ClassicalFactor → Prop
  | .su n => 1 < n
  | .so n => 2 < n
  | .sp n => 1 < n

theorem printed_so2_not_in_corrected_range : ¬ ValidCorrectedRange (.so 2) := Nat.lt_irrefl 2

theorem finite_classical_factor_perfect (a : ClassicalFactor) (h : ValidCorrectedRange a) :
    bracketSpan (ClassicalAlgebra a) = ⊤ := by
  cases a with
  | su n =>
    exact su_perfect (n := Fin n) (by simpa [ValidCorrectedRange] using h)
  | so n =>
    exact actual_so_brackets_span (n := Fin n) (by simpa [ValidCorrectedRange] using h)
  | sp n =>
    exact sp_perfect (n := Fin n)

private theorem derivedIter_compare {D : Type*} [LieRing D] [LieAlgebra ℝ D]
    (f : ℕ → Submodule ℝ D → Submodule ℝ D)
    (hz : ∀ I, f 0 I = I)
    (hs : ∀ k I, f (k+1) I = f k (derivedSpan I))
    (k : ℕ) (I : Submodule ℝ D) : f k I = derivedIter k I := by
  induction k generalizing I with
  | zero => exact hz I
  | succ k ih => exact (hs k I).trans (ih (derivedSpan I))

theorem finite_classical_factor_radical_zero (a : ClassicalFactor) (h : ValidCorrectedRange a) :
    solvableRadical (ClassicalAlgebra a) = ⊥ := by
  apply solvableRadical_eq_bot_iff.mpr
  intro I hI
  obtain ⟨k,hk⟩ := hI.2
  cases a with
  | su n =>
    refine su_solvable_ideal_zero (n := Fin n)
      (by simpa [ValidCorrectedRange] using h) I hI.1 ⟨k,?_⟩
    exact (derivedIter_compare suIdealDerivedSeries (fun _ => rfl)
      (fun _ _ => rfl) k I).trans hk
  | so n =>
    refine actual_skew_solvable_ideal_zero (n := Fin n)
      (by simpa [ValidCorrectedRange] using h) I hI.1 ⟨k,?_⟩
    exact (derivedIter_compare actualSkewDerivedSeries (fun _ => rfl)
      (fun _ _ => rfl) k I).trans hk
  | sp n =>
    refine sp_solvable_ideal_zero (n := Fin n) I hI.1 ⟨k,?_⟩
    exact (derivedIter_compare spIdealDerivedSeries (fun _ => rfl)
      (fun _ _ => rfl) k I).trans hk

theorem actual_finite_classical_matrix_product {ι : Type*} [Fintype ι]
    (G : ι → ClassicalFactor) (h : ∀ i, ValidCorrectedRange (G i)) :
    bracketSpan (∀ i, ClassicalAlgebra (G i)) = ⊤ ∧
      solvableRadical (∀ i, ClassicalAlgebra (G i)) = ⊥ :=
  ⟨(finite_product_bracketSpan_top_iff (fun i => ClassicalAlgebra (G i))).mpr
      (fun i => finite_classical_factor_perfect (G i) (h i)),
   product_radical_zero (fun i => ClassicalAlgebra (G i))
      (fun i => finite_classical_factor_radical_zero (G i) (h i))⟩

#print axioms finite_classical_factor_perfect
#print axioms finite_classical_factor_radical_zero
#print axioms actual_finite_classical_matrix_product

end
end CannasHarness.Smooth.Ch26LieProduct
