import CannasHarness.Chapter26ActualFiniteClassicalMatrixProduct

open CannasHarness.Smooth
open Ch26LieProduct
open scoped CannasHarness.Smooth.Ch26LieProduct

noncomputable section
set_option maxHeartbeats 650000

example (n : ℕ) : ClassicalAlgebra (.su n) = Ch26SpecialUnitary.ActualSU (Fin n) := rfl
example (n : ℕ) : ClassicalAlgebra (.so n) = Ch26Orthogonal.ActualSkew (Fin n) := rfl
example (n : ℕ) : ClassicalAlgebra (.sp n) = Ch26CompactSymplectic.ActualSp (Fin n) := rfl

example (n : ℕ) (x y : Ch26Orthogonal.ActualSkew (Fin n)) :
    (⁅x,y⁆ : Ch26Orthogonal.ActualSkew (Fin n)).val = x.val*y.val-y.val*x.val := rfl

def rawPrintedRange : ClassicalFactor → Prop
  | .su n => 1 < n
  | .so n => 2 < n
  | .sp n => 1 < n

theorem raw_actual_corrected_classical_product {ι : Type*} [Fintype ι]
    (a : ι → ClassicalFactor) (h : ∀ i, rawPrintedRange (a i)) :
    Submodule.span ℝ
      (Set.range (fun p : (∀ i, ClassicalAlgebra (a i)) × (∀ i, ClassicalAlgebra (a i)) =>
        fun i => ⁅p.1 i,p.2 i⁆)) = ⊤ ∧
    sSup {I : Submodule ℝ (∀ i, ClassicalAlgebra (a i)) |
      (∀ x y : ∀ i, ClassicalAlgebra (a i), y ∈ I → (fun i => ⁅x i,y i⁆) ∈ I) ∧ ∃ k, derivedIter k I = ⊥} = ⊥ :=
  actual_finite_classical_matrix_product a h

example : ¬ rawPrintedRange (.so 2) := Nat.lt_irrefl 2

#print axioms raw_actual_corrected_classical_product
