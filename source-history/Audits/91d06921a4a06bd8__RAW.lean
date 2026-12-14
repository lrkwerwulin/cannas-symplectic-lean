import CannasHarness.HW23InvariantExterior

/-! Independent gate. State the polynomial tensors, every fibre degree,
all coefficients, and both conclusions literally. Do not input a sign law. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open scoped TensorProduct Manifold
open ExteriorAlgebra Polynomial CannasHarness.HW23

namespace CannasHarness.HW23.Raw
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [MulAction Circle M]

/-- Explicit input criterion and output grading, with tensor factors in
the order printed in the book. -/
def weight (m : ℕ) :
    Submodule ℝ ((invariantForms I M) ⊗[ℝ] Polynomial ℂ) :=
  Submodule.span ℝ {t | ∃ (i j : ℕ) (a : invariantForms I M) (c : ℂ),
    i + 2 * j = m ∧ (∀ p : M, a.val p ∈ ⋀[ℝ]^i (Module.Dual ℝ (TangentSpace I p))) ∧
      t = a ⊗ₜ[ℝ] monomial j c}

theorem original_pair (m n : ℕ)
    (a b : (invariantForms I M) ⊗[ℝ] Polynomial ℂ)
    (ha : a ∈ weight I M m) (hb : b ∈ weight I M n) :
    a * b ∈ weight I M (m+n) ∧ a*b = (-1:ℝ)^(m*n) • (b*a) :=
  ⟨total_wedge I M ha hb, hw23_one_a I M ha hb⟩

theorem actual_action (a : invariantForms I M) (z : Circle) (p : M) :
    ExteriorAlgebra.map (LinearMap.dualMap (mfderiv I I (fun q : M => z • q) p).toLinearMap)
      (a.val (z • p)) = a.val p :=
  a.property.2 z p

theorem generator_degree :
    (1 : invariantForms I M) ⊗ₜ[ℝ] (X : Polynomial ℂ) ∈ weight I M 2 := by
  refine Submodule.subset_span ⟨0,1,1,1,rfl,?_,?_⟩
  · intro p
    unfold exteriorPower
    rw [pow_zero]
    exact Submodule.one_le.mp le_rfl
  · rw [monomial_one_one_eq_X]

#print axioms original_pair
#print axioms actual_action
#print axioms generator_degree
end CannasHarness.HW23.Raw
