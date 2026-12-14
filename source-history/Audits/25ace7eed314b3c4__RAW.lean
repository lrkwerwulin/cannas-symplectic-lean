import CannasHarness.HW23ActualCartanDifferentialSquare

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Polynomial
open scoped Manifold ContDiff TensorProduct
namespace HW23Raw
open CannasHarness.HW23

theorem cannas_HW23_1c_true_Cartan_operator_square_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × M => Circle.exp p.1 • p.2)) :
    (∀ a : invariantForms 𝓘(ℝ,E) M,
      actualCartanOrdinary M h (actualCartanContraction M h a) +
        actualCartanContraction M h (actualCartanOrdinary M h a) = 0) ∧
    (∀ t : (invariantForms 𝓘(ℝ,E) M) ⊗[ℝ] Polynomial ℂ,
      actualCartanDifferential M h (actualCartanDifferential M h t) = 0) := by
  constructor
  · intro a
    rw [actualCartanMixed_anticommute M h a,neg_add_cancel]
  · intro t
    exact actualCartanDifferential_square_zero M h t

#print axioms cannas_HW23_1c_true_Cartan_operator_square_zero
end HW23Raw
