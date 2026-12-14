import CannasHarness.HW23NativeCartanComponentsSquare

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace HW23Raw
open CannasHarness.HW23

theorem native_ordinary_and_actual_orbit_insertion_individual_squares
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × M => Circle.exp p.1 • p.2))
    (a : invariantForms 𝓘(ℝ,E) M) :
    actualCartanOrdinary M h (actualCartanOrdinary M h a) = 0
    ∧ actualCartanContraction M h (actualCartanContraction M h a) = 0 :=
  ⟨actualCartanOrdinary_square_full M h a,actualCartanContraction_square_full M h a⟩

#print axioms native_ordinary_and_actual_orbit_insertion_individual_squares
end HW23Raw
