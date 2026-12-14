import CannasHarness.HW23ActualGradedCartanCohomology

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 175000
noncomputable section
open scoped Manifold ContDiff TensorProduct CannasHarness.HW23ComplexScalar
namespace HW23Raw
open CannasHarness.HW23

theorem cannas_HW23_2_literal_original_complex_and_degree_quotient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × M => Circle.exp p.1 • p.2)) :
    (∀ n (v : actualCartanCochainDegree (E := E) M n),
      (actualCartanDegreeD (E := E) M h n v).val = actualCartanDifferential M h v.val ∧
      actualCartanDegreeD (E := E) M h (n+1) (actualCartanDegreeD (E := E) M h n v) = 0) ∧
    (∀ n, Function.Surjective (actualCartanClass (E := E) M h n)) ∧
    (∀ z : actualCartanCycles (E := E) M h 0, actualCartanClass (E := E) M h 0 z = 0 ↔ z = 0) ∧
    (∀ n (a b : actualCartanCycles (E := E) M h (n+1)),
      actualCartanClass (E := E) M h (n+1) a = actualCartanClass (E := E) M h (n+1) b ↔
        ∃ v : actualCartanCochainDegree (E := E) M n,
          a.val.val - b.val.val = actualCartanDifferential M h v.val) := by
  refine ⟨?_, actualCartanClass_surjective M h,
    actualCartanClass_zero_degree_zero M h, actualCartanClass_eq_iff_actual_boundary M h⟩
  intro n v
  exact ⟨actualCartanDegreeD_val M h n v,
    LinearMap.congr_fun (actualCartanDegreeD_zero_zero M h n) v⟩

#print axioms cannas_HW23_2_literal_original_complex_and_degree_quotient
end HW23Raw
