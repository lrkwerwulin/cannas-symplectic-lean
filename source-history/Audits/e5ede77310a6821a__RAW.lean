import CannasHarness.HW23NativeHigherExteriorInvariant

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
open scoped Manifold ContDiff
namespace HW23Raw
open CannasHarness.HW23

theorem genuine_arbitrary_degree_derivative_on_original_invariants
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (hR : ∀ z : Circle, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (fun q : M => z • q))
    (n : ℕ) (s : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) n) :
    ∃ t : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) (n+1),
      ∀ (x : M) (q : E), q ∈ (extChartAt 𝓘(ℝ,E) x).target →
        ∀ u : Fin (n+1) → E,
          evaluateExteriorTuple (n+1) u
            (ExteriorAlgebra.map
              (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) x).symm q).toLinearMap.dualMap
              (t.val.val ((extChartAt 𝓘(ℝ,E) x).symm q))) =
          extDeriv (fun q' =>
            exteriorTupleContinuous n
              (ExteriorAlgebra.map
                (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) x).symm q').toLinearMap.dualMap
                (s.val.val ((extChartAt 𝓘(ℝ,E) x).symm q')))) q u := by
  let t := invariantNativeExteriorDerivative M n hR s.val
  let ht := invariantNativeExteriorDerivative_degree M n hR s.val
  refine ⟨⟨t,ht⟩,?_⟩
  intro x q hq u
  exact DFunLike.congr_fun
    (chartNativeAlternating_of_invariantNativeExteriorDerivative M n hR s.val x hq) u

#print axioms genuine_arbitrary_degree_derivative_on_original_invariants

end HW23Raw
