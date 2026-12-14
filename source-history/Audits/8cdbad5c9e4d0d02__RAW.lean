import CannasHarness.HW23ActualFreeCircleQuotientDifferential
import CannasHarness.HW23ActualFreeCircleBasicScalars

/-! Audit the original circle-period convention on the very same
smooth quotient. No rank, horizontal splitting, or descent is given. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
open CannasHarness.HW23

theorem original_free_circle_dquotient_and_basic_zero_RAW
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [MulAction Circle M]
    (act : ContMDiff ((𝓘(ℝ,EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : Circle × M => z.1 • z.2))
    (free : ∀ (p : M) (a : Circle), a • p = p → a = 1)
    (p : M) (a : invariantZero 𝓘(ℝ,E) M) :
    let Q := Quotient (MulAction.orbitRel Circle M)
    let B := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
    letI : ContinuousSMul Circle M := ⟨act.continuous⟩
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    let π : M → Q := Quotient.mk (MulAction.orbitRel Circle M)
    let d : E →L[ℝ] B := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,B) π p
    let X : E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t : ℝ => Circle.exp t • p) 0 (1:ℝ)
    (Surjective d ∧ d.ker = ℝ ∙ X) ∧
      (∃! f : Q → ℝ, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ f ∧
        ∀ m, f (π m) = scalarFunction 𝓘(ℝ,E) M a m) := by
  letI : ContinuousSMul Circle M := ⟨act.continuous⟩
  refine ⟨hw23ActualFreeCircleProjectionDifferential act free p,?_⟩
  obtain ⟨f,hf,uniq⟩ := hw23OriginalBasicZero_unique act free a
  exact ⟨f,⟨hf.1,congrFun hf.2⟩,fun k hk => uniq k ⟨hk.1,funext hk.2⟩⟩

#print axioms original_free_circle_dquotient_and_basic_zero_RAW
