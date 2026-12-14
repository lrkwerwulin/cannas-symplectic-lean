import CannasHarness.HW23CircleTimeMixedCartanChart

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace HW23Raw
open CannasHarness.HW23

theorem true_circle_time_mixed_comparison_in_each_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × M => Circle.exp p.1 • p.2))
    (a : invariantForms 𝓘(ℝ,E) M) (x : M)
    (q : E) (hq : q ∈ (extChartAt 𝓘(ℝ,E) x).target) :
    let D := fun n => invariantNativeExteriorDerivative M n (circleRotation_C2_of_nativeTime M h)
    let C := actualCartanContraction M h
    (∀ v : Fin 0 → E, chartNativeAlternating M 0 x (C (D 0 a)).val q v = 0) ∧
    (∀ (n : ℕ) (v : Fin (n+1) → E),
      chartNativeAlternating M (n+1) x (C (D (n+1) a)).val q v =
        -chartNativeAlternating M (n+1) x (D n (C a)).val q v) :=
  ⟨actualCartanMixed_chart_zero M h x a hq,fun n v => actualCartanMixed_chart_succ M h n x a hq v⟩

#print axioms true_circle_time_mixed_comparison_in_each_chart
end HW23Raw
