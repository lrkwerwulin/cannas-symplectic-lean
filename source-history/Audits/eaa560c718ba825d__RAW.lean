import CannasHarness.HW23NativeOrdinaryWedgeLeibniz

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
open scoped Manifold ContDiff
namespace HW23Raw
open CannasHarness.HW23

theorem actual_wedge_super_rule_on_original_ordinary_invariant_forms
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (hR : ∀ z : Circle, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) 2 (fun q : M => z • q))
    (n m : ℕ) (s : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) n)
    (t : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) m) (p : M) :
    let K := ExteriorAlgebra.map (chartOutLinear M p p).dualMap
    let D := fun k (a : Sections 𝓘(ℝ,E) M) =>
      K (realizeAlternatingExterior (k+1)
        (extDeriv (chartNativeAlternating M k p a) (extChartAt 𝓘(ℝ,E) p p)))
    D (n+m) (s.val.val*t.val.val) =
      D n s.val.val * t.val.val p + (-1:ℝ)^n • (s.val.val p * D m t.val.val) := by
  exact congrArg (fun a : invariantForms 𝓘(ℝ,E) M => a.val p)
    (invariantNativeExteriorDerivative_wedge M n m hR s.val t.val s.prop t.prop)

#print axioms actual_wedge_super_rule_on_original_ordinary_invariant_forms
end HW23Raw
