import CannasHarness.HW23ExteriorAlternatingRealization

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra
namespace HW23Raw
open CannasHarness.HW23

theorem arbitrary_degree_actual_continuous_alternating_realization
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F) (n : ℕ) (α : F [⋀^Fin n]→L[ℝ] ℝ) :
    ∃! a : ExteriorAlgebra ℝ (Module.Dual ℝ F),
      a ∈ ⋀[ℝ]^n (Module.Dual ℝ F) ∧
      (∀ u : Fin n → F, CannasHarness.HW23.evaluateExteriorTuple n u a = α u) ∧
      (∀ u : Fin n → E, CannasHarness.HW23.evaluateExteriorTuple n u
        (ExteriorAlgebra.map L.toLinearMap.dualMap a) = α (L ∘ u)) := by
  let a := realizeAlternatingExterior n α
  have h : ∀ u : Fin n → F, evaluateExteriorTuple n u a = α u :=
    fun u => congrArg (fun A : F [⋀^Fin n]→L[ℝ] ℝ => A u) (exteriorTupleContinuous_realize n α)
  have ha := realizeAlternatingExterior_degree n α
  use a
  refine ⟨⟨ha,h,fun u => (evaluateExteriorTuple_natural L.toLinearMap n u a).trans (h (L ∘ u))⟩,?_⟩
  intro b hb
  exact evaluateExteriorTuple_separates modelFrame modelCoframe modelCoframe_resolution hb.1 ha
    (fun u => (hb.2.1 u).trans (h u).symm)

#print axioms arbitrary_degree_actual_continuous_alternating_realization

end HW23Raw
