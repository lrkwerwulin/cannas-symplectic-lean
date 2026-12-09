import CannasHarness.CodexAIGCUnnumbered15HolomorphicForms

/-! Cannas da Silva §16.2, printed p. 94 / PDF 102:b006:
local exactness in positive degree for the holomorphic de Rham differential. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold
open TopologicalSpace

namespace CannasHarness.Smooth

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (HolomorphicChartModel n) X]
  [IsManifold 𝓘(ℝ, HolomorphicChartModel n) ∞ X]
  [IsManifold 𝓘(ℂ, HolomorphicChartModel n) ∞ X]

/-- The local vanishing of the holomorphic de Rham groups, stated in
its closed-form/primitive formulation. The forms are on the genuine
open subtype with the inherited complex charted space. In positive
degree the holomorphic differential is the ordinary exterior derivative
on holomorphic forms. No cohomology of sheaves is meant here. -/
def localHolomorphicDeRhamExactnessStatement : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∀ k : ℕ,
    ∀ A : ComplexForm (HolomorphicChartModel n) U (k + 1),
      IsHolomorphicFormOn A (⊤ : Opens U) →
      ComplexForm.exteriorDerivative A = 0 →
      ∃ B : ComplexForm (HolomorphicChartModel n) U k,
        IsHolomorphicFormOn B (⊤ : Opens U) ∧
        ComplexForm.exteriorDerivative B = A

#print axioms localHolomorphicDeRhamExactnessStatement

end CannasHarness.Smooth
