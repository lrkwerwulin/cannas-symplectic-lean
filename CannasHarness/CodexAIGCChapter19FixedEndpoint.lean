import CannasHarness.CodexAIGCChapter19ManifoldAction

/-! # Fixed endpoints and restriction on a manifold
Cannas da Silva §19.3, physical PDF 123:b005–b009.
The manifold-level restriction assertion is typed, not proved; in
particular the corner-rounding argument in b010 is not claimed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Variation.Ch19

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I" => 𝓘(ℝ,E)
local notation "R" => 𝓘(ℝ,ℝ)

/-- Smooth paths on the closed interval with the stated endpoints. -/
def IsFixedEndpointPath (a b : ℝ) (p q : M) (γ : ℝ → M) : Prop :=
  ContMDiffOn R I ∞ γ (Icc a b) ∧ γ a = p ∧ γ b = q

/-- The admissible competition for the action. Functions are given on
the real line, while membership and action only refer to the interval. -/
def fixedEndpointPaths (a b : ℝ) (p q : M) : Set (ℝ → M) :=
  {γ | IsFixedEndpointPath (E := E) a b p q γ}

/-- The variational problem with the actual manifold action. -/
def IsActionMinimizer (L : TangentBundle I M → ℝ) (a b : ℝ) (p q : M)
    (γ : ℝ → M) : Prop :=
  IsFixedEndpointPath (E := E) a b p q γ ∧
    ∀ η ∈ fixedEndpointPaths (E := E) a b p q,
      manifoldAction L γ a b ≤ manifoldAction L η a b

/-- Lemma 19.2 on the original manifold, with the new endpoints taken
from the original curve. The Lagrangian is smooth on the tangent bundle. -/
def actionRestrictionMinimizesStatement (L : TangentBundle I M → ℝ) : Prop :=
  ContMDiff (I : ModelWithCorners ℝ E E).tangent R ∞ L →
    ∀ (a b : ℝ) (p q : M) (γ : ℝ → M), a < b →
      IsActionMinimizer L a b p q γ →
      ∀ c d : ℝ, a ≤ c → c < d → d ≤ b →
        IsActionMinimizer L c d (γ c) (γ d) γ

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The existing coordinate minimization problem is exactly the
whole-model specialization of this one. -/
theorem isActionMinimizer_model_iff (F : E × E → ℝ)
    (γ : ℝ → E) (a b : ℝ) :
    IsActionMinimizer (F ∘ tangentBundleModelSpaceDiffeomorph I (⊤ : ℕ∞))
      a b (γ a) (γ b) γ ↔ Variation.IsMinimizing univ F γ a b := by
  simp [IsActionMinimizer, fixedEndpointPaths, IsFixedEndpointPath, Variation.IsMinimizing,
    Variation.IsAdmissible, manifoldAction_eq_coordinateAction, contMDiffOn_iff_contDiffOn]

#print axioms IsFixedEndpointPath
#print axioms fixedEndpointPaths
#print axioms IsActionMinimizer
#print axioms actionRestrictionMinimizesStatement
#print axioms isActionMinimizer_model_iff
end CannasHarness.Variation.Ch19
