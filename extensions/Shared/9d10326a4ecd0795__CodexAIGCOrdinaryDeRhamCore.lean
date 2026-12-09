import Mathlib.LinearAlgebra.Quotient.Basic
import CannasHarness.CodexAIGCContact

/-!
# De Rham cohomology and left-invariant cohomology

The cohomology spaces are concrete quotients of submodules of forms.
On an open set, equalities are imposed only on that set. In degree
zero the boundary condition identifies representatives with the same
restriction. In positive degree the boundaries are exterior
derivatives. For a Lie group the left-invariant de Rham complex is the
model for the Chevalley–Eilenberg complex with trivial coefficients.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Smooth closed representatives on the open subset, using ambient fields restricted to U. -/
def deRhamCocycles (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (U : Set M) (k : ℕ) :
    Submodule ℝ (Form E M k) :=
  Submodule.span ℝ {α | Form.IsSmoothOn α U ∧ ∀ p ∈ U, Form.exteriorDerivative α p = 0}

/-- Smooth exact representatives, with zero restriction as the degree-zero boundary. -/
def deRhamBoundaries (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (U : Set M) : (k : ℕ) → Submodule ℝ (Form E M k)
  | 0 => Submodule.span ℝ {α | ∀ p ∈ U, α p = 0}
  | k + 1 => Submodule.span ℝ {α | ∃ β : Form E M k,
      Form.IsSmoothOn β U ∧ ∀ p ∈ U, α p = Form.exteriorDerivative β p}

/-- Quotient of the cocycles by the boundaries lying in the cocycles. -/
abbrev cohomologyQuotient {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (cycles boundaries : Submodule R V) : Type _ :=
  @HasQuotient.Quotient ↥cycles (Submodule R ↥cycles) Submodule.hasQuotient
    (boundaries.comap cycles.subtype)

/-- De Rham cohomology on an open subset. -/
abbrev DeRhamCohomology (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (U : Set M) (k : ℕ) :=
  cohomologyQuotient (deRhamCocycles E M U k) (deRhamBoundaries E M U k)

/-- Send a cocycle to its class in the quotient. -/
def deRhamClass {U : Set M} {k : ℕ} (a : deRhamCocycles E M U k) :
    DeRhamCohomology E M U k :=
  Quotient.mk _ a

end CannasHarness.Smooth
