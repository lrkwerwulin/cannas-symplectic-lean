import CannasHarness.CodexAIGCCohomology
import Mathlib.Topology.Homotopy.Basic

/-!
Cannas da Silva, Lectures on Symplectic Geometry (January 2006), §7.2,
printed page 43, physical page 51, blocks b002–b003.
This file formalizes the necessary condition as a proposition, not a proof
of homotopy invariance or a replacement of homotopy by isotopy.
-/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set

namespace CannasHarness.Smooth
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The class of the given symplectic two-form in the ordinary global quotient. -/
def SymplecticForm.ordinaryH2Class (w : SymplecticForm E M) :
    DeRhamCohomology E M (univ : Set M) 2 :=
  deRhamClass ⟨w.form, by
    apply Submodule.subset_span
    refine ⟨fun p => (w.isSymplectic.1 p).mono inter_subset_left, ?_⟩
    intro p _
    let e := chartAt E p
    have he : e p ∈ e.target := e.map_source (mem_chart_source E p)
    change (extDerivWithin (w.form.inChart p) e.target (e p)).compContinuousLinearMap _ = 0
    rw [w.isSymplectic.2.1 p (e p) he]
    rfl⟩

/-- If a symplectomorphism is continuously homotopic to the identity, the
two given symplectic forms have equal ordinary global degree-two classes. -/
def moserHomotopyNecessityStatement [CompactSpace M] (ω₀ ω₁ : SymplecticForm E M) : Prop :=
  ∀ φ : M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M,
    IsSymplectomorphism ω₀ ω₁ φ →
    ContinuousMap.Homotopic (⟨φ, φ.continuous⟩ : C(M,M)) (ContinuousMap.id M) →
    ω₀.ordinaryH2Class = ω₁.ordinaryH2Class

#print axioms SymplecticForm.ordinaryH2Class
#print axioms moserHomotopyNecessityStatement
end CannasHarness.Smooth
