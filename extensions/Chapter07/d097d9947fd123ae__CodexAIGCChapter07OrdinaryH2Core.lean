import CannasHarness.CodexAIGCOrdinaryDeRhamCore

set_option autoImplicit false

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

end CannasHarness.Smooth
