import CannasHarness.CodexAIGCNormalBundle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09EmptyTubeRepresentation

/-- A limitation of total partial-equivalence records, not a failure
of the mathematical tubular theorem for empty submanifolds. -/
theorem no_total_partial_homeomorph_from_empty {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [IsEmpty X] [Nonempty Y] :
    ¬Nonempty (OpenPartialHomeomorph X Y) := by
  rintro ⟨e⟩
  exact IsEmpty.false (e.symm (Classical.arbitrary Y))

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Merely erasing Nonempty N from the historical statement would
make it false. Its total inverse M->NX cannot exist in this case. -/
theorem historical_standard_statement_empty_obstruction [IsEmpty N] [Nonempty M]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    ¬standardNormalTubularStatement S g := by
  rintro ⟨a,i,hn,ht⟩
  letI := a
  letI := i
  obtain ⟨e,_,_,_,_⟩ := ht hn
  exact IsEmpty.false (e.symm (Classical.arbitrary M)).1.1

/-- The honest intrinsic formulation uses a diffeomorphism BETWEEN
open subsets, so the empty case has the correct actual smooth inverse
without requiring a total ambient inverse into the empty source. -/
def empty_open_diffeomorph :
    (⊥ : TopologicalSpace.Opens N) ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,E)⟯ (⊥ : TopologicalSpace.Opens M) where
  toEquiv := {
    toFun := fun x=>False.elim x.property
    invFun := fun x=>False.elim x.property
    left_inv := fun x=>False.elim x.property
    right_inv := fun x=>False.elim x.property }
  contMDiff_toFun := by intro x; exact x.property.elim
  contMDiff_invFun := by intro x; exact x.property.elim

#print axioms no_total_partial_homeomorph_from_empty
#print axioms historical_standard_statement_empty_obstruction
#print axioms empty_open_diffeomorph
end CannasHarness.Smooth.Ch09EmptyTubeRepresentation
