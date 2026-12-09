import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.LinearAlgebra.Determinant

/-!
# The annulus and Euclidean tubular projection

Cannas da Silva, Theorems 5.4 and 6.6. Annulus maps are written as
period-one lifts to the strip ℝ × [−1,1]. A submersion on an open set
is specified by its local smooth representatives with surjective derivative.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Book

/-- The closed strip covering the annulus. -/
def annulusStrip : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (-1 : ℝ) 1}

/-- A point fixed up to an integral deck translation. -/
def fixedOnAnnulus (f : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ j : ℤ, f p = (p.1 + (j : ℝ), p.2)

/-- Theorem 5.4 (Poincaré–Birkhoff). The lifts twist the two boundary
components in opposite directions. The resulting fixed points are
distinct on the annulus, so their lifts differ by no deck translation. -/
def poincareBirkhoffStatement (f g : ℝ × ℝ → ℝ × ℝ) : Prop :=
  MapsTo f annulusStrip annulusStrip → MapsTo g annulusStrip annulusStrip →
  LeftInvOn g f annulusStrip → RightInvOn g f annulusStrip →
  ContDiffOn ℝ ∞ f annulusStrip → ContDiffOn ℝ ∞ g annulusStrip →
  (∀ p ∈ annulusStrip, f (p.1 + 1, p.2) = ((f p).1 + 1, (f p).2)) →
  (∀ x : ℝ, (f (x, -1)).2 = -1 ∧ (f (x, 1)).2 = 1) →
  (∀ p ∈ annulusStrip, LinearMap.det (fderivWithin ℝ f annulusStrip p).toLinearMap = 1) →
  ((∀ x : ℝ, (f (x, -1)).1 < x ∧ x < (f (x, 1)).1) ∨
   (∀ x : ℝ, x < (f (x, -1)).1 ∧ (f (x, 1)).1 < x)) →
    ∃ p ∈ annulusStrip, ∃ q ∈ annulusStrip,
      fixedOnAnnulus f p ∧ fixedOnAnnulus f q ∧
        ∀ j : ℤ, q ≠ (p.1 + (j : ℝ), p.2)

end CannasHarness.Book

namespace CannasHarness.Smooth

variable {n : ℕ} {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ, F) ∞ X]

/-- Theorem 6.6. The Euclidean nearest point is indexed by the actual
embedded submanifold, and compactness is a hypothesis of the statement. -/
def nearestPointNeighborhoodStatement [CompactSpace X]
    (S : ClosedSubmanifold F X (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) : Prop :=
  let E := EuclideanSpace ℝ (Fin n)
  ∃ ε : ℝ, 0 < ε ∧
    let U : Set E := {p | ∃ q : X, dist p (S.inclusion q) < ε}
    ∃ π : ↥U → X,
      (∀ p : ↥U, ∀ q : X,
        (∀ r : X, dist p.1 (S.inclusion q) ≤ dist p.1 (S.inclusion r)) ↔ q = π p) ∧
      (∀ p : ↥U, ∃ V : Set E, ∃ hv : V ⊆ U,
        IsOpen V ∧ p.1 ∈ V ∧
        ∃ f : E → X, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f V ∧
          (∀ x : V, f x.1 = π ⟨x.1, hv x.2⟩) ∧
          Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p.1)) ∧
      ∀ p : ↥U, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p.1 + t • S.inclusion (π p) ∈ U

end CannasHarness.Smooth
