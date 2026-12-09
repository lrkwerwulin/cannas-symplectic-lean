import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Toric actions and the Delzant construction

Cannas da Silva, Lectures 27–29. The finite-dimensional constructions
use the integer lattice in coordinate space and the literal coordinatewise
action of a product of unit circles on complex affine space.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A faithful action has no nonidentity element acting trivially everywhere. -/
def SmoothAction.IsEffective (ψ : SmoothAction D G E M) : Prop :=
  ∀ g : G, (∀ p : M, ψ.action g p = p) → g = 1

/-- Corollary 27.2. -/
def torusFixedPointCountStatement [CompactSpace M] [ConnectedSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) : Prop :=
  ψ.IsSymplectic w → IsMomentMap ψ w μ → ψ.IsEffective →
    Nonempty (Fin (Module.finrank ℝ D + 1) ↪ {p : M // ∀ g : G, ψ.action g p = p})

/-- Theorem 27.3 as printed. Connectedness of M is used for the usual
effective-action assertion about principal orbit dimension. -/
def effectiveTorusDimensionStatement
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) : Prop :=
  ψ.IsSymplectic w → IsMomentMap ψ w μ → ψ.IsEffective →
    2 * Module.finrank ℝ D ≤ Module.finrank ℝ E

/-- Definition 27.4. The moment map is part of the data. -/
structure IsSymplecticToric [CompactSpace M] [ConnectedSpace M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) : Prop where
  preserves_form : ψ.IsSymplectic w
  moment_map : IsMomentMap ψ w μ
  effective : ψ.IsEffective
  half_dimension : 2 * Module.finrank ℝ D = Module.finrank ℝ E

end CannasHarness.Smooth

namespace CannasHarness.Delzant

/-- Convex hull of a nonempty finite set. -/
def IsPolytope {n : ℕ} (Δ : Set (Fin n → ℝ)) : Prop :=
  ∃ v : Finset (Fin n → ℝ), v.Nonempty ∧ Δ = convexHull ℝ (v : Set (Fin n → ℝ))

/-- Faces of affine dimension one. -/
def IsEdge {n : ℕ} (Δ e : Set (Fin n → ℝ)) : Prop :=
  Convex ℝ e ∧ IsExtreme ℝ Δ e ∧ Module.finrank ℝ (vectorSpan ℝ e) = 1

/-- Definition 28.1. The equivalence with Fin n records simplicity.
The displayed integer basis provides the simultaneous rational and
unimodular edge generators pointing into the polytope. -/
def IsDelzant {n : ℕ} (Δ : Set (Fin n → ℝ)) : Prop :=
  IsPolytope Δ ∧ ∀ p ∈ Δ.extremePoints ℝ,
    ∃ (edges : Fin n ≃ {e : Set (Fin n → ℝ) // IsEdge Δ e ∧ p ∈ e})
      (u : Module.Basis (Fin n) ℤ (Fin n → ℤ)),
      ∀ i : Fin n, ∃ (q : Fin n → ℝ) (t : ℝ),
        q ∈ (edges i).1 ∧ 0 < t ∧ q = p + t • (fun j ↦ (u i j : ℝ))

variable {n d : ℕ}

/-- The transpose of the map sending the ith standard vector to vᵢ. -/
def dualProjection (v : Fin d → Fin n → ℤ) (x : Fin n → ℝ) : Fin d → ℝ :=
  fun i ↦ ∑ j : Fin n, x j * (v i j : ℝ)

/-- The moment map for the standard circle action in the book's period-one coordinates. -/
def ambientMoment (bounds : Fin d → ℝ) (z : Fin d → ℂ) : Fin d → ℝ :=
  fun i ↦ bounds i - Real.pi * ‖z i‖ ^ 2

/-- Restriction to the zero level of the kernel subgroup. The annihilator
of the kernel of the real projection is the image of its transpose. -/
def zeroLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Set (Fin d → ℂ) :=
  ambientMoment bounds ⁻¹' range (dualProjection v)

/-- The torus projection whose integer matrix has columns vᵢ. -/
def torusProjection (v : Fin d → Fin n → ℤ) (a : Fin d → Circle) : Fin n → Circle :=
  fun j ↦ ∏ i : Fin d, a i ^ v i j

/-- Coordinatewise multiplication by elements of the unit circles. -/
def diagonalAction (a : Fin d → Circle) (z : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ (a i : ℂ) * z i

/-- Intersect the half-spaces determined by the given normals and constants. -/
def halfspacePolytope (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin d, dualProjection v x i ≤ bounds i}

/-- The faces of affine dimension one below the ambient dimension. -/
def IsFacet (Δ e : Set (Fin n → ℝ)) : Prop :=
  Convex ℝ e ∧ IsExtreme ℝ Δ e ∧ Module.finrank ℝ (vectorSpan ℝ e) + 1 = n

/-- The listed equations enumerate the facets exactly once, with primitive normals. -/
def IsFacetPresentation (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  let Δ := halfspacePolytope v bounds
  let facets := fun i : Fin d ↦ {x ∈ Δ | dualProjection v x i = bounds i}
  Function.Injective facets ∧
    (∀ e : Set (Fin n → ℝ), e ∈ range facets ↔ IsFacet Δ e) ∧
    ∀ (i : Fin d) (k : ℤ), (∃ u : Fin n → ℤ, v i = k • u) → k = 1 ∨ k = -1

/-- Lemma 29.2, as equality of the two sets in the dual space. -/
def momentImageOfLevelStatement (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  ambientMoment bounds '' zeroLevel v bounds =
    dualProjection v '' halfspacePolytope v bounds

/-- Proposition 29.1. The kernel torus acts freely on the compact level. -/
def compactFreeLevelStatement (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  IsDelzant (halfspacePolytope v bounds) → IsFacetPresentation v bounds →
    IsCompact (zeroLevel v bounds) ∧
    ∀ z ∈ zeroLevel v bounds, ∀ a : Fin d → Circle,
      torusProjection v a = 1 → diagonalAction a z = z → a = 1

/-- Lemma 29.3. Restriction of the projection to the stabilizer over a vertex. -/
def vertexStabilizerBijectionStatement (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  IsDelzant (halfspacePolytope v bounds) → IsFacetPresentation v bounds →
    ∀ z ∈ zeroLevel v bounds,
      ambientMoment bounds z ∈ (dualProjection v '' halfspacePolytope v bounds).extremePoints ℝ →
        Set.BijOn (torusProjection v) {a : Fin d → Circle | diagonalAction a z = z} univ

/-- Theorem 29.4 after pulling the reduced moment fibers back to Z.
An orbit of the ambient torus projects to one orbit of the residual torus.
The first conjunct makes the fiber nonempty. -/
def reducedFiberSingleOrbitStatement (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  IsDelzant (halfspacePolytope v bounds) → IsFacetPresentation v bounds →
    ∀ x ∈ halfspacePolytope v bounds,
      ∃ z ∈ zeroLevel v bounds, ambientMoment bounds z = dualProjection v x ∧
        ∀ z' ∈ zeroLevel v bounds, ambientMoment bounds z' = dualProjection v x →
          ∃ a : Fin d → Circle, diagonalAction a z = z'

end CannasHarness.Delzant
