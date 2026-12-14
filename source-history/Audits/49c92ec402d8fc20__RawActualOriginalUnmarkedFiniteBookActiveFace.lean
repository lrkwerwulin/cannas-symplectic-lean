import CannasHarness.Chapter28ActualOriginalUnmarkedFiniteBookActiveFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalUnmarkedFiniteBookActiveFace
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualOriginalUnmarkedFiniteBookActiveFace
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F M : Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)

/-- Even without a manifold or a nonempty interior, an exact original
book range of this form gives a convex native range. -/
theorem raw_finite_book_readout_forces_native_convex (μ : M → D★)
    (ν : F → (N → ℤ)) (b : F → ℝ) (s : Finset F)
    (h : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (ν j)) b s) :
    Convex ℝ (range μ) :=
  actualOriginalMomentRange_convex_of_finiteBookReadout μ _ b s h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

variable (ψ : SmoothAction (CircleProductModel N) (N → Circle) E M) (p : M)
  (Ω : SymplecticForm E M) (μ : M → CircleProductModel N →L[ℝ] ℝ)
  (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
  (hEff : ∀ g : N → Circle, (∀ q : M, ψ.action g q = q) → g = 1)
  (hToric : finrank ℝ E = 2 * Fintype.card N)
  (ν : F → (N → ℤ)) (b : F → ℝ) (s : Finset F)

include ψ Ω hμ hω hEff hToric

/-- The actual active span includes exactly the true line of the
original full stabilizer. The only fiber premise concerns the
actual original attained vector level. -/
theorem raw_original_book_active_span
    (h : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (ν j)) b s)
    (hc : IsPreconnected (μ ⁻¹' ({μ p} : Set D★))) :
    μ ⁻¹' ({μ p} : Set D★) = ψ.orbit p ∧
      actualFiniteActiveNormalSpan (fun j ↦ realIntegerLatticePoint (ν j)) b s
        (actualOriginalActiveFaceMoment μ p) = fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  have z := actualOriginalUnmarkedFiniteBook_activeSpan_supports ψ p Ω μ hμ hω hEff hToric _ b s h hc
  exact ⟨z.2.1,z.2.2.1⟩

/-- Each original primitive column really supports every member
of the very finite book polytope, not a modeled toric cone. -/
theorem raw_original_book_primitive_support
    (h : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (ν j)) b s)
    (hc : IsPreconnected (μ ⁻¹' ({μ p} : Set D★))) :
    ∃ (K : Type) (hK : Fintype K) (a : K → N → ℤ),
      letI : Fintype K := hK
      (∀ (k : K) (m : ℤ) (v : N → ℤ), m • v = a k → IsUnit m) ∧
      (∀ (k : K), ∀ y ∈ finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (ν j)) b s,
        y (realIntegerLatticePoint (a k)) ≤ actualOriginalActiveFaceMoment μ p (realIntegerLatticePoint (a k))) := by
  obtain ⟨K,hK,_φ,L,hSupport⟩ := (actualOriginalUnmarkedFiniteBook_activeSpan_supports
    ψ p Ω μ hμ hω hEff hToric _ b s h hc).2.2.2
  letI : Fintype K := hK
  refine ⟨K,hK,actualUnmarkedPrimitiveCharacterColumn L,
    actualUnmarkedPrimitiveCharacterColumn_isUnit_of_dvd L,?_⟩
  intro k y hy
  rw [← h] at hy
  obtain ⟨q,rfl⟩ := hy
  exact hSupport k q

/-- Formulating the explicit fiber hypothesis in the exact book
coordinates gives precisely the same conditional face codimension. -/
theorem raw_original_book_codimension_with_book_fiber
    (h : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (ν j)) b s)
    (hc : IsPreconnected ((actualOriginalActiveFaceMoment μ) ⁻¹' {actualOriginalActiveFaceMoment μ p})) :
    Fintype.card N - finrank ℝ (actualFiniteActiveFaceDirection (fun j ↦ realIntegerLatticePoint (ν j))
      b s (actualOriginalActiveFaceMoment μ p)) = finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) := by
  have hf := actualFiniteBookReadout_fiber_eq_original μ (μ p)
  rw [← actualFiniteBookReadout_eq_nativePeriodEquiv μ p] at hf
  have hμc : IsPreconnected (μ ⁻¹' ({μ p} : Set D★)) := hf ▸ hc
  exact (actualOriginalUnmarkedFiniteBook_activeFace_direction_codimension ψ p Ω μ hμ hω hEff hToric
    _ b s h hμc).2

#print axioms raw_finite_book_readout_forces_native_convex
#print axioms raw_original_book_active_span
#print axioms raw_original_book_primitive_support
#print axioms raw_original_book_codimension_with_book_fiber
end CannasHarness.RawActualOriginalUnmarkedFiniteBookActiveFace
