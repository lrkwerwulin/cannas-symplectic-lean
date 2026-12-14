import CannasHarness.Chapter28ActualMatchedRawStockNativeCover
import CannasHarness.Chapter28ActualComparisonCoveredRangeEquality

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Chapter28ActualMatchedRawStockNativeCover
open CannasHarness.Chapter28ActualComparisonCoveredRangeEquality
open CannasHarness.Chapter28ActualUnitStockCenterGermAtlas

variable {N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Conditional original-to-original comparison with paired
raw marked tubes at every actual target point. The entire local
cover, normalized centers, scalar germs and gluing are produced.
Equality of actual ranges follows from the construction when
the source range is preconnected. No prior matching on an open
dense stratum substitutes for the full native pullback. -/
theorem exists_actualNativeFullComparison_ofMatchedRawStockTubes
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hSource : IsPreconnected (range μ))
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    (hPair : ∀ y : P, ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν y)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    range μ = range ν ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨hCenters,_,A,_,hCover⟩ := exists_actualNativeCover_and_targetCenters_ofMatchedRawStockPairs
    ψ Ω μ hψ hμ φ ζ ν hφ hν hPair hConn₀ hConn₁
  have heq := actualNativeComparisonAtlas_ranges_equal_of_preconnectedSource A
    hν.smooth.continuous hSource (hi.mono interior_subset) hCover
  refine ⟨heq,exists_actualNativeFullPhysicalComparison_ofUnitStockCenters
    ψ Ω μ φ ζ ν hφ hν hP hi A hCover (fun _ hx ↦ heq ▸ hx) hCenters hConn₁⟩

#print axioms exists_actualNativeFullComparison_ofMatchedRawStockTubes
end CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison
