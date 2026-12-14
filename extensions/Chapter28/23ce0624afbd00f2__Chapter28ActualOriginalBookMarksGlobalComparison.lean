import CannasHarness.Chapter28ActualOriginalBookMarksMatchedTubes
import CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalBookMarksGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualOriginalBookMarksMatchedTubes

variable {N F E E' M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace P] [ChartedSpace E' P] [IsManifold 𝓘(ℝ,E') ∞ P]
  [T2Space P] [CompactSpace P] [PreconnectedSpace P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Conditional original global comparison with no supplied raw
tubes. The centers can be chosen in the two genuinely equal
period-calibrated ranges. Each system has its own initial full
stock marks; the active book basis is data at moment values,
not a prior equality of the two stabilizers. -/
theorem exists_actualNativeFullComparison_ofIndependentOriginalBookMarks
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
    (hψ : ψ.IsSymplectic Ω) (hμ : IsMomentMap ψ Ω μ)
    (hEff₀ : ∀ g : G, (∀ x : M, ψ.action g x = x) → g = 1)
    (hDim₀ : finrank ℝ E = 2*Fintype.card N)
    (φ : SmoothAction D G E' P) (ζ : SymplecticForm E' P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hEff₁ : ∀ g : G, (∀ y : P, φ.action g y = y) → g = 1)
    (hDim₁ : finrank ℝ E' = 2*Fintype.card N)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage₀ : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hImage₁ : range (actualOriginalActiveFaceMoment ν) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hi : (interior (finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)).Nonempty)
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V)))
    (hMark₀ : ∀ p : M, ActualInitialFullStockMark ψ p)
    (hMark₁ : ∀ q : P, ActualInitialFullStockMark φ q)
    (hActive : ∀ v ∈ finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows,
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  let W := finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows
  have heq := actualNativeMomentRange_eq_of_same_bookRange μ ν W hImage₀ hImage₁
  have hCv := actualBookFiniteHalfspace_convex (fun f ↦ realIntegerLatticePoint (normals f)) bound rows
  obtain ⟨hP,hInt⟩ := actualNativeMomentRange_convex_and_interior_of_bookImage ν W hImage₁ hCv hi
  have hTube (p : M) (q : P) (hM : μ p = ν q) :
      ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν q ∧ ψ.stabilizer p = φ.stabilizer q :=
    actualOriginalBookMarks_produceMatchedRawStockPair ψ Ω μ hψ hμ hEff₀ hDim₀
      φ ζ ν hφ hν hEff₁ hDim₁ normals bound rows hImage₀ hImage₁ p q hM
      (hConn₀ _ (mem_range_self p)) (hConn₁ _ (mem_range_self q)) (hMark₀ p) (hMark₁ q)
      (hActive _ (hImage₀ ▸ mem_range_self p))
  have hPair (q : P) : ActualMatchedRawStockPairAt ψ Ω μ φ ζ ν q := by
    have hq : ν q ∈ range μ := heq.symm ▸ mem_range_self q
    obtain ⟨p,hp⟩ := hq
    exact (hTube p q hp).1
  obtain ⟨_,hFull⟩ := exists_actualNativeFullComparison_ofMatchedRawStockTubes
    ψ Ω μ hψ hμ φ ζ ν hφ hν (isPreconnected_range hμ.smooth.continuous) hP hInt hPair hConn₀ hConn₁
  exact ⟨heq,fun p q h ↦ (hTube p q h).2,hFull⟩

#print axioms exists_actualNativeFullComparison_ofIndependentOriginalBookMarks
end CannasHarness.Chapter28ActualOriginalBookMarksGlobalComparison
