import CannasHarness.Chapter28ActualBookVertexInwardInterior
import CannasHarness.Chapter28ActualOriginalBookVertexMarksGlobalComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalUnmarkedBookVertexGlobalComparison
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualMatchedRawStockPairAt
open CannasHarness.Chapter28ActualMatchedRawStockGlobalComparison
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualOriginalBookMarksGlobalComparison
open CannasHarness.Chapter28ActualOriginalBookVertexMarksGlobalComparison
open CannasHarness.Chapter28ActualOriginalInitialBookMarkFromVertices
open CannasHarness.Chapter28ActualBookVertexInwardInterior
open CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices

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

/-- The exact original native global comparison after removing
both supplied full stabilizer marks. Instead actual original
marks are derived independently on each of the two original
systems from this common genuine vertex data. Original fibers,
moment maps, actions, and forms are unchanged. -/
theorem exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks_of_interior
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
    (hVertices : ∀ v ∈ (finiteHalfspacePolytope
      (fun f ↦ realIntegerLatticePoint (normals f)) bound rows).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  have hMark₀ : ∀ p : M, ActualInitialFullStockMark ψ p :=
    actualOriginalBookVertexMarks_produceAllFullStockMarks ψ Ω μ hμ hψ hEff₀ hDim₀
      normals bound rows hImage₀ hConn₀ hVertices
  have hMark₁ : ∀ q : P, ActualInitialFullStockMark φ q :=
    actualOriginalBookVertexMarks_produceAllFullStockMarks φ ζ ν hν hφ hEff₁ hDim₁
      normals bound rows hImage₁ hConn₁ hVertices
  exact exists_actualNativeFullComparison_ofIndependentOriginalVertexMarks ψ Ω μ
    hψ hμ hEff₀ hDim₀ φ ζ ν hφ hν hEff₁ hDim₁ normals bound rows hImage₀ hImage₁
    hi hConn₀ hConn₁ hMark₀ hMark₁ hVertices

/-- Nonempty original compact source and genuine extreme book
vertex data also give the needed nonempty ambient interior, by
the literal attained-vertex inward ray. The two actual attained
fiber preconnectedness hypotheses and the supplied same finite
book range and its vertex marks do remain. -/
theorem exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks
    [Nonempty M] (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → V)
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
    (hConn₀ : ∀ q ∈ range μ, IsPreconnected (μ ⁻¹' ({q} : Set V)))
    (hConn₁ : ∀ q ∈ range ν, IsPreconnected (ν ⁻¹' ({q} : Set V)))
    (hVertices : ∀ v ∈ (finiteHalfspacePolytope
      (fun f ↦ realIntegerLatticePoint (normals f)) bound rows).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  have hi := actualOriginalBookRange_nonemptyInterior_of_vertices μ hμ.smooth.continuous p₀
    normals bound rows hImage₀ hVertices
  exact exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks_of_interior ψ Ω μ
    hψ hμ hEff₀ hDim₀ φ ζ ν hφ hν hEff₁ hDim₁ normals bound rows hImage₀ hImage₁
    hi hConn₀ hConn₁ hVertices

#print axioms exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks_of_interior
#print axioms exists_actualNativeFullComparison_ofUnmarkedOriginalBookVertexMarks
end CannasHarness.Chapter28ActualOriginalUnmarkedBookVertexGlobalComparison
