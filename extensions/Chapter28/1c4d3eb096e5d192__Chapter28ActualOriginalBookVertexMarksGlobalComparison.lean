import CannasHarness.Chapter28ActualOriginalBookMarksGlobalComparison
import CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalBookVertexMarksGlobalComparison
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

/-- Original native global comparison with active integral book marks
only at literal extreme vertices of the true compact book image. No
all-face marking or original-to-target equality of full stabilizers is
assumed. Each original system's initial full marks remain inputs. -/
theorem exists_actualNativeFullComparison_ofIndependentOriginalVertexMarks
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
    (hVertices : ∀ v ∈ (finiteHalfspacePolytope
      (fun f ↦ realIntegerLatticePoint (normals f)) bound rows).extremePoints ℝ,
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    range μ = range ν ∧
      (∀ p q, μ p = ν q → ψ.stabilizer p = φ.stabilizer q) ∧
      ∃ e : T, e.source = univ ∧ e.target = univ ∧
        (∀ x : M, ν (e x) = μ x) ∧
        (∀ g : G, ∀ x : M, e (ψ.action g x) = φ.action g (e x)) ∧
        (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω.form x) := by
  have hc : Continuous (actualOriginalActiveFaceMoment μ) := by
    have he : actualOriginalActiveFaceMoment μ = actualNativeToBookFaceMomentEquiv N ∘ μ := by
      funext x
      exact (actualNativeToBookFaceMomentEquiv_apply (μ x)).symm
    rw [he]
    exact (actualNativeToBookFaceMomentEquiv N).continuous.comp hμ.smooth.continuous
  have hP : IsCompact (finiteHalfspacePolytope
      (fun f ↦ realIntegerLatticePoint (normals f)) bound rows) :=
    hImage₀ ▸ isCompact_range hc
  have hActive := (actualBookMark_all_iff_vertices normals bound rows hP).mpr hVertices
  exact exists_actualNativeFullComparison_ofIndependentOriginalBookMarks ψ Ω μ
    hψ hμ hEff₀ hDim₀ φ ζ ν hφ hν hEff₁ hDim₁ normals bound rows hImage₀ hImage₁
    hi hConn₀ hConn₁ hMark₀ hMark₁ hActive

#print axioms exists_actualNativeFullComparison_ofIndependentOriginalVertexMarks
end CannasHarness.Chapter28ActualOriginalBookVertexMarksGlobalComparison
