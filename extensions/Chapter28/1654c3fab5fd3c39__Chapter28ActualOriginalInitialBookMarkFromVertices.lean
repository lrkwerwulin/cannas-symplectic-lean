import CannasHarness.Chapter28ActualOriginalBookActiveBasisFullPhase
import CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalInitialBookMarkFromVertices
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter28ActualOriginalBookActiveBasisFullPhase
open CannasHarness.Chapter28ActualBookAllFaceMarksFromVertices
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F M : Type} [Fintype N] [TopologicalSpace M] [CompactSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)

/-- Compactness of the same literal book image follows from the
original compact source and true native covector calibration.
Thus only genuine book extreme-vertex marks supply all the actual
face active column data, not an all-values family of marks. -/
theorem actualOriginalBookActiveMarks_from_compact_range_and_vertices
    (μ : M → D★) (hμC : Continuous μ) (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hVertices : ∀ v ∈ Set.extremePoints ℝ
      (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows),
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    ∀ v ∈ finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows,
      ActualBookActiveIntegralMarkAt normals bound rows v := by
  have hEq : actualOriginalActiveFaceMoment μ = (actualNativeToBookFaceMomentEquiv N) ∘ μ :=
    funext (actualFiniteBookReadout_eq_nativePeriodEquiv μ)
  have hC : Continuous (actualOriginalActiveFaceMoment μ) := by
    rw [hEq]
    exact (actualNativeToBookFaceMomentEquiv N).continuous.comp hμC
  have hP : IsCompact (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows) :=
    hImage ▸ isCompact_range hC
  exact actualBookMark_at_of_vertexMarks normals bound rows hP hVertices

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- At any original p, use only actual original geometric inputs,
the given original attained-vector-fiber preconnectedness, and
genuine book vertex labels. No prior marking of the original
group and no prior active basis at this value are inputs. -/
theorem actualOriginalBookVertexMarks_produceInitialFullStockMark
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) (μ : M → D★)
    (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★)))
    (hVertices : ∀ v ∈ Set.extremePoints ℝ
      (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows),
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    ActualBookActiveIntegralMarkAt normals bound rows (actualOriginalActiveFaceMoment μ p) ∧
      ActualInitialFullStockMark ψ p := by
  have hBook := actualOriginalBookActiveMarks_from_compact_range_and_vertices μ hμ.smooth.continuous
    normals bound rows hImage hVertices (actualOriginalActiveFaceMoment μ p) (hImage ▸ mem_range_self p)
  exact ⟨hBook,actualOriginalInitialFullStockMark_of_bookActiveAt_noInitialMark ψ p Ω μ hμ hω hEff hToric
    normals bound rows hImage hConn hBook⟩

/-- The same book vertex data can be reused across all attained
values of the original system. All-fiber preconnectedness is
displayed as an actual hypothesis, not inferred from this mark. -/
theorem actualOriginalBookVertexMarks_produceAllFullStockMarks
    (ψ : SmoothAction D G E M) (Ω : SymplecticForm E M) (μ : M → D★)
    (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hConn : ∀ η ∈ range μ, IsPreconnected (μ ⁻¹' ({η} : Set D★)))
    (hVertices : ∀ v ∈ Set.extremePoints ℝ
      (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows),
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    ∀ p : M, ActualInitialFullStockMark ψ p :=
  fun p ↦ (actualOriginalBookVertexMarks_produceInitialFullStockMark ψ p Ω μ hμ hω hEff hToric
    normals bound rows hImage (hConn _ (mem_range_self p)) hVertices).2

#print axioms actualOriginalBookActiveMarks_from_compact_range_and_vertices
#print axioms actualOriginalBookVertexMarks_produceInitialFullStockMark
#print axioms actualOriginalBookVertexMarks_produceAllFullStockMarks
end CannasHarness.Chapter28ActualOriginalInitialBookMarkFromVertices
