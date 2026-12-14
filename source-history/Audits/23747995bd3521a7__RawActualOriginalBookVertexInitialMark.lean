import CannasHarness.Chapter28ActualOriginalInitialBookMarkFromVertices

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalBookVertexInitialMark
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalBookActiveBasisFullPhase
open CannasHarness.Chapter28ActualOriginalInitialBookMarkFromVertices
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M] [CompactSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

variable (ψ : SmoothAction (CircleProductModel N) (N → Circle) E M) (p : M)
  (Ω : SymplecticForm E M) (μ : M → CircleProductModel N →L[ℝ] ℝ)
  (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
  (hEff : ∀ g : N → Circle, (∀ q : M, ψ.action g q = q) → g = 1)
  (hDim : finrank ℝ E = 2 * Fintype.card N)
  (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
local notation "P" => finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows

include ψ Ω hμ hω hEff hDim

/-- For this very book active basis, a member of the actual full
stabilizer has a unique literal phase. The data are not only an
abstract rank equality or an image into the identity component. -/
theorem raw_original_embedded_book_phase_unique {I J : Type} [Fintype I]
    (hImage : range (actualOriginalActiveFaceMoment μ) = P)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★)))
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (idx : I → F)
    (hIdx : ∀ i, idx i ∈ rows) (hRow : ∀ i, B (Sum.inl i) = normals (idx i))
    (hActive : ∀ i, actualOriginalActiveFaceMoment μ p (realIntegerLatticePoint (normals (idx i))) = bound (idx i))
    (hCover : ∀ f ∈ rows, actualOriginalActiveFaceMoment μ p (realIntegerLatticePoint (normals f)) = bound f →
      f ∈ range idx) :
    ∀ h : ψ.stabilizer p, ∃! t : I → Circle, actualMarkedActiveDiskMonomial B t = h.val := by
  obtain ⟨_hRange,χ,hχ⟩ := actualOriginalBookActiveBasis_fullStabilizerPhase ψ p Ω μ hμ hω hEff hDim
    normals bound rows hImage hConn B idx hIdx hRow hActive hCover
  intro h
  refine ⟨χ h,?_ ,?_⟩
  · exact (hχ (χ h)).symm.trans (congrArg Subtype.val (χ.symm_apply_apply h))
  · intro t ht
    apply χ.symm.injective
    rw [χ.symm_apply_apply]
    exact Subtype.ext ((hχ t).trans ht)

/-- A pointwise actual original book-coordinate fiber assumption
is transported to the identical native fiber. Initial and active
book marks at the chosen point are then derived from vertices. -/
theorem raw_original_mark_at_from_book_fiber_and_vertices
    (hImage : range (actualOriginalActiveFaceMoment μ) = P)
    (hc : IsPreconnected ((actualOriginalActiveFaceMoment μ) ⁻¹' {actualOriginalActiveFaceMoment μ p}))
    (hVertex : ∀ v ∈ Set.extremePoints ℝ P, ActualBookActiveIntegralMarkAt normals bound rows v) :
    ActualBookActiveIntegralMarkAt normals bound rows (actualOriginalActiveFaceMoment μ p) ∧
      ActualInitialFullStockMark ψ p := by
  have hf := actualFiniteBookReadout_fiber_eq_original μ (μ p)
  rw [← actualFiniteBookReadout_eq_nativePeriodEquiv μ p] at hf
  have hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★)) := hf ▸ hc
  exact actualOriginalBookVertexMarks_produceInitialFullStockMark ψ p Ω μ hμ hω hEff hDim
    normals bound rows hImage hConn hVertex

/-- This is the precise all-points input available to a later
comparison of originals, with the real fiber and vertex premises
shown. No global diffeomorphism is asserted by the test. -/
theorem raw_original_all_initial_marks_from_book_vertices
    (hImage : range (actualOriginalActiveFaceMoment μ) = P)
    (hConn : ∀ η ∈ range μ, IsPreconnected (μ ⁻¹' ({η} : Set D★)))
    (hVertex : ∀ v ∈ Set.extremePoints ℝ P, ActualBookActiveIntegralMarkAt normals bound rows v) :
    ∀ p : M, ActualInitialFullStockMark ψ p :=
  actualOriginalBookVertexMarks_produceAllFullStockMarks ψ Ω μ hμ hω hEff hDim
    normals bound rows hImage hConn hVertex

#print axioms raw_original_embedded_book_phase_unique
#print axioms raw_original_mark_at_from_book_fiber_and_vertices
#print axioms raw_original_all_initial_marks_from_book_vertices
end CannasHarness.RawActualOriginalBookVertexInitialMark
