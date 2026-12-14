import CannasHarness.Chapter28ActualOriginalNativeConnectedFullH
import CannasHarness.Chapter28ActualOriginalUnmarkedFiniteBookActiveFace
import CannasHarness.Chapter28ActualOriginalBookMarkFromActiveRank

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalBookActiveBasisFullPhase
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualOriginalBookMarkFromActiveRank
open CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan
open CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalNativeConnectedFullH
open CannasHarness.Chapter28ActualOriginalUnmarkedFiniteBookActiveFace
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

/-- Start from a genuine book active basis of the same literal
finite moment image, not from a mark of the original stabilizer.
The actual intrinsic supported span and the actual connected
full H reconcile the book active monomial with the entire original
embedded group. Continuity of both directions holds on this very
original subgroup, with the displayed basis B unchanged. -/
theorem actualOriginalBookActiveBasis_fullStabilizerPhase
    {I J : Type} [Fintype I] (ψ : SmoothAction D G E M) (p : M)
    (Ω : SymplecticForm E M) (μ : M → D★) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★)))
    (B : Basis (I ⊕ J) ℤ (N → ℤ)) (idx : I → F)
    (hIdx : ∀ i, idx i ∈ rows) (hRow : ∀ i, B (Sum.inl i) = normals (idx i))
    (hActive : ∀ i, actualOriginalActiveFaceMoment μ p (realIntegerLatticePoint (normals (idx i))) = bound (idx i))
    (hCover : ∀ f ∈ rows, actualOriginalActiveFaceMoment μ p (realIntegerLatticePoint (normals f)) = bound f →
      f ∈ range idx) :
    range (actualMarkedActiveDiskMonomial B) = (ψ.stabilizer p : Set G) ∧
      ∃ χ : (ψ.stabilizer p) ≃ₜ* (I → Circle),
        ∀ t : I → Circle, (χ.symm t).val = actualMarkedActiveDiskMonomial B t := by
  have hFull := actualOriginalFullStabilizer_isConnected_noMark ψ p Ω μ hμ hω hEff hToric
  have hSpan := (actualOriginalUnmarkedFiniteBook_activeSpan_supports ψ p Ω μ hμ hω hEff hToric
    _ bound rows hImage hConn).2.2.1
  have hBook := actualBookMarkedColumns_eq_literal_active_span B normals bound rows
    (actualOriginalActiveFaceMoment μ p) idx hIdx hRow hActive hCover
  have hRange : range (actualMarkedActiveDiskMonomial B) = (ψ.stabilizer p : Set G) :=
    actualActiveDiskMonomial_range_eq_connected_full_subgroup (ψ.stabilizer p)
      (actualSmoothStockStabilizer_isClosed ψ p) hFull B (hBook.trans hSpan)
  obtain ⟨e,he,heC,heInvC⟩ := actualActiveDiskMonomial_full_subgroup_equivalence (ψ.stabilizer p) B hRange
  let χ : (ψ.stabilizer p) ≃ₜ* (I → Circle) :=
    { toMulEquiv := e.symm
      continuous_toFun := heInvC
      continuous_invFun := heC }
  exact ⟨hRange,χ,he⟩

/-- The original comparison's mark is now derived at a genuine
attained value with its actual book active basis. It is not an
assumption on the original action or an equality of two stabilizers. -/
theorem actualOriginalInitialFullStockMark_of_bookActiveAt_noInitialMark
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) (μ : M → D★)
    (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set D★)))
    (hBook : ActualBookActiveIntegralMarkAt normals bound rows (actualOriginalActiveFaceMoment μ p)) :
    ActualInitialFullStockMark ψ p := by
  obtain ⟨B,idx,hIdx,hRow,hActive,hCover⟩ := hBook
  obtain ⟨_hRange,χ,hχ⟩ := actualOriginalBookActiveBasis_fullStabilizerPhase ψ p Ω μ hμ hω
    hEff hToric normals bound rows hImage hConn B idx hIdx hRow hActive hCover
  exact .ofMark B χ.toMulEquiv hχ

#print axioms actualOriginalBookActiveBasis_fullStabilizerPhase
#print axioms actualOriginalInitialFullStockMark_of_bookActiveAt_noInitialMark
end CannasHarness.Chapter28ActualOriginalBookActiveBasisFullPhase
