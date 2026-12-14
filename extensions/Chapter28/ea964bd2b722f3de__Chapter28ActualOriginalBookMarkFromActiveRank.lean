import CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan
import CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalBookMarkFromActiveRank
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualFullStabilizerMarkFromPeriodSpan

variable {F N : Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)
local notation "Qₙ" => (D →L[ℝ] ℝ)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- A mark read from the original finite inequalities supplies their
entire actual active span, not merely a subset of its normals. -/
theorem actualBookMarkedColumns_eq_literal_active_span
    {I J : Type} [Fintype I] (B : Basis (I ⊕ J) ℤ (N → ℤ))
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F) (v : Q)
    (idx : I → F) (hIdx : ∀ i, idx i ∈ rows)
    (hRow : ∀ i, B (Sum.inl i) = normals (idx i))
    (hActive : ∀ i, v (realIntegerLatticePoint (normals (idx i))) = bound (idx i))
    (hCover : ∀ f ∈ rows, v (realIntegerLatticePoint (normals f)) = bound f → f ∈ range idx) :
    actualActiveAmbientPeriodSpan B =
      actualFiniteActiveNormalSpan (fun f ↦ realIntegerLatticePoint (normals f)) bound rows v := by
  unfold actualActiveAmbientPeriodSpan actualFiniteActiveNormalSpan
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨idx i,hIdx i,hActive i,congrArg realIntegerLatticePoint (hRow i).symm⟩
  · rintro ⟨f,hf,hvf,rfl⟩
    obtain ⟨i,rfl⟩ := hCover f hf hvf
    exact ⟨i,congrArg realIntegerLatticePoint (hRow i)⟩

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- A genuine original-action mark from the literal finite book rows.
The known Hamiltonian forward rank inclusion is used. Only its
opposite numerical bound and original full-H connectedness are still
geometric hypotheses, not the abstract equivalence or its phase formula. -/
theorem actualInitialFullStockMark_of_book_active_reverse_rank
    (ψ : SmoothAction D G E M) (p : M)
    (Ω : SymplecticForm E M) (μ : M → Qₙ) (hμ : IsMomentMap ψ Ω μ)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hBook : ActualBookActiveIntegralMarkAt normals bound rows (actualOriginalActiveFaceMoment μ p))
    (hConnected : IsConnected (ψ.stabilizer p : Set G))
    (hReverseRank : finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) ≤
      finrank ℝ (actualFiniteActiveNormalSpan (fun f ↦ realIntegerLatticePoint (normals f))
        bound rows (actualOriginalActiveFaceMoment μ p))) :
    ActualInitialFullStockMark ψ p := by
  obtain ⟨B,idx,hIdx,hRow,hActive,hCover⟩ := hBook
  have hEq := actualBookMarkedColumns_eq_literal_active_span B normals bound rows
    (actualOriginalActiveFaceMoment μ p) idx hIdx hRow hActive hCover
  have hLe := actualOriginalFiniteActiveNormalSpan_le_fullStabilizer ψ p Ω μ hμ
    (fun f ↦ realIntegerLatticePoint (normals f)) bound rows hImage
  exact actualInitialFullStockMark_of_connected_periodSpan ψ p B hConnected
    (hEq.trans (Submodule.eq_of_le_of_finrank_le hLe hReverseRank))

#print axioms actualBookMarkedColumns_eq_literal_active_span
#print axioms actualInitialFullStockMark_of_book_active_reverse_rank
end CannasHarness.Chapter28ActualOriginalBookMarkFromActiveRank
