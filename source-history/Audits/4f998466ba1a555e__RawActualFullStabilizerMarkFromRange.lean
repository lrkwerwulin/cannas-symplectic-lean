import CannasHarness.Chapter28ActualOriginalBookMarkFromActiveRank

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold
namespace RawActualFullStabilizerMarkFromRange
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
open CannasHarness.Chapter28ActualOriginalBookMarkFromActiveRank
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N I J E M : Type} [Fintype N] [Fintype I]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "C" => (I → Circle)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem actual_raw_original_iff_fixes_supplies_mark [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (ψ : SmoothAction D G E M) (p : M) (B : Basis (I ⊕ J) ℤ (N → ℤ))
    (h : ∀ g : G, ψ.action g p = p ↔ ∃ t : C, actualMarkedActiveDiskMonomial B t = g) :
    ActualInitialFullStockMark ψ p ∧
      ∃ e : C ≃* ψ.stabilizer p,
        (∀ t : C, (e t).val = actualMarkedActiveDiskMonomial B t) ∧
        Continuous e ∧ Continuous e.symm := by
  have hRange : range (actualMarkedActiveDiskMonomial B) = (ψ.stabilizer p : Set G) := by
    ext g
    exact (h g).symm
  exact ⟨actualInitialFullStockMark_of_exact_range ψ p B hRange,
    actualActiveDiskMonomial_full_subgroup_equivalence (ψ.stabilizer p) B hRange⟩

theorem actual_raw_book_rank_bridge {F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
    (ψ : SmoothAction D G E M) (p : M)
    (Ω : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (fun x ↦ (μ x).comp
      (CannasHarness.Chapter28ActualStockPeriodExponentialJet.actualStockPeriodExponentialJet (K:=N))) =
      finiteHalfspacePolytope (fun f ↦ realIntegerLatticePoint (normals f)) bound rows)
    (hBook : ActualBookActiveIntegralMarkAt normals bound rows (actualOriginalActiveFaceMoment μ p))
    (hH : IsConnected (ψ.stabilizer p : Set G))
    (hRank : finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) ≤
      finrank ℝ (Submodule.span ℝ {x : N → ℝ | ∃ f ∈ rows,
        (actualOriginalActiveFaceMoment μ p) (realIntegerLatticePoint (normals f)) = bound f ∧
          realIntegerLatticePoint (normals f) = x})) :
    ActualInitialFullStockMark ψ p :=
  actualInitialFullStockMark_of_book_active_reverse_rank ψ p Ω μ hμ normals bound rows
    hImage hBook hH hRank

#print axioms actual_raw_book_rank_bridge
#print axioms actual_raw_original_iff_fixes_supplies_mark
end RawActualFullStabilizerMarkFromRange
