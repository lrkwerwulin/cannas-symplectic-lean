import CannasHarness.Chapter30ActualPrincipalPhysicalTopTensor
import CannasHarness.Chapter30ActualRankOneOriginalReferenceFiberIntegrals

/-! The actual physical-time frame on the same original free
rank-one reference principal bundle. The dimension equality
comes from its genuine native principal product diffeomorphism,
not from a postulated horizontal/vertical decomposition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar
open Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow Ch30ActualReferenceTopFrame
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "N" => actualFreeReducedHalfDimension I n
local notation "EF" => RealCoordinates (2*N)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D)
local instance originalReferenceTopFrameProduct : ChartedSpace D G := standardCircleProductChartedSpace I
local instance originalReferenceTopFrameProductManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hω : ψ.IsSymplectic w) (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
include hω hFree
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "CData" => BookNativeStockWeightedReferenceCurvature Atlas

theorem actual_rank_one_reference_dp_kills_actual_vertical (z : L) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    (show EL→L[ℝ]EF from mfderiv IL IF p z) (bookNativePrincipalVertical Act z)=0 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  exact book_native_projection_jet_kills_vertical
    (actual_original_free_principal_projection_smooth hμ c hω hR hFree)
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR) z

include hR in
theorem actual_rank_one_reference_level_finrank (q : Q) :
    Module.finrank ℝ EL=1+Module.finrank ℝ EF := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
  have hq : q∈(P.val.openImage:Set Q) := by
    rw [←P.chart_source]
    exact actual_free_original_quotient_patchAt_mem hμ c hω hR hFree q
  let T := P.principalDiffeomorph hR hω hFree
  let x : G×P.val.openImage := (1,⟨q,hq⟩)
  have h := (T.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (D×EF)=Module.finrank ℝ EL at h
  have hD := (actualRankOneMarkedRealLinearEquiv (I:=I)).toLinearEquiv.finrank_eq
  rw [Module.finrank_self] at hD
  rw [Module.finrank_prod,hD] at h
  exact h.symm

theorem actual_rank_one_reference_physical_jet_full :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (_ : CData) (i : (Atlas).cover.Index) (g : Circle) (q : Q),q∈(Atlas).cover.opens i→
      Bijective (bookNativePrincipalPhysicalJet Atlas i g q) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro K i g q hq
  exact book_native_physical_jet_full_frame Atlas
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR)
    (actual_rank_one_reference_level_finrank hμ c hR hω hFree q) i g q hq
    (bookNativeWeightedPrincipalConnection Atlas K.weights) K.alpha_period_one

theorem actual_rank_one_reference_top_tensor_splits :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (K : CData) (i : (Atlas).cover.Index) (g : Circle) (q : Q),q∈(Atlas).cover.opens i→
      ∀ Ω : Form EF Q (2*N),
        (bookNativePrincipalHorizontalTopTensor p (bookNativeWeightedPrincipalConnection Atlas K.weights)
          Ω (bookNativeTranslatedSection Atlas i g q)).compContinuousLinearMap
          (bookNativePrincipalPhysicalJet Atlas i g q)=
            bookNativeOneWedge (ContinuousLinearMap.fst ℝ ℝ EF)
              ((Ω q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ EF)) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro K i g q hq Ω
  have hE : Module.finrank ℝ EF=2*N := finrank_euclideanSpace_fin
  exact book_native_principal_horizontal_top_tensor_full Atlas
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR) hE i g q hq
    (bookNativeWeightedPrincipalConnection Atlas K.weights) K.alpha_period_one Ω

#print axioms actual_rank_one_reference_dp_kills_actual_vertical
#print axioms actual_rank_one_reference_level_finrank
#print axioms actual_rank_one_reference_physical_jet_full
#print axioms actual_rank_one_reference_top_tensor_splits
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
