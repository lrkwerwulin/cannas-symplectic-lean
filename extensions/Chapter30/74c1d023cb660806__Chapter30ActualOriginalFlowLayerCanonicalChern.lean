import CannasHarness.Chapter30ActualOriginalFlowLayerChernClass
import CannasHarness.Chapter30ActualNativeChernAffineClass

/-! Actual ordinary H² of the reference and neighboring quotients.
The original physical diffeomorphism induces the real cohomology
identification, and the real Chern correction uses the original period-one bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeCanonicalChernLayerCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (show RealCoordinates (2*n)→L[ℝ]
    (CircleProductModel K→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ x.val))
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

local notation "H2" => BookNativeOrdinaryH2 (E:=EF) (B:=Q)

/-- The ordinary real image of the canonical integral class of the
same original principal bundle. Compactness is obtained from the
actual proper moment map, with the literal original orbit topology. -/
def actualRankOneOriginalBookRealChern (hP : IsProperMap μ) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    H2 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actual_free_original_quotient_t2 hμ c
  have hc : IsCompact {x : M | μ x=c} := hP.isCompact_preimage isCompact_singleton
  letI := actual_rank_one_original_reference_base_compact hμ c hc
  exact bookNativeIntegralCechComparison (E:=EF) (B:=Q) (Atlas).chern

theorem actual_rank_one_original_book_real_chern_neg (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ K0 : Curv, actualRankOneOriginalBookRealChern hμ c hR hω hFree hP=
      -bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm K0.beta K0.beta_smooth K0.beta_closed) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actual_free_original_quotient_t2 hμ c
  have hc : IsCompact {x : M | μ x=c} := hP.isCompact_preimage isCompact_singleton
  letI := actual_rank_one_original_reference_base_compact hμ c hc
  intro K0
  change bookNativeIntegralCechComparison (E:=EF) (B:=Q) (Atlas).chern=_
  exact K0.canonical_chern_eq_negative.trans
    (book_native_negative_curvature_class_neg K0.beta K0.beta_smooth K0.beta_closed)

/-- Genuine original ordinary real H² statement at every actual
nearby level of the fixed native reference band, with the canonical
integral Chern class sent to ordinary real H² with the book sign. -/
theorem actual_rank_one_original_flow_layer_chern_class (hP : IsProperMap μ) (C : CFlow) (t : Clock(C)) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Γ.IsSmooth → Γ.IsClosed →
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 →
      let a := level(t.val)
      letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
      letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
      bookNativeOrdinaryH2Diffeomorph (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t)
        (actualNativeSymplecticH2Class (actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)))=
        actualNativeSymplecticH2Class (actualFreeOriginalReducedSymplectic hμ c hω hR hFree)+
          t.val • actualRankOneOriginalBookRealChern hμ c hR hω hFree hP := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0 Γ hΓs hΓc hΓ
  let A : H2 := actualNativeSymplecticH2Class (actualFreeOriginalReducedSymplectic hμ c hω hR hFree)
  let B : H2 := bookNativeOrdinaryH2Class
    (bookNativeClosedTwoFromForm K0.beta K0.beta_smooth K0.beta_closed)
  have hs : actualRankOneOriginalBookRealChern hμ c hR hω hFree hP=-B :=
    actual_rank_one_original_book_real_chern_neg hμ c hR hω hFree hP K0
  have hAB : A-t.val • B=A+t.val • actualRankOneOriginalBookRealChern hμ c hR hω hFree hP := by
    rw [hs,smul_neg,sub_eq_add_neg]
  exact (actual_rank_one_original_flow_layer_ordinary_h2_affine hμ c hR hω hFree C t K0 Γ hΓs hΓc hΓ).trans hAB

#print axioms actualRankOneOriginalBookRealChern
#print axioms actual_rank_one_original_book_real_chern_neg
#print axioms actual_rank_one_original_flow_layer_chern_class
end CannasHarness.Smooth.Ch30ActualBasicBand
