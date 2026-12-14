import CannasHarness.Chapter30ActualRankOneOriginalReferenceTopBorel

/-! Literal independent checks: actual original p kills its
vertical direction; the true complete physical jet preserves
the signed reference wedge coefficient. Native local chart
integration gives the already constructed reduced mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualReferenceTopAudit
open Ch30ActualFreeOriginalReduction Ch30ActualRankOneRechart Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30NativeChern Ch30BookCircle Ch30ActualPhaseHaar Ch30ActualReferenceTopFrame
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
local instance referenceTopAuditProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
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

theorem raw_actual_original_vertical_and_signed_top_frame
    (hProper : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∃ K : CData,
      (∀ z : L,(show EL→L[ℝ]EF from mfderiv IL IF p z) (bookNativePrincipalVertical Act z)=0) ∧
      ∀ (i : (Atlas).cover.Index) (g : Circle) (q : Q),q∈(Atlas).cover.opens i→
        Bijective (bookNativePrincipalPhysicalJet Atlas i g q) ∧
        ∀ (Ω : Form EF Q (2*N)) (v : Fin (2*N)→EF),
          bookNativePrincipalHorizontalTopTensor p
            (bookNativeWeightedPrincipalConnection Atlas K.weights) Ω (bookNativeTranslatedSection Atlas i g q)
            (Fin.cons (bookNativePrincipalPhysicalJet Atlas i g q (1,0))
                (fun j=>bookNativePrincipalPhysicalJet Atlas i g q (0,v j)))=Ω q v := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  obtain ⟨K⟩ := actual_rank_one_original_proper_reference_weighted_curvature hμ c hR hω hFree hProper
  refine ⟨K,actual_rank_one_reference_dp_kills_actual_vertical hμ c hR hω hFree,?_⟩
  intro i g q hq
  refine ⟨actual_rank_one_reference_physical_jet_full hμ c hR hω hFree K i g q hq,?_⟩
  intro Ω v
  exact book_native_principal_horizontal_top_tensor_coefficient Atlas
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR)
      i g q hq (bookNativeWeightedPrincipalConnection Atlas K.weights) K.alpha_period_one Ω v

variable [SecondCountableTopology M]
theorem raw_actual_original_borel_top_piece_is_reduced_mass
    (hProper : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∃ K : CData,∀ (i : (Atlas).cover.Index) (g : Circle) (b : Q) (a : ℝ) (V : Set EF),
      MeasurableSet V→V⊆(chartAt EF b).target→
      ((chartAt EF b).symm '' V)⊆(Atlas).cover.opens i→
      (∫⁻ x in Ioc a (a+1)×ˢ V,ENNReal.ofReal |actualRankOneReferenceTopCoefficient hμ c hR hω hFree
        K i g b x.1 x.2| ∂((volume:Measure ℝ).prod (volume:Measure EF)))=
          (actualFreeOriginalReducedLiouville hμ c hω hR hFree).measure ((chartAt EF b).symm '' V) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  obtain ⟨K⟩ := actual_rank_one_original_proper_reference_weighted_curvature hμ c hR hω hFree hProper
  exact ⟨K,actual_rank_one_reference_borel_top_piece_eq_reduced hμ c hR hω hFree K⟩

#print axioms raw_actual_original_vertical_and_signed_top_frame
#print axioms raw_actual_original_borel_top_piece_is_reduced_mass
end CannasHarness.Smooth.Ch30ActualReferenceTopAudit
