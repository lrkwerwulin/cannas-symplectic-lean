import CannasHarness.Chapter30ActualRankOneOriginalBasicTube
import CannasHarness.Chapter30ActualNativeBasicTwoFormDescent

/-! The actual basic closed correction descends to the same native
original regular reduced quotient crossed with the very same open
clock. The canonical chart/phase atlas is the literal product, and
uniqueness is an actual injectivity statement on native forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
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
local instance actualNativeDescentCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas

/-- The only projection used in descent is the unchanged original
orbit-class map in the first factor, with the literal time in the second. -/
theorem actual_rank_one_original_basic_tube_descended (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ K0 : Curv,
    ∃! Γ : Form (EF×ℝ) (BaseBand(C)) 2, Γ.IsSmooth ∧ Γ.IsClosed ∧
      Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
        actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actual_original_regular_level_isManifold hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  intro K0
  let PAtlas := actualNativeStockClockAtlas Atlas C.bump.rIn
  let Ω := actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0
  obtain ⟨hs,hc,hV,hI⟩ := actual_rank_one_original_basic_closed_tube hμ c hR hω hFree C K0
  obtain ⟨Γ,hΓs,hΓc,hΓ⟩ := actual_native_stock_basic_two_form_descends PAtlas Ω hs hc hI hV
  refine ⟨Γ,⟨hΓs,hΓc,hΓ⟩,?_⟩
  intro Θ hΘ
  exact actual_native_stock_basic_pullback_injective PAtlas 2 (hΘ.2.2.trans hΓ.symm)

/-- At the honest proper/free original hypotheses both the connection
and the band are constructed. The statement uses the actual signed
correction for that very pair, not an unspecified basic extension. -/
theorem exists_actual_rank_one_original_proper_basic_tube (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∃ C : CFlow, ∃ K0 : Curv,
      ∃! Γ : Form (EF×ℝ) (BaseBand(C)) 2, Γ.IsSmooth ∧ Γ.IsClosed ∧
        Form.pullback (E:=EL×ℝ) (fun x : Band(C)=>(π x.1,x.2)) Γ=
          actualRankOneOriginalBasicTubeForm hμ c hR hω hFree C K0 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  obtain ⟨B⟩ := exists_actual_rank_one_original_proper_free_flow_tube hμ c hR hP hFree
  obtain ⟨K0⟩ := actual_rank_one_original_proper_reference_weighted_curvature hμ c hR hω hFree hP
  exact ⟨B.complete,K0,actual_rank_one_original_basic_tube_descended hμ c hR hω hFree B.complete K0⟩

#print axioms actual_rank_one_original_basic_tube_descended
#print axioms exists_actual_rank_one_original_proper_basic_tube
end CannasHarness.Smooth.Ch30ActualBasicBand
