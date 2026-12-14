import CannasHarness.Chapter30ActualOriginalRankOneFreeRegular

/-! Original p202:b005: the actual local proper-circle Chern
formula, with the true regular-level structure constructed from
the original freeness assumption, not from a supplied rank condition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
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
local instance actualNativeOriginalFreeReferenceDHCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w) (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)
local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation "Curv" => BookNativeStockWeightedReferenceCurvature Atlas
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "Band(" C ")" => L×Clock(C)
local notation:max "BaseBand(" C ")" => Q×Clock(C)
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- The book's local circle statement on the genuine original free
reference quotient and every actual near level. Actual closed Gamma
and the true reference principal bundle are constructed. Neither
reference rank, a chosen affine form, nor a Moser endpoint is input. -/
theorem exists_actual_rank_one_original_free_reference_DH (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∃ C : CFlow,
      ∃ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
        Γ.IsSmooth ∧ Γ.IsClosed ∧
        Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
          actualRankOneOriginalBasicTubeForm hμ c rOK hω hFree C K0 ∧
        actualRankOneOriginalBookRealChern hμ c rOK hω hFree hP=
          -bookNativeOrdinaryH2Class (bookNativeClosedTwoFromForm K0.beta K0.beta_smooth K0.beta_closed) ∧
        ∀ t : Clock(C),
          let a := level(t.val)
          letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
          letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
          let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
          let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
          let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
          let θ := actualNativeClosedClockPrimitive t Γ
          θ.IsSmooth ∧
          Form.pullback (E:=EF) e Wt.form=W0.form-t.val • K0.beta+Form.exteriorDerivative θ ∧
          bookNativeOrdinaryH2Diffeomorph e (actualNativeSymplecticH2Class Wt)=
            actualNativeSymplecticH2Class W0+t.val • actualRankOneOriginalBookRealChern hμ c rOK hω hFree hP := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  obtain ⟨C,K0,Γ,⟨hΓs,hΓc,hΓ⟩,_⟩ :=
    exists_actual_rank_one_original_proper_basic_tube hμ c rOK hω hFree hP
  refine ⟨C,K0,Γ,hΓs,hΓc,hΓ,actual_rank_one_original_book_real_chern_neg hμ c rOK hω hFree hP K0,?_⟩
  intro t
  have he := actual_rank_one_original_flow_layer_exact_difference hμ c rOK hω hFree C t K0 Γ hΓs hΓc hΓ
  exact ⟨he.1,he.2,actual_rank_one_original_flow_layer_chern_class hμ c rOK hω hFree hP C t K0 Γ hΓs hΓc hΓ⟩

#print axioms exists_actual_rank_one_original_free_reference_DH
end CannasHarness.Smooth.Ch30ActualBasicBand
