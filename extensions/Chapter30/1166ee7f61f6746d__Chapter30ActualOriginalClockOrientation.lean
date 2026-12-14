import CannasHarness.Chapter30ActualClockReferenceOrientation
import CannasHarness.Chapter30ActualOriginalFreeReferenceDH

/-! The actual original free regular quotient family preserves the
reference orientation when transported by the same true transverse
orbit diffeomorphisms. No other diffeomorphism or Moser comparison
is chosen. The joint smooth descendant is the already proved Gamma. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30NativeVolume Ch30ActualTopWedge Ch30FiniteCoverVolume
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
local instance actualNativeOriginalClockOrientationCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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

def actualRankOneOriginalClockTransportedSymplectic (C : CFlow) (t : Clock(C)) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    SymplecticForm EF Q := by
  let a := level(t.val)
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
  let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
  exact actualNativeLocalDiffPullbackSymplectic e e.isLocalDiffeomorph Wt

theorem actual_rank_one_original_clock_transported_orientation (C : CFlow) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    ∀ (K0 : Curv) (Γ : Form (EF×ℝ) (BaseBand(C)) 2),
      Γ.IsSmooth →
      Form.pullback (E:=EL×ℝ) (actualNativeStockClockProjection π C.bump.rIn) Γ=
        actualRankOneOriginalBasicTubeForm hμ c rOK hω hFree C K0 →
      ∀ (t : Clock(C)) (q : Q),
        let a := level(t.val)
        letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
        letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
        let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
        let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
        let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
        0<actualOrientedTopRatio W0
          (Form.pullback e (actualOriginalSmoothSymplecticVolume Wt)) q := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  intro K0 Γ hΓs hΓ
  let W := actualRankOneOriginalClockTransportedSymplectic hμ c hω hFree C
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  have hForm (t : Clock(C)) :
      (W t).form=Form.pullback (E:=EF) (actualNativeClockSection t) Γ-t.val • K0.beta := by
    have h := actual_rank_one_original_fixed_clock_reduced_form hμ c rOK hω hFree C t K0 Γ hΓ
    change Form.pullback (E:=EF) (actualNativeClockSection t) Γ=(W t).form+t.val • K0.beta at h
    rw [h]
    abel
  let t₀ := bookNativeBandZero C.bump.rIn C.bump.rIn_pos
  have hZero : (W t₀).form=W0.form := by
    rw [hForm,actual_rank_one_original_fixed_clock_reference_form hμ c rOK hω hFree C K0 Γ hΓ]
    change W0.form-0 • K0.beta=W0.form
    rw [zero_smul,sub_zero]
  have hpos := actual_clock_native_volume_ratio_positive C.bump.rIn_pos W0 Γ hΓs K0.beta W hForm hZero
  intro t q
  let a := level(t.val)
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  let v := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
  have he : IsSymplectomorphism (W t) v e := rfl
  change 0<actualOrientedTopRatio W0
    (Form.pullback e (actualOriginalSmoothSymplecticVolume v)) q
  rw [actual_original_symplectomorphism_preserves_normalized_top_volume (W t) v e he]
  exact hpos t q

#print axioms actualRankOneOriginalClockTransportedSymplectic
#print axioms actual_rank_one_original_clock_transported_orientation
end CannasHarness.Smooth.Ch30ActualBasicBand
