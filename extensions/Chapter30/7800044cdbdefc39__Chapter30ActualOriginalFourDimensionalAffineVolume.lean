import CannasHarness.Chapter30ActualOriginalClockOrientation
import CannasHarness.Chapter30ActualSurfaceReducedAffineVolume
import CannasHarness.Chapter30ActualFreeOriginalReducedLiouville

/-! Cannas p203:b004--005 for genuine four-dimensional proper
Hamiltonian circle actions free at the original reference level.
The same actual reduced Liouville measure, reference curvature,
transverse reduced diffeomorphism and fixed-clock exact correction
are used throughout. The sign is proved, not supplied. -/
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

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*2)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*2)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*2)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K 2)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeOriginalCircle4VolumeCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*2)) M}
  {w : SymplecticForm (RealCoordinates (2*2)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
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

private theorem actual_circle_four_dimensional_reduced_half :
    actualFreeReducedHalfDimension K 2=1 := by
  have h1 : Module.finrank ℝ (CircleProductModel K)=1 :=
    ((actualRankOneMarkedRealLinearEquiv (I:=K)).toLinearEquiv.finrank_eq).trans
      (Module.finrank_self ℝ)
  change 2-Module.finrank ℝ (CircleProductModel K)=1
  rw [h1]

private theorem actual_circle_four_dimensional_top_degree :
    2=2*actualFreeReducedHalfDimension K 2 := by
  rw [actual_circle_four_dimensional_reduced_half (K:=K)]

local notation "degr" => actual_circle_four_dimensional_top_degree (K:=K)

variable [SecondCountableTopology M]

/-- The original actual reduced total volume equals the integral of
the normalized affine curvature polynomial on the same reference
quotient. In real dimension four this is the genuine first power,
with reference mass and negative curvature slope explicitly given. -/
theorem exists_actual_rank_one_original_four_dimensional_affine_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∃ (C : CFlow) (K0 : Curv), ∀ t : Clock(C),
      let a := level(t.val)
      letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
      letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
      letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
      letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
      let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
      (ηt.measure univ).toReal=
        actualOrientedTopIntegral W0 η0 (actualFormDegreeCast degr (W0.form-t.val • K0.beta)) ∧
      (ηt.measure univ).toReal=
        (η0.measure univ).toReal-t.val *
          actualOrientedTopIntegral W0 η0 (actualFormDegreeCast degr K0.beta) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : CompactSpace Q := actual_rank_one_original_reference_base_compact hμ c
    (hP.isCompact_preimage (isCompact_singleton (x:=c)))
  letI : T2Space Q := actual_free_original_quotient_t2 hμ c
  let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
  let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
  obtain ⟨C,K0,Γ,⟨hΓs,hΓc,hΓ⟩,_⟩ :=
    exists_actual_rank_one_original_proper_basic_tube hμ c rOK hω hFree hP
  refine ⟨C,K0,?_⟩
  intro t
  let a := level(t.val)
  let N := ActualOriginalLiteralMomentOrbitSpace μ hμ a
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  letI : CompactSpace N := actual_rank_one_original_reference_base_compact hμ a
    (hP.isCompact_preimage (isCompact_singleton (x:=a)))
  let v := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
  let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
  let e := actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c rOK hFree C t
  let θ := actualNativeClosedClockPrimitive t Γ
  have hEx := actual_rank_one_original_flow_layer_exact_difference hμ c rOK hω hFree C t
    K0 Γ hΓs hΓc hΓ
  have hO := actual_rank_one_original_clock_transported_orientation hμ c hω hFree C K0 Γ hΓs hΓ t
  have hVol := actual_half_one_volume_affine_of_exact_and_orientation
    (actual_circle_four_dimensional_reduced_half (K:=K)) degr W0 v η0 ηt e
    K0.beta K0.beta_smooth t.val θ hEx.1 hEx.2 (fun q=>(hO q).le)
  exact ⟨hVol,hVol.trans (actual_half_one_affine_oriented_integral
    (actual_circle_four_dimensional_reduced_half (K:=K)) degr W0 η0 K0.beta K0.beta_smooth t.val)⟩

#print axioms exists_actual_rank_one_original_four_dimensional_affine_volume
end CannasHarness.Smooth.Ch30ActualBasicBand
