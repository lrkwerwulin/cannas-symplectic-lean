import CannasHarness.Chapter30ActualRankOneOriginalReferenceCurvature

/-! Literal audit: the original proper rank-one compact
reference level with its true original action and quotient
has an actual period-one connection and same-base basic
curvature of the stated sign. No supplied connection,
curvature, lift, tube, or quotient geometry. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

noncomputable section
open Set Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRankOneReferenceAudit
open Ch30ActualFreeOriginalReduction Ch30ActualRankOneRechart Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30NativeChern Ch30BookCircle Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

section Local
variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [T2Space P] [CompactSpace P]
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)

theorem raw_actual_phase_differential_closed_and_log_independent
    (U : Set P) (hU : IsOpen U) (q : P→Circle) (hq : ContMDiffOn IP IC ∞ q U) :
    ∃ α : Form F P 1, α.IsSmoothOn U ∧ (∀ x∈U,Form.exteriorDerivative α x=0) ∧
      ∀ (V : Set P),IsOpen V→V⊆U→∀ f : P→ℝ,ContMDiffOn IP 𝓘(ℝ,ℝ) ∞ f V→
        EqOn (actualBookCircleExp∘f) q V→∀ x∈V,α x=bookNativeCechDifferential (E:=F) f x := by
  let α := bookNativePeriodOnePhaseDifferential U hU q hq
  exact ⟨α,book_native_period_one_phase_differential_smoothOn U hU q hq,
    book_native_period_one_phase_differential_closedOn U hU q hq,
    book_native_period_one_phase_differential_eq_log U hU q hq⟩
end Local

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IL" => 𝓘(ℝ,EL)
local notation "ID" => 𝓘(ℝ,D)
local instance actualReferenceAuditProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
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
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree

include hFree in
theorem raw_actual_proper_rank_one_reference_connection_and_signed_basic_curvature
    (hProper : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualRankOneOriginalRealCharts (I:=I)
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI := actual_free_original_quotient_t2 hμ c
    letI := actual_rank_one_original_reference_base_compact hμ c
      (hProper.isCompact_preimage (isCompact_singleton (x:=c)))
    ∃ (weights : BookNativeCechSmoothWeights (E:=EF) (Atlas).cover.opens)
      (α : Form EL L 1) (β : Form EF Q 2) (hβs : β.IsSmooth) (hβc : β.IsClosed),
      (∀ z : L,α z=∑ i∈weights.keys,weights.weight i (p z) • (Atlas).phaseDifferential i z) ∧
      α.IsSmooth ∧
      (∀ (g : G) (z : L) (v : EL),Form.eval₁ α (actualOriginalFreeLevelAction hμ c (g,z))
        ((show EL→L[ℝ]EL from mfderiv IL IL (fun y=>actualOriginalFreeLevelAction hμ c (g,y)) z) v)=
        Form.eval₁ α z v) ∧
      (∀ z : L,Form.eval₁ α z
        ((actualRankOneOriginalRealLevelAction hμ c hR).fundamental (1:ℝ) z)=1) ∧
      Form.exteriorDerivative α=Form.pullback p β ∧
      bookNativeIntegralCechComparison (E:=EF) (Atlas).chern=bookNativeNegativeCurvatureClass β hβs hβc := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actualRankOneOriginalRealCharts (I:=I)
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI := actual_free_original_quotient_t2 hμ c
  letI := actual_rank_one_original_reference_base_compact hμ c
    (hProper.isCompact_preimage (isCompact_singleton (x:=c)))
  obtain ⟨K⟩ := actual_rank_one_original_proper_reference_weighted_curvature hμ c hR hω hFree hProper
  refine ⟨K.weights,bookNativeWeightedPrincipalConnection Atlas K.weights,K.beta,K.beta_smooth,
    K.beta_closed,?_,K.alpha_smooth,?_,?_,K.derivative_eq_pullback,K.canonical_chern_eq_negative⟩
  · intro z
    change (∑ i∈K.weights.keys,(fun y=>K.weights.weight i (p y) • (Atlas).phaseDifferential i y) :
      Form EL L 1) z=_
    rw [Finset.sum_apply]
  · exact actual_rank_one_original_reference_connection_all_original_phases hμ c hR hω hFree K
  · exact actual_rank_one_original_reference_connection_unit_generator hμ c hR hω hFree K

#print axioms raw_actual_phase_differential_closed_and_log_independent
#print axioms raw_actual_proper_rank_one_reference_connection_and_signed_basic_curvature
end CannasHarness.Smooth.Ch30ActualRankOneReferenceAudit
