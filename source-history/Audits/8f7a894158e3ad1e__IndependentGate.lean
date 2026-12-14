import CannasHarness.Chapter30ActualRankOneOriginalReferenceFiberIntegrals

/-! Literal independent checks of the same original proper
reference level, actual positive trajectory with no repeated
points during a true half-open period, and the section-based
Borel integral on its actual quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualRankOneFiberIntegralAudit
open Ch30ActualFreeOriginalReduction Ch30ActualRankOneRechart Ch30ActualCrossWindow
open Ch30ActualSliceLevelAtlas Ch30NativeChern Ch30BookCircle Ch30ActualPhaseHaar
open Ch30ActualPhaseCoarea
open CannasHarness.Chapter29StandardCircleProductManifold
open scoped Ch30ActualPhaseHaar

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance originalFiberAuditProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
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
local notation "Γ" => (fun (z : L) (t : ℝ)=>
  actualOriginalFreeLevelAction hμ c ((fun _ : I=>actualBookCircleExp t),z))

theorem raw_proper_original_reference_every_fiber_unit_period
    (hProper : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∃ K : CData, Surjective p ∧ ∀ (q : Q) (z : L),p z=q→
      Γ z 0=z ∧ ContMDiff IR IL ∞ (Γ z) ∧ (∀ t,p (Γ z t)=q) ∧
      BijOn (Γ z) (Ico 0 1) (p⁻¹' {q}) ∧
      ∀ a : ℝ,(∫ t in a..a+1, Form.eval₁ (bookNativeWeightedPrincipalConnection Atlas K.weights) (Γ z t)
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (Γ z) t) 1))=1 := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  obtain ⟨K⟩ := actual_rank_one_original_proper_reference_weighted_curvature hμ c hR hω hFree hProper
  refine ⟨K,(actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective,?_⟩
  intro q z hz
  have h0 := book_native_stock_period_orbit_at_zero Act z
  have hsm := book_native_stock_period_orbit_smooth Act z
  refine ⟨h0,hsm,fun t=>(actual_rank_one_original_reference_period_orbit_same_base hμ c hR z t).trans hz,?_,?_⟩
  · have h := actual_rank_one_original_reference_period_orbit_bijOn hμ c hR hω hFree z 0
    rw [hz,zero_add] at h
    exact h
  · intro a
    have h := actual_rank_one_original_reference_connection_line_integral hμ c hR hω hFree K z a (a+1)
    have hLen : a+1-a=1 := by ring
    rw [hLen] at h
    exact h

section Measured
local instance actualReferenceFiberRawMeasurableSpace :
    MeasurableSpace (ActualNativeFixedLevel μ c) := borel (ActualNativeFixedLevel μ c)
local instance actualReferenceFiberRawBorelSpace :
    BorelSpace (ActualNativeFixedLevel μ c) := ⟨rfl⟩

theorem raw_actual_original_weighted_fiber_integral_in_quotient_patch
    (f : L→ℝ) (hf : Measurable f) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    (∀ (i j : (Atlas).cover.Index) (q : Q),q∈(Atlas).cover.opens i→q∈(Atlas).cover.opens j→
      bookNativeStockFiberHaar Act ((Atlas).sec i q)=bookNativeStockFiberHaar Act ((Atlas).sec j q)) ∧
    ∀ (K : CData) (i : (Atlas).cover.Index) (q : Q),q∈(Atlas).cover.opens i→∀ (z : L),p z=q→∀ a : ℝ,
      (∫ t in a..a+1,f (Γ z t)*Form.eval₁ (bookNativeWeightedPrincipalConnection Atlas K.weights) (Γ z t)
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (Γ z) t) 1))=
        ∫ g,f (actualOriginalFreeLevelAction hμ c ((fun _ : I=>g),(Atlas).sec i q)) ∂actualUnitPeriodCircleMeasure :=
  ⟨actual_rank_one_original_reference_fiber_section_haar_overlap hμ c hR hω hFree,
    actual_rank_one_original_reference_weighted_fiber_integral hμ c hR hω hFree f hf⟩
end Measured

#print axioms raw_proper_original_reference_every_fiber_unit_period
#print axioms raw_actual_original_weighted_fiber_integral_in_quotient_patch
end CannasHarness.Smooth.Ch30ActualRankOneFiberIntegralAudit
