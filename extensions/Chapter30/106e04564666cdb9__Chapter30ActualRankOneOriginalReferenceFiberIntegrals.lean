import CannasHarness.Chapter30ActualRankOneOriginalReferenceCurvature
import CannasHarness.Chapter30ActualNativePrincipalFiberHaarIntegral

/-! Specialization to the very same original compact
free rank-one reference level, true principal quotient,
and the previously constructed weighted connection.
No signed coupling tube is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000

noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualRankOneRechart Ch30BookCircle Ch30NativeChern Ch30ActualPhaseHaar
open Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow
open CannasHarness.Chapter29StandardCircleProductManifold
open scoped Ch30ActualPhaseHaar

variable {I : Type} [Fintype I] [Unique I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IL" => 𝓘(ℝ,EL)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance originalReferenceFiberProductCharts : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c hR
local notation "Orbit" => bookNativeStockPeriodOrbit Act

theorem actual_rank_one_original_reference_stock_projection_invariant :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ∀ (g : Circle) (z : L),p ((Act).action g z)=p z := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  intro g z
  rw [actual_rank_one_original_reference_stock_action hμ c hR g z]
  exact actual_original_free_level_action_class hμ c ((fun _ : I=>g),z)

theorem actual_rank_one_original_reference_period_orbit_eq (z : L) (t : ℝ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    Orbit z t=actualOriginalFreeLevelAction hμ c ((fun _ : I=>actualBookCircleExp t),z) := rfl

theorem actual_rank_one_original_reference_period_orbit_same_base (z : L) (t : ℝ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    p (Orbit z t)=p z := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  exact book_native_stock_orbit_preserves_base
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR) z t

variable [T2Space M] (hω : ψ.IsSymplectic w)
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
include hω hFree
local notation "Atlas" => actualRankOneOriginalReferenceStockAtlas hμ c hR hω hFree
local notation "CData" => BookNativeStockWeightedReferenceCurvature Atlas

theorem actual_rank_one_original_reference_period_orbit_bijOn (z : L) (a : ℝ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    BijOn (Orbit z) (Ico a (a+1)) (p⁻¹' {p z}) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  exact (Atlas).period_orbit_bijOn_fiber
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR) z a

theorem actual_rank_one_original_reference_connection_line_integral :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (K : CData) (z : L) (a b : ℝ),
      (∫ t in a..b,bookNativeStockOrbitAlphaIntegrand Act z (bookNativeWeightedPrincipalConnection Atlas K.weights) t)=b-a := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro K z a b
  exact book_native_stock_orbit_alpha_line_integral Act z (bookNativeWeightedPrincipalConnection Atlas K.weights) K.alpha_period_one a b

section Measured
local instance actualOriginalReferenceFiberMeasurableSpace :
    MeasurableSpace (ActualNativeFixedLevel μ c) := borel (ActualNativeFixedLevel μ c)
local instance actualOriginalReferenceFiberBorelSpace :
    BorelSpace (ActualNativeFixedLevel μ c) := ⟨rfl⟩

theorem actual_rank_one_original_reference_fiber_section_haar_overlap :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (i j : (Atlas).cover.Index) (q : Q),q∈(Atlas).cover.opens i→q∈(Atlas).cover.opens j→
      bookNativeStockFiberHaar Act ((Atlas).sec i q)=bookNativeStockFiberHaar Act ((Atlas).sec j q) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  exact (Atlas).fiber_haar_sections_overlap
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR)

theorem actual_rank_one_original_reference_weighted_fiber_integral
    (f : L→ℝ) (hf : Measurable f) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    ∀ (K : CData) (i : (Atlas).cover.Index) (q : Q),q∈(Atlas).cover.opens i→∀ (z : L),p z=q→∀ a : ℝ,
      (∫ t in a..a+1,f (Orbit z t)*bookNativeStockOrbitAlphaIntegrand Act z (bookNativeWeightedPrincipalConnection Atlas K.weights) t)=
        ∫ g,f ((Act).action g ((Atlas).sec i q)) ∂actualUnitPeriodCircleMeasure := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  intro K i q hqi z hz a
  exact (Atlas).weighted_line_integral_eq_same_base_section
    (actual_rank_one_original_reference_stock_projection_invariant hμ c hR)
    i q hqi z hz (bookNativeWeightedPrincipalConnection Atlas K.weights) K.alpha_period_one f hf a
end Measured

#print axioms actual_rank_one_original_reference_stock_projection_invariant
#print axioms actual_rank_one_original_reference_period_orbit_eq
#print axioms actual_rank_one_original_reference_period_orbit_same_base
#print axioms actual_rank_one_original_reference_period_orbit_bijOn
#print axioms actual_rank_one_original_reference_connection_line_integral
#print axioms actual_rank_one_original_reference_fiber_section_haar_overlap
#print axioms actual_rank_one_original_reference_weighted_fiber_integral
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
