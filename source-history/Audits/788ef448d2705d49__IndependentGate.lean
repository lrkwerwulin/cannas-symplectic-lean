import CannasHarness.Chapter30ActualSaturatedSplitClockPushforward

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualSaturatedSplitRaw
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseCoarea
open Ch30ActualPhaseHaar Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] {B X M : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n m : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
local notation "EU" => RealCoordinates (2*m)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  (W : ActualNativeMomentWindow ψ B X)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(CircleProductModel I→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)) X
      ((CircleProductModel I→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)) ∞)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {J : Type*} [Fintype J] [DecidableEq J]
  (d : Basis J ℝ (ActualStandardLevelCoordinates B (CircleProductModel I→L[ℝ]ℝ)))

omit [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X] in
include hμ hFirst in
/-- Exact complete inverse image for every clock test, in literal
split coordinates and the entire original phase torus. -/
theorem raw_actual_saturated_clock_complete_preimage
    (A : Set M) (hInv : ∀ g : G,∀ x∈A,ψ.action g x∈A)
    (hSplit : W.slice ⁻¹' A⊆a.source) (V : Set TD) :
    (fun y : G×Z=>(y.1,a.symm y.2)) '' ((univ:Set G) ×ˢ
      {z : Z | z∈a.target ∧ W.slice (a.symm z)∈A ∧ z.1∈V}) =
          (μ∘W.ambient) ⁻¹' V ∩ W.ambient ⁻¹' A := by
  have he : {z : Z | z∈a.target ∧ W.slice (a.symm z)∈A ∧ z.1∈V} =
      actualCoareaSaturatedCoordinates W a A ∩ (Prod.fst : Z→TD) ⁻¹' V := by
    ext z
    exact and_assoc.symm
  rw [he]
  exact actual_coarea_saturated_split_full_inverse_image_clock W a μ hμ hFirst A hInv hSplit V

variable [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace M] [BorelSpace M]

include hFirst in
theorem raw_actual_saturated_section_uses_canonical_native_beta
    (A : Set M) (hA : MeasurableSet A) (hSplit : W.slice ⁻¹' A⊆a.source)
    (c : TD) (hω : ψ.IsSymplectic w) (e : EU≃L[ℝ]KS) (p : W.Level μ c) (U : Opens (W.Level μ c))
    (hU : letI := W.levelChart μ c hμ hᵐ
      (U:Set (W.Level μ c))⊆(chartAt KS p).source) :
    letI := W.levelChart μ c hμ hᵐ
    letI := W.levelIsManifold μ c hμ hᵐ
    letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
    (actualCoareaCanonicalClockSectionMeasure W μ hμ hᵐ a hFirst d
       (actualCoareaSaturatedCoordinates W a A) c).restrict U =
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hᵐ W c) e p U).restrict
        {x : W.Level μ c | W.slice x.val∈A} := by
  have hC := actual_coarea_saturated_coordinates_borel W a A hA
  have h := actual_coarea_canonical_clock_section_restrict_eq W μ hμ hᵐ a hFirst d
     (actualCoareaSaturatedCoordinates W a A) hC c hω e p U hU
  rw [actual_coarea_saturated_clock_slice_image W μ a hFirst A hSplit c] at h
  exact h

variable [DecidableEq I] {H : Type*} [Group H] [Fintype H] [MulAction H ((I→Circle)×X)]
  (hCov : IsQuotientCoveringMap W.projection H) [SecondCountableTopology M] [LindelofSpace ((I→Circle)×X)]
  [MeasurableSpace ((I→Circle)×X)] [BorelSpace ((I→Circle)×X)]

include hFirst hCov in
/-- Exactly one nonzero finite degree, outside the actual
fixed-clock reduced integral, and the marked dual Haar clock. -/
theorem raw_actual_saturated_phase_normalized_clock_Borel
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (A : Set M) (hA : MeasurableSet A) (hAO : A⊆W.image)
    (hInv : ∀ g : G,∀ x∈A,ψ.action g x∈A)
    (hSplit : W.slice ⁻¹' A⊆a.source) (V : Set TD) (hV : MeasurableSet V) :
    Measure.map μ (η.measure.restrict A) V =
      ∫⁻ c in V,(Fintype.card H:ℝ≥0∞)⁻¹ *
        (∫⁻ z in {z : KS | (c,z)∈a.target ∧ W.slice (a.symm (c,z))∈A},
          actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d (c,z) ∂d.addHaar)
          ∂((actualCoareaContinuousDualBasis bᵖ).addHaar) := by
  rw [actual_original_saturated_split_clock_Borel_mass W a μ hμ hFirst d hCov
    η hω A hA hAO hInv hSplit V hV]
  apply setLIntegral_congr_fun hV
  intro c _
  have hC := actual_coarea_saturated_coordinates_borel W a A hA
  exact congrArg (fun r : ℝ≥0∞=>(Fintype.card H:ℝ≥0∞)⁻¹*r)
    (actual_coarea_canonical_clock_section_total W μ hμ hᵐ a hFirst d
      (actualCoareaSaturatedCoordinates W a A) hC inter_subset_left c)

#print axioms raw_actual_saturated_clock_complete_preimage
#print axioms raw_actual_saturated_section_uses_canonical_native_beta
#print axioms raw_actual_saturated_phase_normalized_clock_Borel
end CannasHarness.Smooth.Ch30ActualSaturatedSplitRaw
