import CannasHarness.Chapter30ActualMarkedSplitCompleteMeasure
import CannasHarness.Chapter30ActualCanonicalClockSectionBeta

/-! On a truly G-saturated Borel original footprint whose
whole slice fits in one actual split, the original moment
pushforward has the exactly normalized fixed-clock beta
density. The actual finite covering divisor is applied once,
to the full product preimage; partial sheets are not divided. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure Module
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualCoverLiouville Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] {B X M : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "Z" => (TD×KS)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,B)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "Hᵖ" => (haarMeasure (⊤ : PositiveCompacts (I→Circle)))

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
  [DecidableEq I] {H : Type*} [Group H] [Fintype H] [MulAction H ((I→Circle)×X)]
  (hCov : IsQuotientCoveringMap W.projection H)
  [SecondCountableTopology M] [LindelofSpace ((I→Circle)×X)]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace ((I→Circle)×X)] [BorelSpace ((I→Circle)×X)]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

include hμ hFirst in
def actualCoareaSaturatedSplitClockMass (A : Set M) (c : TD) : ℝ≥0∞ :=
  letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
  actualCoareaCanonicalClockSectionMeasure W μ hμ hᵐ a hFirst d
    (actualCoareaSaturatedCoordinates W a A) c univ

include hCov hμ hFirst in
/-- Exact original restricted pushforward in one whole genuine
saturated footprint. The clock density uses a true beta measure
on its actual fixed level, and the whole phase is probability
Haar for the literal marking. The nonzero finite factor is the
degree of this same original covering, not an effective quotient
degree guessed from a partial phase section. -/
theorem actual_original_saturated_split_clock_measure
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (A : Set M) (hA : MeasurableSet A) (hAO : A⊆W.image)
    (hInv : actualCoareaSaturatedOriginalSet (ψ:=ψ) A)
    (hSplit : actualCoareaSaturatedSlice W A⊆a.source) :
    Measurable (actualCoareaSaturatedSplitClockMass W a μ hμ hFirst d A) ∧
    Measure.map μ (η.measure.restrict A) =
      ((actualCoareaContinuousDualBasis bᵖ).addHaar).withDensity
        (fun c=>(Fintype.card H:ℝ≥0∞)⁻¹ * actualCoareaSaturatedSplitClockMass W a μ hμ hFirst d A c) := by
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  letI : IsProbabilityMeasure Hᵖ := ⟨haarMeasure_self⟩
  let C := actualCoareaSaturatedCoordinates W a A
  let ρ := actualCoareaReducedCoordinateDensity W a μ hμ hᵐ hFirst d
  let R := actualCoareaSaturatedSplitClockMass W a μ hμ hFirst d A
  let q := (actualCoareaContinuousDualBasis bᵖ).addHaar
  have hC : MeasurableSet C := actual_coarea_saturated_coordinates_borel W a A hA
  have hR (c : TD) : R c = ∫⁻ z in actualCoareaFixedClockSection C c,ρ (c,z) ∂d.addHaar :=
    actual_coarea_canonical_clock_section_total W μ hμ hᵐ a hFirst d C hC inter_subset_left c
  have hρ : Measurable ρ := actual_coarea_marked_split_reduced_density_borel W a μ hμ hFirst d hω
  have hFin : ∀ y,ρ y≠(∞ : ℝ≥0∞) := actual_coarea_reduced_coordinate_density_ne_top W a μ hμ hᵐ hFirst d
  have hReg : Measurable R := (funext hR).symm ▸
    actual_fixed_clock_section_weight_measurable d.addHaar ρ hρ C hC
  refine ⟨hReg,?_⟩
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP W.projection W.localDiff
  letI : IsManifold 𝓘(ℝ,ES) ∞ (G×X) :=
    actual_cover_adapted_isManifold IP W.projection W.localDiff
  have hμm : Measurable μ := hμ.smooth.continuous.measurable
  obtain ⟨τ,hSheet,hDivide⟩ :=
    exists_actual_phase_cover_Liouville_sheet_and_complete_preimage W hCov w η μ hμm
  let F := W.ambient
  let f := μ∘F
  have hf : Measurable f := hμm.comp W.ambient_localDiff.contMDiff.continuous.measurable
  have hWhole : Measure.map f (τ.measure.restrict (F ⁻¹' A))=q.withDensity R := by
    ext V hV
    let T := (univ : Set G) ×ˢ (C∩(Prod.fst : Z→TD) ⁻¹' V)
    have hT : MeasurableSet T := MeasurableSet.univ.prod (hC.inter (measurable_fst hV))
    have hSub : T⊆univ×ˢ a.target := fun _ hx=>⟨mem_univ _,hx.2.1.1⟩
    have hEq : actualCoareaGroupSliceParam a '' T = f ⁻¹' V ∩ F ⁻¹' A :=
      actual_coarea_saturated_split_full_inverse_image_clock W a μ hμ hFirst A hInv hSplit V
    rw [Measure.map_apply hf hV,Measure.restrict_apply (hf hV),←hEq,withDensity_apply _ hV]
    rw [actual_marked_fixed_split_complete_weighted_mass W a μ hμ hFirst d η hω τ.measure hSheet T hT hSub]
    change (∫⁻ v in T,ρ v.2 ∂Hᵖ.prod (q.prod d.addHaar))=∫⁻ c in V,R c ∂q
    rw [actual_probability_phase_full_product_clock_mass Hᵖ q d.addHaar ρ hρ hFin C hC V hV]
    simp_rw [hR]
  change Measure.map μ (η.measure.restrict A) = q.withDensity ((Fintype.card H:ℝ≥0∞)⁻¹ • R)
  rw [hDivide A hA hAO,hWhole,withDensity_smul _ hReg]

include hCov hμ hFirst in
/-- Literal Borel tests of the actual original moment measure. -/
theorem actual_original_saturated_split_clock_Borel_mass
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (A : Set M) (hA : MeasurableSet A) (hAO : A⊆W.image)
    (hInv : actualCoareaSaturatedOriginalSet (ψ:=ψ) A)
    (hSplit : actualCoareaSaturatedSlice W A⊆a.source) (V : Set TD) (hV : MeasurableSet V) :
    Measure.map μ (η.measure.restrict A) V =
      ∫⁻ c in V,(Fintype.card H:ℝ≥0∞)⁻¹ *
        actualCoareaSaturatedSplitClockMass W a μ hμ hFirst d A c
          ∂((actualCoareaContinuousDualBasis bᵖ).addHaar) := by
  rw [(actual_original_saturated_split_clock_measure W a μ hμ hFirst d hCov
    η hω A hA hAO hInv hSplit).2,withDensity_apply _ hV]

#print axioms actualCoareaSaturatedSplitClockMass
#print axioms actual_original_saturated_split_clock_measure
#print axioms actual_original_saturated_split_clock_Borel_mass
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
