import CannasHarness.Chapter30ActualRegularBandQuotientVolume

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualRegularQuotientVolumeRaw
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseCoarea Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IS" => 𝓘(ℝ,ES)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {J : Set (CircleProductModel I→L[ℝ]ℝ)} (hμ : IsMomentMap ψ w μ)
  (c : CircleProductModel I→L[ℝ]ℝ)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "K" => ActualNativeFixedLevel μ c

/-- Exact original quotient owner preimages, Borelness,
disjointness and union are literal, never supplied. -/
theorem raw_actual_original_level_quotient_partition
    (O : ActualBookRegularSaturatedBandOwners ψ μ J) (hc : c∈J) :
    letI : MeasurableSpace Q := borel Q
    (∀ i,MeasurableSet (O.quotientOwner hμ c i) ∧
      (actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⁻¹' O.quotientOwner hμ c i =
        (Subtype.val : K→M) ⁻¹' O.piece i) ∧
      (actualOriginalLiteralFixedLevelOrbitClass μ hμ c ''
        ((Subtype.val : K→M) ⁻¹' O.piece i)=O.quotientOwner hμ c i)) ∧
    Pairwise (Disjoint on O.quotientOwner hμ c) ∧ (⋃ i,O.quotientOwner hμ c i)=univ :=
  ⟨fun i=>⟨O.quotientOwner_borel hμ c i,O.quotientOwner_preimage hμ c hc i,
    O.quotientOwner_image hμ c hc i⟩,O.quotientOwner_disjoint hμ c,O.quotientOwner_union hμ c hc⟩

variable [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

/-- The original full group cardinal is visible; the
comparison measure is the proved canonical original quotient
measure, not a supplied one. -/
theorem raw_actual_owner_quotient_beta_full_cardinality
    (O : ActualBookRegularSaturatedBandOwners ψ μ J) (hc : c∈J)
    (hω : ψ.IsSymplectic w) (hAll : ∀ z : K,Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD))
    (i : ℕ) :
    letI : MeasurableSpace Q := borel Q
    let P := O.packet i
    letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
    ((Nat.card (ψ.stabilizer (O.center i)):ℝ≥0∞)⁻¹) •
        Measure.map (P.window.originalOrbitAnchor μ hμ c) (P.selectedBeta hμ (O.piece i) c) =
      (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll).restrict (O.quotientOwner hμ c i) :=
  O.owner_beta_eq_canonical_restrict hμ c hω _ (actual_coarea_original_reg_quotient_beta_condition hμ c hω hAll) hc i

variable [DecidableEq I]

/-- Full original Borel regular band, density literally the
mass of the independently built reduced beta at each value. -/
theorem raw_actual_regular_band_Borel_reduced_beta_volume
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (hJ : MeasurableSet J)
    (hReg : ∀ x : M,μ x∈J → Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD)) :
    ∃ ρ : TD→ℝ≥0∞,Measurable ρ ∧
      (∀ u (hu : u∈J),ρ u =
        actualCoareaOriginalRegularQuotientBeta hμ u hω
          (fun z=>hReg z.val (by rw [z.property]; exact hu)) univ) ∧
      (∀ u, u∉J→ρ u=0) ∧
      ∀ V : Set TD,MeasurableSet V →
        Measure.map μ (η.measure.restrict (μ ⁻¹' J)) V =
          ∫⁻ u in V,ρ u ∂(actualCoareaContinuousDualBasis bᵖ).addHaar := by
  have hReg' : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ := hReg
  let ρ := actualCoareaOriginalReducedBetaBandDensity hμ hω hReg'
  obtain ⟨hρ,hM⟩ := actual_original_regular_band_reduced_beta_measure hμ η hω hJ hReg'
  refine ⟨ρ,hρ,?_,?_,?_⟩
  · intro u hu
    simp only [ρ,actualCoareaOriginalReducedBetaBandDensity,dif_pos hu]
  · intro u hu
    simp only [ρ,actualCoareaOriginalReducedBetaBandDensity,dif_neg hu]
  · intro V hV
    rw [hM,withDensity_apply _ hV]

#print axioms raw_actual_original_level_quotient_partition
#print axioms raw_actual_owner_quotient_beta_full_cardinality
#print axioms raw_actual_regular_band_Borel_reduced_beta_volume
end CannasHarness.Smooth.Ch30ActualRegularQuotientVolumeRaw
