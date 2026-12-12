import CannasHarness.Chapter30ActualLocalOwnerCanonicalQuotientBeta

/-! Paste the actual stabilizer comparisons in the literal
original quotient. Each exact disjoint owner gets precisely
its restriction of the globally characterized quotient beta
measure. Their total is the true quotient beta volume at the
regular value, yielding the original Borel band formula. This
does not assert a comparison on singular levels or a new
orbifold smooth atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualBetaBorelGluing Ch30ActualRegularStabilizerFinite Ch30ActualEffectiveLinearModel
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.hausdorffSlice
  ActualBookRegularSaturatedFootprint.countableSlice ActualBookRegularSaturatedFootprint.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IS" => 𝓘(ℝ,ES)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "L" => ActualNativeFixedLevel μ c

theorem ActualBookRegularSaturatedFootprint.orbitAnchor_preimage
    {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p) (A : Set M) (B : Set Q)
    (hAB : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⁻¹' B=(Subtype.val : L→M) ⁻¹' A) :
    P.window.originalOrbitAnchor μ hμ c ⁻¹' B=(P.window.levelAnchor μ c) ⁻¹' A := by
  ext x
  let z : L := ⟨P.window.levelAnchor μ c x,x.property⟩
  exact iff_of_eq (congrArg (fun S : Set L=>z∈S) hAB)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

theorem ActualBookRegularSaturatedFootprint.quotientBetaPush_eq_canonical_restrict
    {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p)
    (hω : ψ.IsSymplectic w) (ν : @Measure Q (borel Q))
    (hν : actualCoareaCanonicalQuotientBetaCondition hμ c hω ν) :
    letI : MeasurableSpace Q := borel Q
    P.quotientBetaPush hμ c P.openFootprint =
      ν.restrict (actualCoareaOriginalQuotientOpen hμ c P.openFootprint) := by
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : SecondCountableTopology Q := actual_original_literal_orbit_second_countable μ hμ c
  letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
  letI : BorelSpace (P.window.Level μ c) := ⟨rfl⟩
  let B := P.openFootprint
  let U := actualCoareaOriginalQuotientOpen hμ c B
  let q := P.window.originalOrbitAnchor μ hμ c
  have hq := (P.window.originalOrbitAnchor_continuous_open μ hμ c).1.measurable
  have hU : q ⁻¹' (U:Set Q)=(P.window.levelAnchor μ c) ⁻¹' (B:Set M) :=
    P.orbitAnchor_preimage hμ c B U (actual_coarea_original_quotient_open_preimage hμ c B P.data.saturated)
  have hB : MeasurableSet (B:Set M) := B.isOpen.measurableSet
  have hR := P.selectedBeta_restrict hμ c hω B B hB hB Subset.rfl Subset.rfl
  have hSupp : (P.quotientBetaPush hμ c B).restrict U=P.quotientBetaPush hμ c B := by
    unfold ActualBookRegularSaturatedFootprint.quotientBetaPush actualFiniteChartPushforward
    rw [Measure.restrict_smul,Measure.restrict_map hq U.isOpen.measurableSet,hU,hR]
  refine hSupp.symm.trans (actual_Borel_agreement_on_entire_open U _ _ ?_)
  exact fun y hy=>P.local_quotientBetaPush_eq hμ c hω ν hν y hy

variable {J : Set (CircleProductModel I→L[ℝ]ℝ)}
  (O : ActualBookRegularSaturatedBandOwners ψ μ J)

theorem ActualBookRegularSaturatedBandOwners.owner_beta_eq_canonical_restrict
    (hω : ψ.IsSymplectic w) (ν : @Measure Q (borel Q))
    (hν : actualCoareaCanonicalQuotientBetaCondition hμ c hω ν) (hc : c∈J) (i : ℕ) :
    letI : MeasurableSpace Q := borel Q
    (O.packet i).quotientBetaPush hμ c (O.piece i)=ν.restrict (O.quotientOwner hμ c i) := by
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  let P := O.packet i
  let A := O.piece i
  let B := P.openFootprint
  let T := O.quotientOwner hμ c i
  let q := P.window.originalOrbitAnchor μ hμ c
  letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
  letI : BorelSpace (P.window.Level μ c) := ⟨rfl⟩
  have hT : MeasurableSet T := O.quotientOwner_borel hμ c i
  have hPre : q ⁻¹' T=P.window.levelAnchor μ c ⁻¹' A :=
    P.orbitAnchor_preimage hμ c A T (O.quotientOwner_preimage hμ c hc i)
  have hR := P.selectedBeta_restrict hμ c hω A B (O.piece_measurable i) B.isOpen.measurableSet
    (O.piece_subset i) Subset.rfl
  have hEq : (P.quotientBetaPush hμ c B).restrict T=P.quotientBetaPush hμ c A := by
    have hq := (P.window.originalOrbitAnchor_continuous_open μ hμ c).1.measurable
    unfold ActualBookRegularSaturatedFootprint.quotientBetaPush actualFiniteChartPushforward
    rw [Measure.restrict_smul,Measure.restrict_map hq hT,hPre,hR]
  have hTsub : T⊆(actualCoareaOriginalQuotientOpen hμ c P.openFootprint:Set Q) :=
    O.quotientOwner_subset_open hμ c i
  change P.quotientBetaPush hμ c A=ν.restrict T
  rw [←hEq,P.quotientBetaPush_eq_canonical_restrict hμ c hω ν hν,Measure.restrict_restrict hT,
    inter_eq_left.mpr hTsub]

theorem ActualBookRegularSaturatedBandOwners.owner_clock_eq_canonical_mass
    (hω : ψ.IsSymplectic w) (ν : @Measure Q (borel Q))
    (hν : actualCoareaCanonicalQuotientBetaCondition hμ c hω ν) (hc : c∈J) (i : ℕ) :
    (O.packet i).normalizedClock hμ (O.piece i) c=ν (O.quotientOwner hμ c i) := by
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  let P := O.packet i
  let T := O.quotientOwner hμ c i
  let q := P.window.originalOrbitAnchor μ hμ c
  letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
  letI : BorelSpace (P.window.Level μ c) := ⟨rfl⟩
  have hq := (P.window.originalOrbitAnchor_continuous_open μ hμ c).1.measurable
  have h := congrArg (fun ζ : Measure Q=>ζ univ) (O.owner_beta_eq_canonical_restrict hμ c hω ν hν hc i)
  change (actualFiniteChartPushforward (ψ.stabilizer (O.center i)) q
    (P.selectedBeta hμ (O.piece i) c)) univ=(ν.restrict T) univ at h
  rw [actualFiniteChartPushforward,Measure.smul_apply,Measure.map_apply hq MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter] at h
  exact h

theorem ActualBookRegularSaturatedBandOwners.clockDensity_eq_total_quotient_beta
    (hω : ψ.IsSymplectic w) (ν : @Measure Q (borel Q))
    (hν : actualCoareaCanonicalQuotientBetaCondition hμ c hω ν) (hc : c∈J) :
    O.clockDensity hμ c=ν univ := by
  letI : MeasurableSpace Q := borel Q
  unfold ActualBookRegularSaturatedBandOwners.clockDensity
  simp_rw [O.owner_clock_eq_canonical_mass hμ c hω ν hν hc]
  rw [←measure_iUnion (O.quotientOwner_disjoint hμ c) (O.quotientOwner_borel hμ c),
    O.quotientOwner_union hμ c hc]

omit [T2Space M] [SecondCountableTopology M] in
theorem ActualBookRegularSaturatedBandOwners.clockDensity_zero_off_band
    (hω : ψ.IsSymplectic w) (hc : c∉J) : O.clockDensity hμ c=0 := by
  unfold ActualBookRegularSaturatedBandOwners.clockDensity
  rw [ENNReal.tsum_eq_zero]
  intro i
  let P := O.packet i
  let A := O.piece i
  letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
  have hE : P.window.levelAnchor μ c ⁻¹' A=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := O.piece_band i hx
    change μ (P.window.levelAnchor μ c x)∈J at hh
    rw [P.window.levelAnchor_moment μ c x] at hh
    exact hc hh
  have hs := P.selectedBeta_restrict hμ c hω A A (O.piece_measurable i) (O.piece_measurable i)
    Subset.rfl (O.piece_subset i)
  rw [hE,Measure.restrict_empty] at hs
  change ((Nat.card (ψ.stabilizer (O.center i)):ℝ≥0∞)⁻¹) * P.selectedBeta hμ A c univ=0
  rw [←hs]
  simp

/-- The already established unique actual glued beta measure
on the literal regular-level orbit quotient. No chart masses
or quotient measure are inputs. -/
def actualCoareaOriginalRegularQuotientBeta (hω : ψ.IsSymplectic w)
    (hAll : ∀ z : L,Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD)) : @Measure Q (borel Q) :=
  letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
  Classical.choose (actual_original_beta_measure_at_regular_value hω μ hμ hᵐ c hAll).exists

omit [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel I→L[ℝ]ℝ)] in
theorem actual_coarea_original_reg_quotient_beta_condition (hω : ψ.IsSymplectic w)
    (hAll : ∀ z : L,Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD)) :
    actualCoareaCanonicalQuotientBetaCondition hμ c hω
      (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll) := by
  letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
  exact Classical.choose_spec (actual_original_beta_measure_at_regular_value hω μ hμ hᵐ c hAll).exists

omit [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel I→L[ℝ]ℝ)] in
theorem actual_coarea_original_band_level_jet
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ)
    (hc : c∈J) (z : L) : Surjective (mfderiv IS Iμ μ z.val : ES→L[ℝ]TD) := by
  apply hReg
  change μ z.val∈J
  rw [z.property]
  exact hc

include hμ in
def actualCoareaOriginalReducedBetaBandDensity (hω : ψ.IsSymplectic w)
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ) (value : TD) : ℝ≥0∞ := by
  classical
  exact if hv : value∈J then
    actualCoareaOriginalRegularQuotientBeta hμ value hω (actual_coarea_original_band_level_jet value hReg hv) univ
  else 0

variable [DecidableEq I]

/-- Original Liouville pushforward on ANY Borel band of
regular values, with the original marked dual Haar and the
total mass of the actual canonical reduced beta measure. -/
theorem actual_original_regular_band_reduced_beta_measure
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (hJ : MeasurableSet J)
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ) :
    let ρ := actualCoareaOriginalReducedBetaBandDensity hμ hω hReg
    Measurable ρ ∧ Measure.map μ (η.measure.restrict (μ ⁻¹' J)) =
      (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity ρ := by
  let ρ := actualCoareaOriginalReducedBetaBandDensity hμ hω hReg
  obtain ⟨hEmpty,hZero⟩|⟨A,hA,hM⟩ := actual_original_regular_band_saturated_clock_decomposition hμ η hω hJ hReg
  · have hρ : ρ=(fun _ : TD=>0) := by
      funext u
      by_cases hu : u∈J
      · have hν : (univ:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ u))=∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro q _
          obtain ⟨z,_⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ u).surjective q
          have hz : z.val∈μ ⁻¹' J := by
            change μ z.val∈J
            rw [z.property]
            exact hu
          rw [hEmpty] at hz
          exact hz
        simp only [ρ,actualCoareaOriginalReducedBetaBandDensity,dif_pos hu,hν,measure_empty]
      · simp only [ρ,actualCoareaOriginalReducedBetaBandDensity,dif_neg hu]
    change Measurable ρ ∧ Measure.map μ (η.measure.restrict (μ ⁻¹' J)) =
      (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity ρ
    rw [hρ,hZero]
    exact ⟨measurable_const,withDensity_zero.symm⟩
  · have hρ : ρ=A.clockDensity hμ := by
      funext u
      by_cases hu : u∈J
      · let huReg := actual_coarea_original_band_level_jet u hReg hu
        let ν := actualCoareaOriginalRegularQuotientBeta hμ u hω huReg
        have hv := actual_coarea_original_reg_quotient_beta_condition hμ u hω huReg
        have he := A.clockDensity_eq_total_quotient_beta hμ u hω ν hv hu
        simpa only [ρ,actualCoareaOriginalReducedBetaBandDensity,dif_pos hu] using he.symm
      · simpa only [ρ,actualCoareaOriginalReducedBetaBandDensity,dif_neg hu] using
          (A.clockDensity_zero_off_band hμ u hω hu).symm
    change Measurable ρ ∧ Measure.map μ (η.measure.restrict (μ ⁻¹' J)) =
      (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity ρ
    rw [hρ]
    exact ⟨hA,hM⟩

#print axioms ActualBookRegularSaturatedFootprint.orbitAnchor_preimage
#print axioms ActualBookRegularSaturatedFootprint.quotientBetaPush_eq_canonical_restrict
#print axioms ActualBookRegularSaturatedBandOwners.owner_beta_eq_canonical_restrict
#print axioms ActualBookRegularSaturatedBandOwners.owner_clock_eq_canonical_mass
#print axioms ActualBookRegularSaturatedBandOwners.clockDensity_eq_total_quotient_beta
#print axioms ActualBookRegularSaturatedBandOwners.clockDensity_zero_off_band
#print axioms actualCoareaOriginalRegularQuotientBeta
#print axioms actual_coarea_original_reg_quotient_beta_condition
#print axioms actual_original_regular_band_reduced_beta_measure
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
