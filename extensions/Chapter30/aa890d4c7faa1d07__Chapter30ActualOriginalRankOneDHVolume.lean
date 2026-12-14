import CannasHarness.Chapter30ActualRankOneScalarFreeBandDensity
import CannasHarness.Chapter30ActualOriginalRankOneReferenceFiberVolume

/-! Use the exact scalar clock and actual free-band disintegration to
compare the original ambient Liouville pushforward with the signed
b006 integral on the genuine compact reference level. No alternate
signed ambient symplectic tube is assumed or claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 125000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeVolume Ch30ActualTopWedge Ch30ActualPrincipalOdd Ch30ActualReferenceTopFrame
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualPhaseCoarea
open Ch30IndependentUpstairsDensity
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeOriginalRealDHCharts : ChartedSpace D G := standardCircleProductChartedSpace K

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
local notation "Act" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

variable [SecondCountableTopology M]

section LevelFinite
omit [Unique K] in
/-- Compact original levels have finite native reduced volume. No
measure-space size of an unrelated slice is used. -/
theorem actual_original_rank_one_free_level_volume_lt_top (hP : IsProperMap μ) (a : TD)
    (hR : ∀ x : ActualNativeFixedLevel μ a, Surjective
      (mfderiv 𝓘(ℝ,ES) 𝓘(ℝ,TD) μ x.val : ES→L[ℝ]TD))
    (hF : ∀ x : ActualNativeFixedLevel μ a,ψ.stabilizer x.val=⊥) :
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω hR hF
    letI := actual_free_original_quotient_isManifold hμ a hω hR hF
    letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
    letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
    (actualFreeOriginalReducedLiouville hμ a hω hR hF).measure univ < ⊤ := by
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω hR hF
  letI := actual_free_original_quotient_isManifold hμ a hω hR hF
  let X := ActualOriginalLiteralMomentOrbitSpace μ hμ a
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  letI : CompactSpace X := actual_rank_one_original_reference_base_compact hμ a
    (hP.isCompact_preimage (isCompact_singleton (x:=a)))
  let W := actualFreeOriginalReducedSymplectic hμ a hω hR hF
  let σ := actualFreeOriginalReducedLiouville hμ a hω hR hF
  letI := actual_native_Liouville_locally_finite W σ
  letI : IsFiniteMeasure σ.measure := CompactSpace.isFiniteMeasure
  exact measure_lt_top _ _
end LevelFinite

variable [DecidableEq K] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]
local notation "e" => actualRankOneOriginalCenteredDual c

/-- Original physical, normalized free-circle DH law on a small band:
the same real density gives both the Borel integral of the original
ambient volume and the signed odd reference integral, at every value
of the actual band. No ambient normal form identification is claimed. -/
theorem exists_actual_original_rank_one_real_DH_reference_density
    (η : LiouvilleMeasure w) (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace L := borel L
    letI : BorelSpace L := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∀ (α : Form EL L 1), α.IsSmooth →
      (∀ (g : Circle) (p : L) (v : EL),Form.eval₁ α ((Act).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((Act).action g) p) v)=Form.eval₁ α p v) →
      BookNativePeriodOneAlphaNormalized Act α →
      ∃ (β : Form EF Q 2), β.IsSmooth ∧ β.IsClosed ∧ Form.exteriorDerivative α=Form.pullback π β ∧
        ∃ (C : CFlow) (ε : ℝ) (hr : ε<C.bump.rIn) (f : ℝ→ℝ), 0<ε ∧ Measurable f ∧ Integrable f volume ∧ (∀ t,0≤f t) ∧
          (∀ t∉Ioo (-ε) ε, f t=0) ∧
          (Measure.map ν (η.measure.restrict (ν ⁻¹' Ioo (-ε) ε)) =
            (volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (f t))) ∧
          (∀ (U : Set ℝ), MeasurableSet U → U⊆Ioo (-ε) ε →
            η.measure (ν ⁻¹' U)< (⊤:ℝ≥0∞) ∧
            (η.measure (ν ⁻¹' U)).toReal=∫ t in U,f t ∂volume) ∧
          ∀ (t : ℝ) (ht : t∈Ioo (-ε) ε),
            let τ : Clock(C) := ⟨t,⟨(neg_lt_neg hr).trans ht.1,ht.2.trans hr⟩⟩
            let a := level(t)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,τ) freeAt(C,τ)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,τ) freeAt(C,τ)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,τ) freeAt(C,τ)
            f t=(ηt.measure univ).toReal ∧
            ∃ hB : (W0.form-t • β).IsSymplectic,
              let W : SymplecticForm EF Q := ⟨W0.form-t • β,hB⟩
              f t=actualNativePrincipalSignedTopIntegral Atlas η0.measure
                  (actual_rank_one_reference_top_dimension hμ c rOK hω hFree)
                  (actualNativePrincipalOddTop π α (actualOriginalSmoothSymplecticVolume W0))
                  (actualNativePrincipalOddTop π α (actualOriginalSmoothSymplecticVolume W)) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  dsimp only
  intro α hS hI hN
  obtain ⟨β,hβs,hβc,hPB,_hCB,C,ε,hε,hr,hRed⟩ :=
    exists_actual_original_rank_one_prescribed_reference_odd_volume hμ c hω hFree hP α hS hI hN
  let J := Ioo (-ε) ε
  let lift (t : ℝ) (ht : t∈J) : Clock(C) :=
    ⟨t,⟨(neg_lt_neg hr).trans ht.1,ht.2.trans hr⟩⟩
  have hl (x : M) : μ x=(e).symm (ν x) := ((e).symm_apply_apply (μ x)).symm
  have hReg : ν ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ := by
    intro x hx
    exact actual_rank_one_proper_flow_layer_rank hμ c C (lift (ν x) hx) ⟨x,hl x⟩
  have hFF (x : M) (hx : ν x∈J) : ψ.stabilizer x=⊥ :=
    actual_original_rank_one_flow_layer_free hμ c hFree C (lift (ν x) hx) ⟨x,hl x⟩
  let ρ := actualRankOneOriginalScalarFreeBandDensity hμ c hω hReg hFF
  let f := fun t => (ρ t).toReal
  obtain ⟨hρ,hMap⟩ := actual_original_rank_one_real_clock_free_band_measure
    hμ c hω hReg hFF η (measurableSet_Ioo : MeasurableSet J)
  have hM : Measure.map ν (η.measure.restrict (ν ⁻¹' J)) =
      (volume : Measure ℝ).withDensity ρ := hMap
  have hOn (t : ℝ) (ht : t∈J) :
      let τ := lift t ht
      let a := level(t)
      letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,τ) freeAt(C,τ)
      letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,τ) freeAt(C,τ)
      letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
      letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
      ρ t=(actualFreeOriginalReducedLiouville hμ (level(t)) hω
          rankAt(C,lift t ht) freeAt(C,lift t ht)).measure univ :=
    actual_rank_one_scalar_free_band_density_on hμ c hω hReg hFF t ht
  have hOff (t : ℝ) (ht : t∉J) : ρ t=0 :=
    actual_rank_one_scalar_free_band_density_off hμ c hω hReg hFF t ht
  have hFin (t : ℝ) : ρ t< (⊤:ℝ≥0∞) := by
    by_cases ht : t∈J
    · rw [hOn t ht]
      exact actual_original_rank_one_free_level_volume_lt_top hμ hω hP (level(t))
        rankAt(C,lift t ht) freeAt(C,lift t ht)
    · rw [hOff t ht]
      simp
  have hEq : (fun t=>ENNReal.ofReal (f t))=ρ :=
    funext fun t=>ENNReal.ofReal_toReal (hFin t).ne
  have hν : Measurable ν := (actual_rank_one_original_tube_clock_smooth hμ c).continuous.measurable
  letI := actual_native_Liouville_locally_finite w η
  have hc : IsCompact (ν ⁻¹' Icc (-ε) ε) :=
    (actual_rank_one_original_tube_clock_proper (μ:=μ) c hP).isCompact_preimage isCompact_Icc
  have hFinite : η.measure (ν ⁻¹' J)< (⊤:ℝ≥0∞) :=
    (measure_mono (preimage_mono Ioo_subset_Icc_self)).trans_lt hc.measure_lt_top
  have hTotal : (∫⁻ t,ρ t ∂(volume : Measure ℝ)) ≠ (⊤:ℝ≥0∞) := by
    have hh := congrArg (fun m : Measure ℝ=>m univ) hM
    rw [Measure.map_apply hν MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh
    rw [←hh]
    exact hFinite.ne
  have hMeas : Measurable f := hρ.ennreal_toReal
  have hInt : Integrable f volume := integrable_toReal_of_lintegral_ne_top hρ.aemeasurable hTotal
  have hp (t : ℝ) : 0≤f t := ENNReal.toReal_nonneg
  refine ⟨β,hβs,hβc,hPB,C,ε,hr,f,hε,hMeas,hInt,hp,?_,?_,?_,?_⟩
  · intro t ht
    change (ρ t).toReal=0
    rw [hOff t ht,ENNReal.toReal_zero]
  · simpa only [hEq] using hM
  · intro U hU hUJ
    have hSub : ν ⁻¹' U ⊆ ν ⁻¹' J := preimage_mono hUJ
    refine ⟨(measure_mono hSub).trans_lt hFinite,?_⟩
    have hh := congrArg (fun m : Measure ℝ=>m U) hM
    rw [Measure.map_apply hν hU,Measure.restrict_apply (hν hU),inter_eq_left.mpr hSub,
      withDensity_apply _ hU] at hh
    have hh' := ofReal_integral_eq_lintegral_ofReal (hInt.integrableOn (s:=U))
      (Filter.Eventually.of_forall hp)
    rw [hEq] at hh'
    have hSign : (0:ℝ) ≤ ∫ t in U, f t ∂volume := integral_nonneg hp
    simpa only [ENNReal.toReal_ofReal hSign] using congrArg ENNReal.toReal (hh.trans hh'.symm)
  · intro t ht
    let τ := lift t ht
    obtain ⟨hB,hIntegral⟩ := hRed τ (abs_lt.mpr ht)
    have hh := congrArg ENNReal.toReal (hOn t ht)
    exact ⟨hh,hB,hh.trans hIntegral⟩

#print axioms actual_original_rank_one_free_level_volume_lt_top
#print axioms exists_actual_original_rank_one_real_DH_reference_density
end CannasHarness.Smooth.Ch30ActualBasicBand
