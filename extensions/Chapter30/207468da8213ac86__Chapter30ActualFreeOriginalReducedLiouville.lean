import CannasHarness.Chapter30ActualFreeOriginalQuotientForm
import CannasHarness.Chapter30ActualSignedLiouvilleTransition

/-! The independently glued canonical quotient beta measure
is genuine Liouville for the native smooth reduced form in
the original free case. This compares every Borel chart
subset before concluding the equality of total volumes.
The original marked dual Haar is unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7100000
noncomputable section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualBetaBorelGluing Ch30ActualPhaseCoarea
open Ch30ActualReducedBeta Ch30ActualInvariantBeta Ch30ActualIsotropyBetaRefinement Ch30ActualEffectiveLinearModel
open Ch30ActualTopWedge
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

section Frame
variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L] [MeasurableSpace L]

theorem actual_free_beta_frame_transport {m m' : ℕ} (h : m=m')
    (β : SymplecticForm E L) (a : RealCoordinates (2*m)≃L[ℝ]E) (p : L) (U : Opens L) :
    actualBetaNativeWindowMeasure β (actualFreeFrameTransport h a) p U=
      actualBetaNativeWindowMeasure β a p U := by
  subst m'
  rfl
end Frame

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IF" => 𝓘(ℝ,EF)
local notation "IS" => 𝓘(ℝ,ES)
local notation "Iμ" => 𝓘(ℝ,TD)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "L" => ActualNativeFixedLevel μ c

namespace ActualFreeOriginalQuotientPatch

variable {hμ c} (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "LP" => P.val.window.Level μ c

theorem chart_target_eq_shrunken_coordinates :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.chart.target=actualShrunkenChartCoordinates P.frame P.val.center P.val.carrier := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  ext y
  constructor
  · intro hy
    obtain ⟨hV,hD⟩ := P.chart_target_mem y hy
    rw [P.coordinate_target] at hD
    exact ⟨hD,hV⟩
  · rintro ⟨hD,hV⟩
    let x := P.coordinate.symm y
    let a := P.val.window.originalOrbitAnchor μ hμ c
    have hV' : x∈P.val.carrier := hV
    have hT : y∈P.coordinate.target := by
      rw [P.coordinate_target]
      exact hD
    have hx : a x∈P.chart.source := by rw [P.chart_source]; exact ⟨x,hV',rfl⟩
    have hy : P.chart (a x)=y :=
      (P.chart_apply_on_anchor x).trans (P.coordinate.right_inv hT)
    rw [←hy]
    exact P.chart.map_source hx

theorem frame_weighted_chart_piece (hω : ψ.IsSymplectic w) (U : Set EF) (hU : MeasurableSet U)
    (hSub : U⊆P.chart.target) :
    letI : MeasurableSpace Q := borel Q
    P.val.betaMeasure hω (P.chart.symm '' U)=
      letI := P.val.window.levelChart μ c hμ hᵐ
      letI := P.val.window.levelIsManifold μ c hμ hᵐ
      actualBetaWeightedCoordinates (actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c)
        P.frame P.val.center U := by
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : MeasurableSpace LP := borel LP
  letI : BorelSpace LP := ⟨rfl⟩
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  let p := P.val.window.originalOrbitAnchor μ hμ c
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c
  let V := P.chart.symm '' U
  have hV : MeasurableSet V := actual_coarea_partial_homeomorph_borel_image P.chart.symm U hU hSub
  have hp : Measurable p := (P.val.window.originalOrbitAnchor_continuous_open μ hμ c).1.measurable
  have hH : Nat.card P.val.H=1 := by rw [P.property,Subgroup.card_bot]
  have hE : P.val.betaMeasure hω =
      Measure.map p (actualBetaNativeWindowMeasure β P.frame P.val.center P.val.carrier) := by
    change (actualFiniteChartPushforward P.val.H p
      (actualBetaNativeWindowMeasure β P.val.frame P.val.center P.val.carrier))=_
    rw [actualFiniteChartPushforward,hH,Nat.cast_one,inv_one,one_smul]
    exact congrArg (Measure.map p)
      (actual_free_beta_frame_transport P.halfdim_eq β P.val.frame P.val.center P.val.carrier).symm
  have hSet : actualShrunkenChartCoordinates P.frame P.val.center P.val.carrier ∩
      (actualBetaChartParam P.frame P.val.center) ⁻¹' (p ⁻¹' V)=U := by
    rw [←P.chart_target_eq_shrunken_coordinates]
    ext y
    constructor
    · rintro ⟨hy,ht⟩
      have he : P.chart.symm y∈V := by
        rw [P.chart_symm_apply,P.coordinate_inverse]
        exact ht
      obtain ⟨u,hu,huy⟩ := he
      have heq : u=y := P.chart.symm.injOn (hSub hu) hy huy
      exact heq ▸ hu
    · intro hy
      refine ⟨hSub hy,?_⟩
      change p (actualBetaChartParam P.frame P.val.center y)∈V
      rw [←show P.chart.symm y=p (actualBetaChartParam P.frame P.val.center y) from
        (P.chart_symm_apply y).trans (congrArg p (P.coordinate_inverse y))]
      exact ⟨y,hy,rfl⟩
  rw [hE,Measure.map_apply hp hV,actual_beta_native_window_measure_apply _ _ _ _ _ (hp hV),hSet]

end ActualFreeOriginalQuotientPatch

variable [T2Space M] [SecondCountableTopology M] (hω : ψ.IsSymplectic w)
  (hR : ∀ x : ActualNativeFixedLevel μ c,Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n))
    𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val : RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

/-- The same actual canonical Borel measure has the genuine
Liouville chart density in every stock quotient chart. -/
theorem actual_free_original_reduced_beta_local_density (q : Q) (U : Set EF)
    (hU : MeasurableSet U)
    (hT : letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
      U⊆(chartAt EF q).target) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    actualCoareaOriginalRegularQuotientBeta hμ c hω hR ((chartAt EF q).symm '' U) =
      ∫⁻ y in U,ENNReal.ofReal (liouvilleDensity (actualFreeOriginalReducedSymplectic hμ c hω hR hFree) q y)
        ∂(volume:Measure EF) := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  let P := actualFreeOriginalQuotientPatchAt hμ c hω hR hFree q
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  let β := actualOriginalWindowBeta hω μ hμ hᵐ P.val.window c
  let ωred := actualFreeOriginalReducedSymplectic hμ c hω hR hFree
  let ν := actualCoareaOriginalRegularQuotientBeta hμ c hω hR
  let V := P.chart.symm '' U
  have hT' : U⊆P.chart.target := hT
  have hV : MeasurableSet V := actual_coarea_partial_homeomorph_borel_image P.chart.symm U hU hT'
  have hVR : V⊆(P.val.openImage:Set Q) := by
    rintro _ ⟨y,hy,rfl⟩
    rw [←P.chart_source]
    exact P.chart.map_target (hT' hy)
  have hν := actual_coarea_original_reg_quotient_beta_condition hμ c hω hR
  have hνV : ν V=P.val.betaMeasure hω V := by
    rw [←hν P.val,Measure.restrict_apply hV,inter_eq_left.mpr hVR]
  change ν V=∫⁻ y in U,ENNReal.ofReal (liouvilleDensity ωred q y) ∂(volume:Measure EF)
  rw [hνV,P.frame_weighted_chart_piece hω U hU hT',actualBetaWeightedCoordinates,withDensity_apply _ hU]
  apply setLIntegral_congr_fun hU
  intro y hy
  apply congrArg ENNReal.ofReal
  have he : Form.inChart ωred.form q y=P.coordinateBeta hω y :=
    actual_free_original_reduced_form_in_patch hμ c hω hR hFree P y (hT' hy)
  have hc : (P.coordinate.symm : EF→P.val.window.Level μ c)=actualBetaChartParam P.frame P.val.center :=
    funext P.coordinate_inverse
  have hs : actualBetaChartSigned β P.frame P.val.center y=actualSignedLiouvilleInChart ωred q y := by
    unfold actualBetaChartSigned actualBetaParamSigned actualSignedLiouvilleInChart actualSignedLiouvilleInCoordinates
    change actualNormalizedTopExterior (actualPairedChartOrder (actualFreeReducedHalfDimension I n))
      (Form.pullback (actualBetaChartParam P.frame P.val.center) β.form y).toAlternatingMap
      (actualLiouvilleOrderedBasis (actualFreeReducedHalfDimension I n))=
      actualNormalizedTopExterior (actualPairedChartOrder (actualFreeReducedHalfDimension I n))
        (Form.inChart ωred.form q y).toAlternatingMap (actualLiouvilleOrderedBasis (actualFreeReducedHalfDimension I n))
    rw [he,←hc]
    rfl
  rw [actualBetaChartDensity,hs]
  exact actual_signed_liouville_chart_abs ωred q y (hT hy)

/-- Actual native Liouville measure, not a newly postulated
identification of a quotient mass. -/
def actualFreeOriginalReducedLiouville :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    LiouvilleMeasure (actualFreeOriginalReducedSymplectic hμ c hω hR hFree) := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  exact ⟨actualCoareaOriginalRegularQuotientBeta hμ c hω hR,
    actual_free_original_reduced_beta_local_density hμ c hω hR hFree⟩

theorem actual_free_original_reduced_liouville_eq_canonical :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actual_free_original_quotient_isManifold hμ c hω hR hFree
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    (actualFreeOriginalReducedLiouville hμ c hω hR hFree).measure =
      actualCoareaOriginalRegularQuotientBeta hμ c hω hR := rfl

section Band
variable {J : Set (CircleProductModel I→L[ℝ]ℝ)}
  (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ)
  (hJFree : ∀ x : M,μ x∈J → ψ.stabilizer x=⊥)

include hμ in
def actualFreeOriginalReducedLiouvilleBandDensity (value : TD) : ℝ≥0∞ := by
  classical
  exact if h : value∈J then
    let r := actual_coarea_original_band_level_jet value hReg h
    let f (x : ActualNativeFixedLevel μ value) : ψ.stabilizer x.val=⊥ :=
      hJFree x.val (by rw [x.property]; exact h)
    letI := actualFreeOriginalQuotientChartedSpace hμ value hω r f
    letI := actual_free_original_quotient_isManifold hμ value hω r f
    letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ value) :=
      borel (ActualOriginalLiteralMomentOrbitSpace μ hμ value)
    letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ value) := ⟨rfl⟩
    (actualFreeOriginalReducedLiouville hμ value hω r f).measure univ
  else 0

include hμ in
theorem actual_free_original_reduced_band_density_calibration :
    actualFreeOriginalReducedLiouvilleBandDensity hμ hω hReg hJFree =
      actualCoareaOriginalReducedBetaBandDensity hμ hω hReg := by
  funext u
  by_cases hu : u∈J
  · simp only [actualFreeOriginalReducedLiouvilleBandDensity,actualCoareaOriginalReducedBetaBandDensity,
      dif_pos hu,actual_free_original_reduced_liouville_eq_canonical]
  · simp only [actualFreeOriginalReducedLiouvilleBandDensity,actualCoareaOriginalReducedBetaBandDensity,
      dif_neg hu]

variable [MeasurableSpace M] [BorelSpace M] [DecidableEq I]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

theorem actual_original_free_regular_band_reduced_liouville_measure (η : LiouvilleMeasure w)
    (hP : MeasurableSet J) :
    let ρ := actualFreeOriginalReducedLiouvilleBandDensity hμ hω hReg hJFree
    Measurable ρ ∧ Measure.map μ (η.measure.restrict (μ ⁻¹' J)) =
      (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity ρ := by
  simpa only [actual_free_original_reduced_band_density_calibration hμ hω hReg hJFree] using
    actual_original_regular_band_reduced_beta_measure hμ η hω hP hReg

end Band
#print axioms ActualFreeOriginalQuotientPatch.chart_target_eq_shrunken_coordinates
#print axioms ActualFreeOriginalQuotientPatch.frame_weighted_chart_piece
#print axioms actual_free_original_reduced_beta_local_density
#print axioms actualFreeOriginalReducedLiouville
#print axioms actual_free_original_reduced_liouville_eq_canonical
#print axioms actual_original_free_regular_band_reduced_liouville_measure
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
