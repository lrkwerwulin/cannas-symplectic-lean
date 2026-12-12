import CannasHarness.Chapter30ActualSelectedSliceBetaDeckMeasure
import CannasHarness.Chapter30ActualOriginalRegularBetaWithoutFiniteInput

/-! Compare the complete split-level beta measure with the
canonical original quotient measure on one genuine neighborhood
of each actual quotient point. The incoming full deck group
may be larger than the actual stabilizer there; the disjoint
coset sheets are counted before comparison to the same smaller
literal stabilizer in the target native window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement Ch30ActualReducedBeta
open Ch30ActualBetaBorelGluing Ch30ActualRegularStabilizerFinite Ch30ActualEffectiveLinearModel
open Ch30ActualLiteralSliceIsotropy CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.hausdorffSlice
  ActualBookRegularSaturatedFootprint.countableSlice ActualBookRegularSaturatedFootprint.actionH
attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
  {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "L₁" => P.window.Level μ c
local notation "E₁" => ActualStandardLevelCoordinates P.model TD
local notation "H₁" => ψ.stabilizer p

def actualCoareaCanonicalQuotientBetaCondition (hω : ψ.IsSymplectic w) (ν : @Measure Q (borel Q)) : Prop :=
  letI : MeasurableSpace Q := borel Q
  ∀ R : ActualOriginalCoarseBetaWindow ψ w μ hμ hᵐ c,ν.restrict R.openImage=R.betaMeasure hω

def ActualBookRegularSaturatedFootprint.quotientBetaPush (A : Set M) : @Measure Q (borel Q) :=
  letI : MeasurableSpace Q := borel Q
  letI : MeasurableSpace L₁ := borel L₁
  actualFiniteChartPushforward H₁ (P.window.originalOrbitAnchor μ hμ c) (P.selectedBeta hμ A c)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

/-- At an actual original quotient point, shrink using its
true smaller isotropy, not the incoming chart-center group,
and compare with the canonical original quotient beta. -/
theorem ActualBookRegularSaturatedFootprint.local_quotientBetaPush_eq
    (hω : ψ.IsSymplectic w) (ν : @Measure Q (borel Q))
    (hν : actualCoareaCanonicalQuotientBetaCondition hμ c hω ν)
    (q : Q) (hq : q∈actualCoareaOriginalQuotientOpen hμ c P.openFootprint) :
    letI : MeasurableSpace Q := borel Q
    ∃ O : Opens Q,q∈O ∧ (O:Set Q)⊆actualCoareaOriginalQuotientOpen hμ c P.openFootprint ∧
      (P.quotientBetaPush hμ c P.openFootprint).restrict O=ν.restrict O := by
  let W₁ := P.window
  letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
  letI : Finite H₁ := P.finiteH
  letI : MeasurableSpace L₁ := borel L₁
  letI : BorelSpace L₁ := ⟨rfl⟩
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI := W₁.levelChart μ c hμ hᵐ
  letI := W₁.levelIsManifold μ c hμ hᵐ
  letI := W₁.deckLevelAction H₁ μ hμ c P.deck
  let V : Opens L₁ := ⟨(Subtype.val : L₁→P.slice) ⁻¹' (P.data.sliceOpen:Set P.slice),
    P.data.sliceOpen.isOpen.preimage continuous_subtype_val⟩
  have hVeq : (V:Set L₁)=(W₁.levelAnchor μ c) ⁻¹' (P.openFootprint:Set M) := by
    ext z
    change z.val∈(P.data.sliceOpen:Set P.slice) ↔ z.val∈actualCoareaSaturatedSlice W₁ P.openFootprint
    rw [P.data.slice_preimage]
  have hInvV (k : H₁) (z : L₁) : k•z∈V ↔ z∈V := P.data.slice_invariant k z.val
  let p₁ : L₁→Q := W₁.originalOrbitAnchor μ hμ c
  have hqV : q∈p₁ '' (V:Set L₁) := by
    have he := P.quotient_open_eq_slice_image hμ c
    exact (congrArg (fun S : Set Q=>q∈S) he).mp hq
  obtain ⟨x,hx,hxq⟩ := hqV
  let z₀ : ActualNativeFixedLevel μ c := ⟨W₁.levelAnchor μ c x,x.property⟩
  have hz : z₀.val∈P.openFootprint :=
    (congrArg (fun S : Set L₁=>x∈S) hVeq).mp hx
  obtain ⟨R,_,hRz,_⟩ := exists_actual_original_regular_beta_window_packet hω μ hμ hᵐ c z₀ (P.regular hz)
  let W₂ := R.window
  let L₂ := W₂.Level μ c
  let E₂ := ActualStandardLevelCoordinates R.model TD
  let H₂ := R.H
  let y := R.center
  let p₂ : L₂→Q := W₂.originalOrbitAnchor μ hμ c
  have hSame : p₁ x=p₂ y :=
    congrArg (actualOriginalLiteralFixedLevelOrbitClass μ hμ c) (Subtype.ext hRz.symm)
  letI : MeasurableSpace L₂ := borel L₂
  letI : BorelSpace L₂ := ⟨rfl⟩
  letI := W₂.levelChart μ c hμ hᵐ
  letI := W₂.levelIsManifold μ c hμ hᵐ
  letI := W₂.deckLevelAction H₂ μ hμ c R.deck
  have hSm₁ := W₁.deckLevel_smooth H₁ μ hμ c P.deck hᵐ P.smoothTranslate
  have hSm₂ := W₂.deckLevel_smooth H₂ μ hμ c R.deck hᵐ R.smoothTranslate
  letI : ContinuousConstSMul H₁ L₁ := ⟨fun k=>(hSm₁ k).continuous⟩
  letI : ContinuousConstSMul H₂ L₂ := ⟨fun k=>(hSm₂ k).continuous⟩
  let Vx : Opens L₁ := ⟨(V:Set L₁)∩(chartAt E₁ x).source,V.isOpen.inter (chartAt E₁ x).open_source⟩
  obtain ⟨N₁,hN₁⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H₁) x Vx
    ⟨hx,mem_chart_source E₁ x⟩
  obtain ⟨N₂,hN₂⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H₂) y R.carrier R.center_mem
  let K := ψ.stabilizer z₀.val
  obtain ⟨hFin,hK,k₁,k₂,hKsm₁,_,hFix₁,_,_,A,hA,hβ,hOrb,⟨F⟩,_⟩ :=
    exists_actual_original_cross_window_common_stabilizer_overlap hω μ hμ hᵐ W₁ W₂
      H₁ H₂ P.deck R.deck P.smoothTranslate R.smoothTranslate c x y hSame
  letI : Finite K := hFin
  letI := W₁.commonDeckLevelAction H₁ μ hμ c P.deck K k₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c R.deck K k₂
  have hSt₁ : (MulAction.stabilizer H₁ x).map (H₁).subtype=K :=
    actual_original_level_refinement_stabilizer W₁ H₁ P.deck μ hμ c x
  have hSt₂ : (MulAction.stabilizer H₂ y).map H₂.subtype=K :=
    (actual_original_level_refinement_stabilizer W₂ H₂ R.deck μ hμ c y).trans hK
  have hRan₁ := actual_coarse_stabilizer_inclusion_range k₁ _ hSt₁
  have hRan₂ := actual_coarse_stabilizer_inclusion_range k₂ _ hSt₂
  have hCard₁ := Nat.card_congr (actualMatchedPointStabilizerEquiv x (Subgroup.inclusion k₁)
    (Subgroup.inclusion_injective k₁) hRan₁).toEquiv.symm
  have hCard₂ := Nat.card_congr (actualMatchedPointStabilizerEquiv y (Subgroup.inclusion k₂)
    (Subgroup.inclusion_injective k₂) hRan₂).toEquiv.symm
  obtain ⟨T,hT₁,hT₂⟩ := exists_actual_cross_window_invariant_open_diffeomorph A F hA hFix₁
    (fun k=>(hKsm₁ k).continuous) N₁.carrier N₂.carrier N₁.center_mem N₂.center_mem
  letI := actualCrossWindowInvariantOpenAction T.source T.source_invariant
  letI := actualCrossWindowInvariantOpenAction T.target T.target_invariant
  let x' : T.source := ⟨x,T.center_mem⟩
  have hY : y∈T.target :=
    (congrArg (fun z : L₂=>z∈(T.target:Set L₂)) T.target_center).mp (T.diffeo x').property
  let y' : T.target := ⟨y,hY⟩
  have hY' : T.diffeo x'=y' := Subtype.ext T.target_center
  have hEq (k : K) (z : T.source) : T.diffeo (k•z)=k•T.diffeo z := Subtype.ext (T.equivariant k z)
  have hFix (k : K) : k•x'=x' := Subtype.ext (hFix₁ k)
  have hCt (k : K) : Continuous (fun z : T.source=>k•z) :=
    ((hKsm₁ k).continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨S₁,S₂,hxS,hyS,hS₁,hS₂,hI₁,hI₂,hImage⟩ :=
    exists_actual_paired_invariant_image_shrink T.diffeo.toHomeomorph hEq x' hFix hCt
      ⟨(chartAt E₁ x').source,(chartAt E₁ x').open_source⟩
      ⟨(chartAt E₂ (T.diffeo x')).source,(chartAt E₂ (T.diffeo x')).open_source⟩
      (mem_chart_source E₁ x') (mem_chart_source E₂ (T.diffeo x'))
  have hyS' : y'∈S₂ := hY' ▸ hyS
  let U₁ := actualCrossWindowLiftedIsotropyNeighborhood T.source x' S₁ hxS N₁ hT₁
    (Subgroup.inclusion k₁) (fun _ _=>rfl) hRan₁ hI₁
  let U₂ := actualCrossWindowLiftedIsotropyNeighborhood T.target y' S₂ hyS' N₂ hT₂
    (Subgroup.inclusion k₂) (fun _ _=>rfl) hRan₂ hI₂
  have hU₁ : (U₁.carrier:Set L₁)⊆Vx :=
    actual_cross_window_open_subchart_mono T.source S₁ Vx (hT₁.trans hN₁)
  have hU₂ : (U₂.carrier:Set L₂)⊆R.carrier :=
    actual_cross_window_open_subchart_mono T.target S₂ R.carrier (hT₂.trans hN₂)
  obtain ⟨hp₁,ho₁⟩ := W₁.originalOrbitAnchor_continuous_open μ hμ c
  obtain ⟨hp₂,ho₂⟩ := W₂.originalOrbitAnchor_continuous_open μ hμ c
  have hF₁ := W₁.originalOrbitAnchor_fibers_are_deck_orbits H₁ P.deck μ hμ c
  have hF₂ := W₂.originalOrbitAnchor_fibers_are_deck_orbits H₂ R.deck μ hμ c
  have hSame' (z : T.source) : p₂ (T.diffeo z).val=p₁ z.val :=
    ((congrArg p₂ (T.forward_eq z)).trans (hOrb ⟨z.val,T.subset_domain z.property⟩).symm)
  let O : Opens Q := ⟨p₁ '' (U₁.carrier:Set L₁),ho₁ _ U₁.carrier.isOpen⟩
  have hO₂ : p₂ '' (U₂.carrier:Set L₂)=(O:Set Q) := by
    ext b
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      change v∈(S₂:Set T.target) at hv
      rw [hImage] at hv
      obtain ⟨z,hz,rfl⟩ := hv
      exact ⟨z.val,⟨z,hz,rfl⟩,(hSame' z).symm⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨(T.diffeo z).val,⟨T.diffeo z,by
        rw [hImage]
        exact ⟨z,hz,rfl⟩,rfl⟩,hSame' z⟩
  let α := actualOriginalWindowBeta hω μ hμ hᵐ W₁ c
  let β := actualOriginalWindowBeta hω μ hμ hᵐ W₂ c
  have hJ₁ := (W₁.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp) (1,x.val)).toLinearEquiv.finrank_eq
  have hJ₂ := (W₂.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp) (1,y.val)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (D×P.model)=Module.finrank ℝ ES at hJ₁
  change Module.finrank ℝ (D×R.model)=Module.finrank ℝ ES at hJ₂
  rw [Module.finrank_prod] at hJ₁ hJ₂
  have hB : Module.finrank ℝ P.model=Module.finrank ℝ R.model := Nat.add_left_cancel (hJ₁.trans hJ₂.symm)
  have hD : Module.finrank ℝ E₁=Module.finrank ℝ E₂ := by
    change Module.finrank ℝ (ActualStandardLevelCoordinates P.model TD)=
      Module.finrank ℝ (ActualStandardLevelCoordinates R.model TD)
    simp only [finrank_euclideanSpace_fin,hB]
  let a₁ : RealCoordinates (2*R.halfdim)≃L[ℝ]E₁ :=
    (LinearEquiv.ofFinrankEq _ _ (R.frame.toLinearEquiv.finrank_eq.trans hD.symm)).toContinuousLinearEquiv
  let a₂ := R.frame
  have hChart₁ : (U₁.carrier:Set L₁)⊆(chartAt E₁ x).source := hU₁.trans inter_subset_right
  have hChart₂ : (U₂.carrier:Set L₂)⊆(chartAt E₂ y).source := hU₂.trans R.chart_in
  have hForm : Form.pullback (T.diffeo : T.source→T.target) (actualBetaOpenSymplectic β T.target).form=
      (actualBetaOpenSymplectic α T.source).form :=
    actual_cross_window_open_diffeomorph_signed_form A T _ _ hβ
  have hMass := actual_cross_window_beta_open_inclusion_transport α β a₁ a₁ a₂ a₂ x y
    T.source T.target x' T.diffeo hForm S₁ S₂ hImage hS₁ hS₂ hChart₁ hChart₂ p₁ p₂ hp₁ hp₂ hSame'
  let σ₁ := P.selectedBeta hμ P.openFootprint c
  let σ₂ := actualBetaNativeWindowMeasure β a₂ y R.carrier
  let τ₁ := actualBetaNativeWindowMeasure α a₁ x U₁.carrier
  let τ₂ := actualBetaNativeWindowMeasure β a₂ y U₂.carrier
  have hU₁V : (U₁.carrier:Set L₁)⊆V := hU₁.trans inter_subset_left
  have hRestr₁ : σ₁.restrict U₁.carrier=τ₁ := by
    have hLoc := P.selectedBeta_on_chart hμ hω P.openFootprint P.openFootprint.isOpen.measurableSet
      Subset.rfl c a₁ x U₁.carrier hChart₁
    have hSupport : τ₁.restrict U₁.carrier=τ₁ :=
      actual_beta_native_window_measure_restrict α a₁ x U₁.carrier U₁.carrier Subset.rfl
    have hLoc' : σ₁.restrict U₁.carrier=τ₁.restrict (V:Set L₁) := by
      rw [hVeq]
      exact hLoc
    calc
      _=τ₁.restrict (V:Set L₁) := hLoc'
      _=(τ₁.restrict U₁.carrier).restrict (V:Set L₁) :=
        congrArg (fun ζ : Measure L₁=>ζ.restrict (V:Set L₁)) hSupport.symm
      _=τ₁ := by rw [Measure.restrict_restrict V.isOpen.measurableSet,inter_eq_self_of_subset_right hU₁V,hSupport]
  have hR₁ := actual_beta_refinement_comparison_of_true_measure p₁ hp₁ ho₁ hF₁ V hInvV U₁ hU₁V O rfl
    σ₁ τ₁ (fun k B _=>P.selectedBeta_deck_image hμ c hω P.openFootprint P.openFootprint.isOpen.measurableSet
      Subset.rfl P.data.saturated k B) hRestr₁
  have hβ₂ := actual_original_level_deck_preserves_signed_beta W₂ H₂ R.deck μ hμ c hω hᵐ R.smoothTranslate
  have hR₂ := actual_beta_refinement_comparison_of_true_measure p₂ hp₂ ho₂ hF₂ R.carrier R.invariant U₂ hU₂
    O hO₂ σ₂ τ₂ (fun k B _=>actual_beta_coarse_mass_preserved_by_signed_action β a₂ y R.carrier R.chart_in
      R.invariant hSm₂ hβ₂ k B) (actual_beta_native_window_measure_restrict β a₂ y U₂.carrier R.carrier hU₂)
  have hL := actual_cross_window_coarse_beta_measure_laws K p₁ p₂ V R.carrier U₁ U₂ O rfl hO₂
    σ₁ τ₁ σ₂ τ₂ hCard₁ hCard₂ hR₁ hR₂ hMass
  have hOR : (O:Set Q)⊆R.openImage := by
    intro z hz
    exact image_mono hU₂ (hO₂.symm ▸ hz)
  have hνO : ν.restrict O=(R.betaMeasure hω).restrict O := by
    rw [←hν R,Measure.restrict_restrict O.isOpen.measurableSet,inter_eq_left.mpr hOR]
  have hOpen : (O:Set Q)⊆actualCoareaOriginalQuotientOpen hμ c P.openFootprint := by
    have he := P.quotient_open_eq_slice_image hμ c
    rw [he]
    exact image_mono hU₁V
  have hxO : p₁ x∈O := ⟨x,U₁.center_mem,rfl⟩
  exact ⟨O,hxq ▸ hxO,hOpen,hL.full_coarse_restrictions_agree.trans hνO.symm⟩

#print axioms actualCoareaCanonicalQuotientBetaCondition
#print axioms ActualBookRegularSaturatedFootprint.quotientBetaPush
#print axioms ActualBookRegularSaturatedFootprint.local_quotientBetaPush_eq
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
