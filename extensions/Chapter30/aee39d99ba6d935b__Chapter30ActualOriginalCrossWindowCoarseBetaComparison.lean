import CannasHarness.Chapter30ActualCrossWindowCoarseBetaComparison
import CannasHarness.Chapter30ActualOriginalDeckBetaIsotropyRefinement

/-! Start with two distinct original regular phase/deck windows,
their existing coarse chart opens and an actual common orbit.
Re-center at its two representatives, retain the same full
actual ambient stabilizer, and transport both restricted beta
measures through the genuine signed native transition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualLiteralSliceIsotropy
open Ch30ActualIsotropyBetaRefinement Ch30ActualReducedBeta

section Maps
variable {G : Type*} [Group G]
theorem actual_coarse_stabilizer_inclusion_range {H K : Subgroup G} (hInc : K≤H)
    (S : Subgroup H) (hEq : S.map H.subtype=K) (a : H) :
    a∈S ↔ ∃ k : K,Subgroup.inclusion hInc k=a := by
  constructor
  · intro ha
    have hk : (a:G)∈K := hEq ▸ (show (a:G)∈S.map H.subtype from ⟨a,ha,rfl⟩)
    exact ⟨⟨a.val,hk⟩,rfl⟩
  · rintro ⟨k,rfl⟩
    have h : (k:G)∈S.map H.subtype := hEq.symm ▸ k.property
    obtain ⟨b,hb,he⟩ := h
    have he' : b=Subgroup.inclusion hInc k := Subtype.ext he
    exact he' ▸ hb
end Maps

variable {G D B₁ B₂ X₁ X₂ M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁] [IsManifold 𝓘(ℝ,B₁) ∞ X₁] [T2Space X₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂] [IsManifold 𝓘(ℝ,B₂) ∞ X₂] [T2Space X₂]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD
local notation "IK₁" => 𝓘(ℝ,K₁S)
local notation "IK₂" => 𝓘(ℝ,K₂S)

theorem actual_original_cross_window_coarse_beta_agreement
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : W₁.DeckCover H₁) (hC₂ : W₂.DeckCover H₂)
    (hs₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hs₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u x₁ : W₁.Level μ c) (v x₂ : W₂.Level μ c)
    (V₁ : Opens (W₁.Level μ c)) (V₂ : Opens (W₂.Level μ c)) (hx₁ : x₁∈V₁) (hx₂ : x₂∈V₂)
    (hV₁ : letI := W₁.levelChart μ c hμ hmul; (V₁:Set (W₁.Level μ c))⊆(chartAt K₁S u).source)
    (hV₂ : letI := W₂.levelChart μ c hμ hmul; (V₂:Set (W₂.Level μ c))⊆(chartAt K₂S v).source)
    (hi₁ : letI := W₁.deckLevelAction H₁ μ hμ c hC₁; ∀ (k : H₁) z,k•z∈V₁ ↔ z∈V₁)
    (hi₂ : letI := W₂.deckLevelAction H₂ μ hμ c hC₂; ∀ (k : H₂) z,k•z∈V₂ ↔ z∈V₂)
    {m : ℕ} (a₁ : RealCoordinates (2*m)≃L[ℝ]K₁S) (a₂ : RealCoordinates (2*m)≃L[ℝ]K₂S)
    (hSame : W₁.originalOrbitAnchor μ hμ c x₁=W₂.originalOrbitAnchor μ hμ c x₂) :
    let K := ψ.stabilizer (W₁.levelAnchor μ c x₁)
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    letI := W₁.deckLevelAction H₁ μ hμ c hC₁
    letI := W₂.deckLevelAction H₂ μ hμ c hC₂
    letI : MeasurableSpace (W₁.Level μ c) := borel (W₁.Level μ c)
    letI : MeasurableSpace (W₂.Level μ c) := borel (W₂.Level μ c)
    letI : MeasurableSpace Q := borel Q
    (MulAction.stabilizer H₁ x₁).map H₁.subtype=K ∧
    (MulAction.stabilizer H₂ x₂).map H₂.subtype=K ∧
    ∃ (α : SymplecticForm K₁S (W₁.Level μ c)) (β : SymplecticForm K₂S (W₂.Level μ c)),
      α.form=Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) η.form ∧
      β.form=Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) η.form ∧
      ActualCrossWindowCoarseBetaAgreement (H₁:=H₁) (H₂:=H₂) K α β a₁ a₂ u v V₁ V₂
        (W₁.originalOrbitAnchor μ hμ c) (W₂.originalOrbitAnchor μ hμ c) x₁ x₂ := by
  let K := ψ.stabilizer (W₁.levelAnchor μ c x₁)
  let L₁ := W₁.Level μ c
  let L₂ := W₂.Level μ c
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI : IsManifold IK₁ ∞ L₁ := W₁.levelIsManifold μ c hμ hmul
  letI : IsManifold IK₂ ∞ L₂ := W₂.levelIsManifold μ c hμ hmul
  letI := W₁.deckLevelAction H₁ μ hμ c hC₁
  letI := W₂.deckLevelAction H₂ μ hμ c hC₂
  letI : MeasurableSpace L₁ := borel L₁
  letI : MeasurableSpace L₂ := borel L₂
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace L₁ := ⟨rfl⟩
  letI : BorelSpace L₂ := ⟨rfl⟩
  letI : BorelSpace Q := ⟨rfl⟩
  have hSm₁ := W₁.deckLevel_smooth H₁ μ hμ c hC₁ hmul hs₁
  have hSm₂ := W₂.deckLevel_smooth H₂ μ hμ c hC₂ hmul hs₂
  letI : ContinuousConstSMul H₁ L₁ := ⟨fun k=>(hSm₁ k).continuous⟩
  letI : ContinuousConstSMul H₂ L₂ := ⟨fun k=>(hSm₂ k).continuous⟩
  obtain ⟨N₁,hN₁⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H₁) x₁ V₁ hx₁
  obtain ⟨N₂,hN₂⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H₂) x₂ V₂ hx₂
  obtain ⟨hFin,hK,k₁,k₂,hKsm₁,_,hFix₁,_,g,A,hA,hβ,hOrb,⟨F⟩,_⟩ :=
    exists_actual_original_cross_window_common_stabilizer_overlap hω μ hμ hmul W₁ W₂
      H₁ H₂ hC₁ hC₂ hs₁ hs₂ c x₁ x₂ hSame
  letI : Finite K := hFin
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K k₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K k₂
  have hSt₁ : (MulAction.stabilizer H₁ x₁).map H₁.subtype=K :=
    actual_original_level_refinement_stabilizer W₁ H₁ hC₁ μ hμ c x₁
  have hSt₂ : (MulAction.stabilizer H₂ x₂).map H₂.subtype=K :=
    (actual_original_level_refinement_stabilizer W₂ H₂ hC₂ μ hμ c x₂).trans hK
  have hRan₁ := actual_coarse_stabilizer_inclusion_range k₁ _ hSt₁
  have hRan₂ := actual_coarse_stabilizer_inclusion_range k₂ _ hSt₂
  have hCard₁ := Nat.card_congr (actualMatchedPointStabilizerEquiv x₁ (Subgroup.inclusion k₁)
    (Subgroup.inclusion_injective k₁) hRan₁).toEquiv.symm
  have hCard₂ := Nat.card_congr (actualMatchedPointStabilizerEquiv x₂ (Subgroup.inclusion k₂)
    (Subgroup.inclusion_injective k₂) hRan₂).toEquiv.symm
  obtain ⟨P,hP₁,hP₂⟩ := exists_actual_cross_window_invariant_open_diffeomorph A F hA hFix₁
    (fun k=>(hKsm₁ k).continuous) N₁.carrier N₂.carrier N₁.center_mem N₂.center_mem
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  let x : P.source := ⟨x₁,P.center_mem⟩
  have hy : x₂∈P.target :=
    (congrArg (fun z : L₂=>z∈(P.target:Set L₂)) P.target_center).mp (P.diffeo x).property
  let y : P.target := ⟨x₂,hy⟩
  have hy' : P.diffeo x=y := Subtype.ext P.target_center
  have hE (k : K) (z : P.source) : P.diffeo (k•z)=k•P.diffeo z := Subtype.ext (P.equivariant k z)
  have hFix (k : K) : k•x=x := Subtype.ext (hFix₁ k)
  have hC (k : K) : Continuous (fun z : P.source=>k•z) :=
    ((hKsm₁ k).continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨S₁,S₂,hxS,hyS,hS₁,hS₂,hI₁,hI₂,hImage⟩ :=
    exists_actual_paired_invariant_image_shrink P.diffeo.toHomeomorph hE x hFix hC
      ⟨(chartAt K₁S x).source,(chartAt K₁S x).open_source⟩
      ⟨(chartAt K₂S (P.diffeo x)).source,(chartAt K₂S (P.diffeo x)).open_source⟩
      (mem_chart_source K₁S x) (mem_chart_source K₂S (P.diffeo x))
  have hyS' : y∈S₂ := hy' ▸ hyS
  let U₁ := actualCrossWindowLiftedIsotropyNeighborhood P.source x S₁ hxS N₁ hP₁
    (Subgroup.inclusion k₁) (fun _ _=>rfl) hRan₁ hI₁
  let U₂ := actualCrossWindowLiftedIsotropyNeighborhood P.target y S₂ hyS' N₂ hP₂
    (Subgroup.inclusion k₂) (fun _ _=>rfl) hRan₂ hI₂
  have hU₁ : (U₁.carrier:Set L₁)⊆V₁ :=
    actual_cross_window_open_subchart_mono P.source S₁ V₁ (hP₁.trans hN₁)
  have hU₂ : (U₂.carrier:Set L₂)⊆V₂ :=
    actual_cross_window_open_subchart_mono P.target S₂ V₂ (hP₂.trans hN₂)
  let p₁ : L₁→Q := W₁.originalOrbitAnchor μ hμ c
  let p₂ : L₂→Q := W₂.originalOrbitAnchor μ hμ c
  obtain ⟨hp₁,ho₁⟩ := W₁.originalOrbitAnchor_continuous_open μ hμ c
  obtain ⟨hp₂,ho₂⟩ := W₂.originalOrbitAnchor_continuous_open μ hμ c
  have hF₁ := W₁.originalOrbitAnchor_fibers_are_deck_orbits H₁ hC₁ μ hμ c
  have hF₂ := W₂.originalOrbitAnchor_fibers_are_deck_orbits H₂ hC₂ μ hμ c
  have hSame' (z : P.source) : p₂ (P.diffeo z).val=p₁ z.val :=
    ((congrArg p₂ (P.forward_eq z)).trans (hOrb ⟨z.val,P.subset_domain z.property⟩).symm)
  let O : Opens Q := ⟨p₁ '' (U₁.carrier:Set L₁),ho₁ _ U₁.carrier.isOpen⟩
  have hO₂ : p₂ '' (U₂.carrier:Set L₂)=(O:Set Q) := by
    ext q
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      change w∈(S₂:Set P.target) at hw
      rw [hImage] at hw
      obtain ⟨z,hz,rfl⟩ := hw
      exact ⟨z.val,⟨z,hz,rfl⟩,(hSame' z).symm⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨(P.diffeo z).val,⟨P.diffeo z,by
        rw [hImage]
        exact ⟨z,hz,rfl⟩,rfl⟩,hSame' z⟩
  let α : SymplecticForm K₁S L₁ := ⟨_,(W₁.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1⟩
  let β : SymplecticForm K₂S L₂ := ⟨_,(W₂.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1⟩
  have hForm : Form.pullback (P.diffeo : P.source→P.target) (actualBetaOpenSymplectic β P.target).form=
      (actualBetaOpenSymplectic α P.source).form :=
    actual_cross_window_open_diffeomorph_signed_form A P _ _ hβ
  have hMass := actual_cross_window_beta_open_inclusion_transport α β a₁ a₁ a₂ a₂ u v
    P.source P.target x P.diffeo hForm S₁ S₂ hImage hS₁ hS₂ (hU₁.trans hV₁) (hU₂.trans hV₂)
    p₁ p₂ hp₁ hp₂ hSame'
  let σ₁ := actualBetaNativeWindowMeasure α a₁ u V₁
  let σ₂ := actualBetaNativeWindowMeasure β a₂ v V₂
  let τ₁ := actualBetaNativeWindowMeasure α a₁ u U₁.carrier
  let τ₂ := actualBetaNativeWindowMeasure β a₂ v U₂.carrier
  have hβ₁ := actual_original_level_deck_preserves_signed_beta W₁ H₁ hC₁ μ hμ c hω hmul hs₁
  have hβ₂ := actual_original_level_deck_preserves_signed_beta W₂ H₂ hC₂ μ hμ c hω hmul hs₂
  have hR₁ := actual_beta_refinement_comparison_of_true_measure p₁ hp₁ ho₁ hF₁ V₁ hi₁ U₁ hU₁
    O rfl σ₁ τ₁ (fun k C _=>actual_beta_coarse_mass_preserved_by_signed_action α a₁ u V₁ hV₁
      hi₁ hSm₁ hβ₁ k C) (actual_beta_native_window_measure_restrict α a₁ u U₁.carrier V₁ hU₁)
  have hR₂ := actual_beta_refinement_comparison_of_true_measure p₂ hp₂ ho₂ hF₂ V₂ hi₂ U₂ hU₂
    O hO₂ σ₂ τ₂ (fun k C _=>actual_beta_coarse_mass_preserved_by_signed_action β a₂ v V₂ hV₂
      hi₂ hSm₂ hβ₂ k C) (actual_beta_native_window_measure_restrict β a₂ v U₂.carrier V₂ hU₂)
  have hxO : p₁ x₁∈O := ⟨x₁,U₁.center_mem,rfl⟩
  have hSub : (O:Set Q)⊆(p₁ '' (V₁:Set L₁)) ∩ (p₂ '' (V₂:Set L₂)) := by
    intro z hz
    exact ⟨image_mono hU₁ hz,image_mono hU₂ (hO₂.symm ▸ hz)⟩
  exact ⟨hSt₁,hSt₂,α,β,rfl,rfl,U₁,U₂,O,rfl,hO₂,hxO,hSame ▸ hxO,hSub,
    actual_cross_window_coarse_beta_measure_laws K p₁ p₂ V₁ V₂ U₁ U₂ O rfl hO₂ σ₁ τ₁ σ₂ τ₂
      hCard₁ hCard₂ hR₁ hR₂ hMass⟩

#print axioms actual_coarse_stabilizer_inclusion_range
#print axioms actual_original_cross_window_coarse_beta_agreement
end CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
