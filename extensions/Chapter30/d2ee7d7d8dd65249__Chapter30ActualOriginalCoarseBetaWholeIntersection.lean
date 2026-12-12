import CannasHarness.Chapter30ActualCountableBorelRestrictionUnion
import CannasHarness.Chapter30ActualOriginalCoarseBetaOverlapAtPoint

/-! The genuine original level-orbit topology is second countable
when the original ambient manifold is. Use the countable open
comparison here to prove equality on the WHOLE intersection of
two fixed original coarse-window beta measures. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualBetaBorelGluing
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualIsotropyBetaRefinement Ch30ActualEffectiveLinearModel Ch30ActualCoarseBetaAgreement

section OriginalQuotient
variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)

theorem actual_original_literal_orbit_second_countable [SecondCountableTopology M]
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :
    SecondCountableTopology (ActualOriginalLiteralMomentOrbitSpace μ hμ c) := by
  let L := ActualNativeFixedLevel μ c
  letI : SecondCountableTopology L := Subtype.secondCountableTopology {x : M | μ x=c}
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  letI : ContinuousConstSMul G L := actual_original_literal_fixed_level_continuous_const_smul μ hμ c
  have h : IsOpenQuotientMap (actualOriginalLiteralFixedLevelOrbitClass μ hμ c : L→Q) :=
    MulAction.isOpenQuotientMap_quotientMk
  exact h.isQuotientMap.secondCountableTopology h.isOpenMap
end OriginalQuotient

section Support
variable {H E L Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]
  [TopologicalSpace Q] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace Q] [BorelSpace Q]

theorem actual_normalized_beta_window_measure_supported_on_image
    {m : ℕ} (β : SymplecticForm E L) (a : RealCoordinates (2*m)≃L[ℝ]E) (x : L)
    (V : Opens L) (p : L→Q) (hp : Continuous p) (ho : IsOpenMap p) :
    let σ := actualFiniteChartPushforward H p (actualBetaNativeWindowMeasure β a x V)
    σ.restrict (p '' (V:Set L))=σ := by
  let τ := actualBetaNativeWindowMeasure β a x V
  have hτ : τ.restrict (V:Set L)=τ :=
    actual_beta_native_window_measure_restrict β a x V V subset_rfl
  have hW : MeasurableSet (p '' (V:Set L)) := (ho _ V.isOpen).measurableSet
  let A := p ⁻¹' (p '' (V:Set L))
  have hA : MeasurableSet A := hp.measurable hW
  have hAV : (V:Set L)⊆A := subset_preimage_image p V
  have hS : τ.restrict A=τ := by
    calc
      τ.restrict A=(τ.restrict (V:Set L)).restrict A := congrArg (fun μ : Measure L=>μ.restrict A) hτ.symm
      _=τ := by rw [Measure.restrict_restrict hA,inter_eq_self_of_subset_right hAV,hτ]
  change (((Nat.card H:ℝ≥0∞)⁻¹) • Measure.map p τ).restrict (p '' (V:Set L))=_
  rw [Measure.restrict_smul,Measure.restrict_map hp.measurable hW,hS]
  rfl
end Support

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

def actualOriginalCoarseBetaImage
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD)
    (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁) (V : Opens (W.Level μ c)) :
    Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
  ⟨W.originalOrbitAnchor μ hμ c '' (V:Set (W.Level μ c)),
    (W.originalOrbitAnchor_continuous_open μ hμ c).2 _ V.isOpen⟩

def actualOriginalCoarseBetaMeasure
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (H : Subgroup G) (u : W.Level μ c) (V : Opens (W.Level μ c))
    {m : ℕ} (a : RealCoordinates (2*m)≃L[ℝ]K₁S) :
    letI := borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    Measure (ActualOriginalLiteralMomentOrbitSpace μ hμ c) := by
  letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
    borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
  letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
  letI := W.levelChart μ c hμ hmul
  letI : IsManifold 𝓘(ℝ,K₁S) ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
  exact actualFiniteChartPushforward H (W.originalOrbitAnchor μ hμ c)
    (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W c) a u V)

theorem actual_original_coarse_beta_measures_agree_on_whole_intersection [SecondCountableTopology M]
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : W₁.DeckCover H₁) (hC₂ : W₂.DeckCover H₂)
    (hs₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hs₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c)
    (V₁ : Opens (W₁.Level μ c)) (V₂ : Opens (W₂.Level μ c))
    (hV₁ : letI := W₁.levelChart μ c hμ hmul; (V₁:Set (W₁.Level μ c))⊆(chartAt K₁S u).source)
    (hV₂ : letI := W₂.levelChart μ c hμ hmul; (V₂:Set (W₂.Level μ c))⊆(chartAt K₂S v).source)
    (hi₁ : letI := W₁.deckLevelAction H₁ μ hμ c hC₁; ∀ (k : H₁) z,k•z∈V₁ ↔ z∈V₁)
    (hi₂ : letI := W₂.deckLevelAction H₂ μ hμ c hC₂; ∀ (k : H₂) z,k•z∈V₂ ↔ z∈V₂)
    {m₁ m₂ : ℕ} (a₁ : RealCoordinates (2*m₁)≃L[ℝ]K₁S) (a₂ : RealCoordinates (2*m₂)≃L[ℝ]K₂S) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI : MeasurableSpace Q := borel Q
    let I := actualOriginalCoarseBetaImage μ hμ c W₁ V₁ ⊓ actualOriginalCoarseBetaImage μ hμ c W₂ V₂
    let μ₁ := actualOriginalCoarseBetaMeasure hω μ hμ hmul c W₁ H₁ u V₁ a₁
    let μ₂ := actualOriginalCoarseBetaMeasure hω μ hμ hmul c W₂ H₂ v V₂ a₂
    μ₁.restrict I=μ₂.restrict I ∧
    Measure.comap (Subtype.val : I→Q) μ₁=Measure.comap (Subtype.val : I→Q) μ₂ := by
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  letI : SecondCountableTopology Q := actual_original_literal_orbit_second_countable μ hμ c
  let I := actualOriginalCoarseBetaImage μ hμ c W₁ V₁ ⊓ actualOriginalCoarseBetaImage μ hμ c W₂ V₂
  let μ₁ := actualOriginalCoarseBetaMeasure hω μ hμ hmul c W₁ H₁ u V₁ a₁
  let μ₂ := actualOriginalCoarseBetaMeasure hω μ hμ hmul c W₂ H₂ v V₂ a₂
  have hAgree : μ₁.restrict I=μ₂.restrict I := by
    apply actual_Borel_agreement_on_entire_open I μ₁ μ₂
    intro x hx
    obtain ⟨O,hxO,hSub,hEq,_⟩ := actual_original_cross_window_coarse_beta_agreement_at_quotient_point
      hω μ hμ hmul W₁ W₂ H₁ H₂ hC₁ hC₂ hs₁ hs₂ c u v V₁ V₂ hV₁ hV₂ hi₁ hi₂ a₁ a₂ x hx
    exact ⟨O,hxO,hSub,hEq⟩
  exact ⟨hAgree,(actual_measure_open_comap_eq_iff_restrict I μ₁ μ₂).mpr hAgree⟩

#print axioms actual_original_literal_orbit_second_countable
#print axioms actual_normalized_beta_window_measure_supported_on_image
#print axioms actualOriginalCoarseBetaImage
#print axioms actualOriginalCoarseBetaMeasure
#print axioms actual_original_coarse_beta_measures_agree_on_whole_intersection
end CannasHarness.Smooth.Ch30ActualBetaBorelGluing
