import CannasHarness.Chapter30ActualOriginalCrossWindowCoarseBetaComparison

/-! The two coarse measures are fixed BEFORE choosing a point
of their actual overlapping image. Their locally equal pieces
are restrictions of those same measures, not a new measure for
each choice of representatives. No global pasting is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualIsotropyBetaRefinement
open Ch30ActualEffectiveLinearModel

section Fixed
variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L]

theorem actual_same_native_beta_form_eq (α β : SymplecticForm E L) (h : α.form=β.form) : α=β := by
  cases α with
  | mk A hA =>
    cases β with
    | mk B hB =>
      change A=B at h
      subst B
      rfl
end Fixed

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

omit [T2Space X₁] in
def actualOriginalWindowBeta
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁) (c : TD) :
    letI := W.levelChart μ c hμ hmul
    letI : IsManifold IK₁ ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
    SymplecticForm K₁S (W.Level μ c) := by
  letI := W.levelChart μ c hμ hmul
  letI : IsManifold IK₁ ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
  exact ⟨Form.pullback (E:=K₁S) (W.levelAnchor μ c) η.form,
    (W.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1⟩

theorem actual_original_cross_window_coarse_beta_agreement_at_quotient_point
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
    {m₁ m₂ : ℕ} (a₁ : RealCoordinates (2*m₁)≃L[ℝ]K₁S) (a₂ : RealCoordinates (2*m₂)≃L[ℝ]K₂S)
    (q : ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    (hq : q∈(W₁.originalOrbitAnchor μ hμ c '' (V₁:Set (W₁.Level μ c))) ∩
      (W₂.originalOrbitAnchor μ hμ c '' (V₂:Set (W₂.Level μ c)))) :
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    letI : MeasurableSpace Q := borel Q
    letI : MeasurableSpace (W₁.Level μ c) := borel (W₁.Level μ c)
    letI : MeasurableSpace (W₂.Level μ c) := borel (W₂.Level μ c)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    let p₁ := W₁.originalOrbitAnchor μ hμ c
    let p₂ := W₂.originalOrbitAnchor μ hμ c
    let ν₁ := actualFiniteChartPushforward H₁ p₁
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W₁ c) a₁ u V₁)
    let ν₂ := actualFiniteChartPushforward H₂ p₂
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hmul W₂ c) a₂ v V₂)
    ∃ O : Opens Q,q∈O ∧ (O:Set Q)⊆(p₁ '' (V₁:Set (W₁.Level μ c))) ∩ (p₂ '' (V₂:Set (W₂.Level μ c))) ∧
      ν₁.restrict O=ν₂.restrict O ∧
      Measure.comap (Subtype.val : O→Q) ν₁=Measure.comap (Subtype.val : O→Q) ν₂ := by
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI : MeasurableSpace Q := borel Q
  letI : MeasurableSpace (W₁.Level μ c) := borel (W₁.Level μ c)
  letI : MeasurableSpace (W₂.Level μ c) := borel (W₂.Level μ c)
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
  letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
  letI := W₁.deckLevelAction H₁ μ hμ c hC₁
  letI := W₂.deckLevelAction H₂ μ hμ c hC₂
  obtain ⟨x₁,hx₁,hq₁⟩ := hq.1
  obtain ⟨x₂,hx₂,hq₂⟩ := hq.2
  have hJ₁ := (W₁.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp) (1,x₁.val)).toLinearEquiv.finrank_eq
  have hJ₂ := (W₂.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp) (1,x₂.val)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (D×B₁)=Module.finrank ℝ ES at hJ₁
  change Module.finrank ℝ (D×B₂)=Module.finrank ℝ ES at hJ₂
  rw [Module.finrank_prod] at hJ₁ hJ₂
  have hB : Module.finrank ℝ B₁=Module.finrank ℝ B₂ := Nat.add_left_cancel (hJ₁.trans hJ₂.symm)
  have hD : Module.finrank ℝ K₁S=Module.finrank ℝ K₂S := by simp only [finrank_euclideanSpace_fin,hB]
  have hM₁ := a₁.toLinearEquiv.finrank_eq
  have hM₂ := a₂.toLinearEquiv.finrank_eq
  simp only [finrank_euclideanSpace_fin] at hM₁ hM₂
  have hm : m₁=m₂ := by omega
  subst m₂
  obtain ⟨_,_,α,β,hα,hβ,h⟩ := actual_original_cross_window_coarse_beta_agreement hω μ hμ hmul
    W₁ W₂ H₁ H₂ hC₁ hC₂ hs₁ hs₂ c u x₁ v x₂ V₁ V₂ hx₁ hx₂ hV₁ hV₂ hi₁ hi₂ a₁ a₂
      (hq₁.trans hq₂.symm)
  have hα' : α=actualOriginalWindowBeta hω μ hμ hmul W₁ c :=
    actual_same_native_beta_form_eq α _ hα
  have hβ' : β=actualOriginalWindowBeta hω μ hμ hmul W₂ c :=
    actual_same_native_beta_form_eq β _ hβ
  rw [hα',hβ'] at h
  obtain ⟨U₁,U₂,O,hO₁,hO₂,hx,_,hS,hL⟩ := h
  exact ⟨O,hq₁ ▸ hx,hS,hL.full_coarse_restrictions_agree,hL.full_on_same_literal_open⟩

#print axioms actual_same_native_beta_form_eq
#print axioms actualOriginalWindowBeta
#print axioms actual_original_cross_window_coarse_beta_agreement_at_quotient_point
end CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement
