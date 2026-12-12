import CannasHarness.Chapter30ActualOriginalCoarseBetaOverlapAtPoint

/-! Audit the fixed incoming measures starting with literal
original phase/deck data and a point of their actual image
intersection. Also check the two exact local coset counts and
the common stabilizer divisor, independently of any global atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement.Independent
open Ch30FiniteCoverVolume Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualIsotropyBetaRefinement Ch30ActualLiteralSliceIsotropy

section Index
variable {H₁ H₂ L₁ L₂ Q : Type*} [Group H₁] [Group H₂] [MulAction H₁ L₁] [MulAction H₂ L₂]
  [TopologicalSpace L₁] [TopologicalSpace L₂] [TopologicalSpace Q]
  [MeasurableSpace L₁] [MeasurableSpace L₂] [MeasurableSpace Q]
variable {x : L₁} {y : L₂}

theorem raw_same_stabilizer_coset_calibration (K : Type*)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (V₁ : Opens L₁) (V₂ : Opens L₂)
    (U₁ : ActualFiniteIsotropyNeighborhood H₁ x) (U₂ : ActualFiniteIsotropyNeighborhood H₂ y)
    (O : Opens Q) (hO₁ : p₁ '' (U₁.carrier:Set L₁)=(O:Set Q))
    (hO₂ : p₂ '' (U₂.carrier:Set L₂)=(O:Set Q)) (σ₁ τ₁ : Measure L₁) (σ₂ τ₂ : Measure L₂)
    (hL : ActualCrossWindowCoarseBetaMeasureLaws K p₁ p₂ V₁ V₂ U₁ U₂ O hO₁ hO₂ σ₁ τ₁ σ₂ τ₂) :
    let K₁ := MulAction.stabilizer H₁ x
    let K₂ := MulAction.stabilizer H₂ y
    Nat.card H₁=Nat.card (H₁ ⧸ K₁)*Nat.card K ∧
    Nat.card H₂=Nat.card (H₂ ⧸ K₂)*Nat.card K ∧
    (∀ B : Set Q,MeasurableSet B →
      σ₁ (p₁ ⁻¹' (B∩(O:Set Q)))=(Nat.card (H₁ ⧸ K₁):ℝ≥0∞)*τ₁ (p₁ ⁻¹' B) ∧
      σ₂ (p₂ ⁻¹' (B∩(O:Set Q)))=(Nat.card (H₂ ⧸ K₂):ℝ≥0∞)*τ₂ (p₂ ⁻¹' B)) ∧
    Measure.map p₁ τ₁=Measure.map p₂ τ₂ := by
  refine ⟨?_,?_,fun B hB=>⟨hL.refine_left.total_mass_index B hB,hL.refine_right.total_mass_index B hB⟩,
    hL.unnormalized_small_push_agrees⟩
  · rw [←hL.order_left]
    exact (MulAction.stabilizer H₁ x).card_eq_card_quotient_mul_card_subgroup
  · rw [←hL.order_right]
    exact (MulAction.stabilizer H₂ y).card_eq_card_quotient_mul_card_subgroup
end Index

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
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "K₁S" => ActualStandardLevelCoordinates B₁ TD
local notation "K₂S" => ActualStandardLevelCoordinates B₂ TD

theorem raw_two_original_deck_measures_agree_in_actual_open
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M) (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O₁ O₂ : Opens M) (s₁ : X₁→M) (s₂ : X₂→M)
    (q₁ : G×X₁→O₁) (q₂ : G×X₂→O₂)
    (hQ₁ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₁)) IS ∞ q₁)
    (hQ₂ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B₂)) IS ∞ q₂)
    (hE₁ : (Subtype.val : O₁→M)∘q₁=fun t=>ψ.action t.1 (s₁ t.2))
    (hE₂ : (Subtype.val : O₂→M)∘q₂=fun t=>ψ.action t.1 (s₂ t.2))
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : letI := actualDiagonalSliceAction (S:=X₁) H₁; IsQuotientCoveringMap q₁ H₁)
    (hC₂ : letI := actualDiagonalSliceAction (S:=X₂) H₂; IsQuotientCoveringMap q₂ H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : ActualNativeFixedLevel (μ∘s₁) c) (v : ActualNativeFixedLevel (μ∘s₂) c)
    (V₁ : Opens (ActualNativeFixedLevel (μ∘s₁) c)) (V₂ : Opens (ActualNativeFixedLevel (μ∘s₂) c))
    (hV₁ : let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
           letI := W.levelChart μ c hμ hmul
           (V₁:Set (ActualNativeFixedLevel (μ∘s₁) c))⊆(chartAt K₁S u).source)
    (hV₂ : let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
           letI := W.levelChart μ c hμ hmul
           (V₂:Set (ActualNativeFixedLevel (μ∘s₂) c))⊆(chartAt K₂S v).source)
    (hi₁ : ∀ (k : H₁) (x : ActualNativeFixedLevel (μ∘s₁) c),
      (k•x.val)∈(Subtype.val : ActualNativeFixedLevel (μ∘s₁) c→X₁) '' (V₁:Set _) ↔ x∈V₁)
    (hi₂ : ∀ (k : H₂) (x : ActualNativeFixedLevel (μ∘s₂) c),
      (k•x.val)∈(Subtype.val : ActualNativeFixedLevel (μ∘s₂) c→X₂) '' (V₂:Set _) ↔ x∈V₂)
    {m₁ m₂ : ℕ} (a₁ : RealCoordinates (2*m₁)≃L[ℝ]K₁S) (a₂ : RealCoordinates (2*m₂)≃L[ℝ]K₂S)
    (q : ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    (hq : q∈((fun x : ActualNativeFixedLevel (μ∘s₁) c=>
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ x.val,x.property⟩) '' (V₁:Set _)) ∩
      ((fun x : ActualNativeFixedLevel (μ∘s₂) c=>
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ x.val,x.property⟩) '' (V₂:Set _))) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
    let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
    let p₁ : W₁.Level μ c→Q := fun x=>actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ x.val,x.property⟩
    let p₂ : W₂.Level μ c→Q := fun x=>actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ x.val,x.property⟩
    letI : MeasurableSpace Q := borel Q
    letI : MeasurableSpace (W₁.Level μ c) := borel (W₁.Level μ c)
    letI : MeasurableSpace (W₂.Level μ c) := borel (W₂.Level μ c)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold 𝓘(ℝ,K₁S) ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold 𝓘(ℝ,K₂S) ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    let β₁ := actualOriginalWindowBeta hω μ hμ hmul W₁ c
    let β₂ := actualOriginalWindowBeta hω μ hμ hmul W₂ c
    let ν₁ := (Nat.card H₁:ℝ≥0∞)⁻¹ • Measure.map p₁ (actualBetaNativeWindowMeasure β₁ a₁ u V₁)
    let ν₂ := (Nat.card H₂:ℝ≥0∞)⁻¹ • Measure.map p₂ (actualBetaNativeWindowMeasure β₂ a₂ v V₂)
    ∃ P : Opens Q,q∈P ∧ (P:Set Q)⊆(p₁ '' (V₁:Set _))∩(p₂ '' (V₂:Set _)) ∧
      ν₁.restrict P=ν₂.restrict P ∧ Measure.comap (Subtype.val : P→Q) ν₁=Measure.comap (Subtype.val : P→Q) ν₂ := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
  letI := W₁.deckLevelAction H₁ μ hμ c hC₁
  letI := W₂.deckLevelAction H₂ μ hμ c hC₂
  have hI₁ (k : H₁) (x : W₁.Level μ c) : k•x∈V₁ ↔ x∈V₁ := by
    refine ⟨fun hx=>(hi₁ k x).mp ⟨k•x,hx,rfl⟩,fun hx=>?_⟩
    obtain ⟨y,hy,he⟩ := (hi₁ k x).mpr hx
    have h : y=k•x := Subtype.ext he
    exact h ▸ hy
  have hI₂ (k : H₂) (x : W₂.Level μ c) : k•x∈V₂ ↔ x∈V₂ := by
    refine ⟨fun hx=>(hi₂ k x).mp ⟨k•x,hx,rfl⟩,fun hx=>?_⟩
    obtain ⟨y,hy,he⟩ := (hi₂ k x).mpr hx
    have h : y=k•x := Subtype.ext he
    exact h ▸ hy
  exact actual_original_cross_window_coarse_beta_agreement_at_quotient_point hω μ hμ hmul W₁ W₂
    H₁ H₂ hC₁ hC₂ hS₁ hS₂ c u v V₁ V₂ hV₁ hV₂ hI₁ hI₂ a₁ a₂ q hq

#print axioms raw_same_stabilizer_coset_calibration
#print axioms raw_two_original_deck_measures_agree_in_actual_open
end CannasHarness.Smooth.Ch30ActualCoarseBetaAgreement.Independent
