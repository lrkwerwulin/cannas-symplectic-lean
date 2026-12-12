import CannasHarness.Chapter30ActualNativeChartHaarPushforward
import CannasHarness.Chapter30ActualOriginalEffectiveRegularLevelChart

/-! On a true open part of the original moment-level orbit space,
the same coordinate-Haar pushforward can be divided by the full
stabilizer or by the actual effective group. Only the latter
degree counts principal points and separated sheets. This does
not claim equality of unrelated Haar measures across charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart
open Ch30ActualLiteralImageLevelOrbitQuotient

structure ActualFiniteChartMeasureBridge {K E T Q : Type*} [Group K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T] [TopologicalSpace Q]
    [MeasurableSpace T] [MeasurableSpace Q]
    (r : K→*(E≃L[ℝ]E)) (p : T→Q) (A : Set T) (σ : Measure T) : Prop where
  full_card : Nat.card K=Nat.card (ActualEffectiveLinearGroup r)*Nat.card r.ker
  factor : actualFiniteChartPushforward K p σ =
    (Nat.card r.ker : ℝ≥0∞)⁻¹ • actualFiniteChartPushforward (ActualEffectiveLinearGroup r) p σ
  source : p ⁻¹' (p '' A)=A
  principal_open : IsOpen (p '' A)
  principal_dense : Dense (p '' A)
  principal_conull : (Measure.map p σ) (p '' A)ᶜ=0 ∧
    actualFiniteChartPushforward K p σ (p '' A)ᶜ=0 ∧
    actualFiniteChartPushforward (ActualEffectiveLinearGroup r) p σ (p '' A)ᶜ=0
  principal_count : ∀ q∈p '' A,
    Nat.card (p ⁻¹' {q})=Nat.card (ActualEffectiveLinearGroup r) ∧
    Nat.card K=Nat.card (p ⁻¹' {q})*Nat.card r.ker
  sheets : ∀ x∈A,∃ U : Opens T,x∈U ∧ (U:Set T)⊆A ∧ InjOn p U ∧
    IsOpen (p '' U) ∧
    (actualFiniteChartPushforward (ActualEffectiveLinearGroup r) p σ).restrict (p '' U)=
      Measure.map p (σ.restrict U) ∧
    (actualFiniteChartPushforward K p σ).restrict (p '' U)=
      (Nat.card r.ker : ℝ≥0∞)⁻¹ • Measure.map p (σ.restrict U)

section Model
variable {H E L Q : Type*} [Group H] [Finite H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  {x : L} (hs : ∀ a : MulAction.stabilizer H x,ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun y : L=>a.val•y))
  (C : ActualSeparatedIsotropyLinearization H E x)
local notation "K" => MulAction.stabilizer H x
local notation "R" => actualNativeStabilizerLinearRep x hs
local notation "Keff" => ActualEffectiveLinearGroup R
local notation "T" => actualIsotropyLinearTarget C
local notation "A" => actualNativeEffectiveTargetRegular hs C
local notation "pₑ" => actualNativeOrbitClass (G:=Keff)
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [Measure.IsAddHaarMeasure ν]

theorem actual_native_finite_chart_measure_bridge
    (e : letI := actualNativeEffectiveTargetAction hs C; ActualNativeOrbitQuotient Keff T≃ₜQ) :
    letI := actualNativeEffectiveTargetAction hs C
    ActualFiniteChartMeasureBridge R (e∘pₑ) A (actualLinearChartHaar ν T) := by
  letI := actualNativeEffectiveTargetAction hs C
  letI : ContinuousConstSMul Keff T := actual_native_effective_target_continuous_const_smul hs C
  letI : Finite Keff := actual_effective_linear_group_finite R
  let p := e∘pₑ
  let σ := actualLinearChartHaar ν T
  have hq : IsOpenQuotientMap (pₑ : T→ActualNativeOrbitQuotient Keff T) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hp := e.continuous.comp hq.continuous
  have ho := e.isOpenMap.comp hq.isOpenMap
  have hF (a b : T) : p a=p b ↔ a∈MulAction.orbit Keff b :=
    e.injective.eq_iff.trans (actual_native_orbit_class_eq_iff a b)
  obtain ⟨hA,hd,-⟩ := actual_native_effective_chart_regular_open_dense_conull hs C ν
  obtain ⟨hApre,hAo,hAd,hNull⟩ :=
    actual_principal_orbit_pushforward_is_conull p hp ho (e.surjective.comp hq.surjective) hF A
      hA hd (fun a u hu=>(actual_native_effective_regular_smul hs C a u).mpr hu) σ
      (actual_native_chart_haar_nonprincipal_null hs C ν)
  have hfac := actual_finite_chart_pushforward_kernel_factor R p σ
  refine ⟨actual_effective_linear_card R,hfac,hApre,hAo,hAd,⟨hNull,?_,?_⟩,?_,?_⟩
  · change actualFiniteChartPushforward K p σ (p '' A)ᶜ=0
    simp only [actualFiniteChartPushforward,Measure.smul_apply,hNull,smul_zero]
  · change actualFiniteChartPushforward Keff p σ (p '' A)ᶜ=0
    simp only [actualFiniteChartPushforward,Measure.smul_apply,hNull,smul_zero]
  · rintro _ ⟨v,hv,rfl⟩
    have hc := actual_finite_orbit_fiber_card p v (fun w=>hF w v)
      (actual_native_effective_regular_free hs C v hv)
    exact ⟨hc, hc.symm ▸ actual_effective_linear_card R⟩
  · intro v hv
    let B : Opens T := ⟨A,hA⟩
    obtain ⟨U,hUV,hsub,hIn,hD⟩ := actual_finite_orbit_separated_sheet p hF B v hv
      (actual_native_effective_regular_free hs C v hv)
    have hSheet := actual_finite_orbit_normalized_pushforward_one_sheet p hp ho hF σ
      (actual_native_chart_haar_action_image hs C ν) U hD
    refine ⟨U,hUV,hsub,hIn,ho _ U.isOpen,hSheet,?_⟩
    rw [hfac,Measure.restrict_smul,hSheet]
end Model

section Original
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow
open Ch30ActualLiteralSliceIsotropy

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X] [T2Space X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

theorem exists_actual_original_finite_chart_Haar_pushforward
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X)
    (H : Subgroup G) [Finite H] [MulAction H X] (hC : W.DeckCover H)
    (hS : ∀ a : H,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun x : X=>a•x))
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (x : W.Level μ c) :
    letI := W.levelChart μ c hμ hmul
    letI := W.deckLevelAction H μ hμ c hC
    let hs := fun a : MulAction.stabilizer H x=>W.deckLevel_smooth H μ hμ c hC hmul hS a.val
    let r := actualNativeStabilizerLinearRep x hs
    ∃ C : ActualSeparatedIsotropyLinearization H KS x,
      letI := actualNativeEffectiveTargetAction hs C
      letI : MeasurableSpace KS := borel KS
      ∃ (O : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
        (e : ActualNativeOrbitQuotient (ActualEffectiveLinearGroup r) (actualIsotropyLinearTarget C)≃ₜO),
        letI : MeasurableSpace O := borel O
        let p := e∘actualNativeOrbitClass (G:=ActualEffectiveLinearGroup r)
        W.originalOrbitAnchor μ hμ c x∈O ∧
        (∀ v,(p v).val = W.originalOrbitAnchor μ hμ c ((actualIsotropyChartHomeomorph C).symm v).val) ∧
        (∀ v∈actualNativeEffectiveTargetRegular hs C,
          ψ.stabilizer (W.levelAnchor μ c ((actualIsotropyChartHomeomorph C).symm v).val)=
            r.ker.map (H.subtype.comp (MulAction.stabilizer H x).subtype)) ∧
        ∀ (ν : Measure KS),Measure.IsAddHaarMeasure ν →
          ActualFiniteChartMeasureBridge r p (actualNativeEffectiveTargetRegular hs C)
            (actualLinearChartHaar ν (actualIsotropyLinearTarget C)) := by
  letI := W.levelChart μ c hμ hmul
  letI := W.deckLevelAction H μ hμ c hC
  let hs := fun a : MulAction.stabilizer H x=>W.deckLevel_smooth H μ hμ c hC hmul hS a.val
  obtain ⟨C,O,e,hx,_,hE,_,_,hStab,_⟩ :=
    exists_actual_original_effective_regular_level_chart W H hC hS μ hμ hmul c x
  letI := actualNativeEffectiveTargetAction hs C
  letI : MeasurableSpace KS := borel KS
  letI : BorelSpace KS := ⟨rfl⟩
  letI : MeasurableSpace O := borel O
  letI : BorelSpace O := ⟨rfl⟩
  refine ⟨C,O,e,hx,hE,?_,?_⟩
  · intro v hv
    have hv' : (actualIsotropyChartHomeomorph C).symm v∈actualNativeEffectiveSliceRegular hs C := by
      change (actualIsotropyChartHomeomorph C) ((actualIsotropyChartHomeomorph C).symm v)∈
        actualNativeEffectiveTargetRegular hs C
      rw [Homeomorph.apply_symm_apply]
      exact hv
    exact hStab _ hv'
  · intro ν hν
    letI : Measure.IsAddHaarMeasure ν := hν
    exact actual_native_finite_chart_measure_bridge hs C ν e
end Original

#print axioms ActualFiniteChartMeasureBridge
#print axioms actual_native_finite_chart_measure_bridge
#print axioms exists_actual_original_finite_chart_Haar_pushforward
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
