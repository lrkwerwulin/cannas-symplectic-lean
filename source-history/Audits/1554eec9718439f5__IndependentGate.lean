import CannasHarness.Chapter30ActualFiniteChartPrincipalBorelGluing

/-! Literal unbundled original finite window and actual original orbit anchor.
The test uses no preselected chart, degree, principal function, measure
identification, or quotient homeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel.IndependentPushforward
open Ch30FiniteCoverVolume Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart Ch30ActualLiteralImageLevelOrbitQuotient

section Literal
variable {K E T Q : Type*} [Group K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace T] [TopologicalSpace Q] [MeasurableSpace T] [MeasurableSpace Q]

def RawChartMeasureLaws (r : K→*(E≃L[ℝ]E)) (p : T→Q) (R : Set T) (σ : Measure T) : Prop :=
  let m : Measure Q := Measure.map p σ
  let u : Measure Q := (Nat.card K : ℝ≥0∞)⁻¹ • m
  let v : Measure Q := (Nat.card (ActualEffectiveLinearGroup r) : ℝ≥0∞)⁻¹ • m
  u=(Nat.card r.ker : ℝ≥0∞)⁻¹ • v ∧ IsOpen (p '' R) ∧ Dense (p '' R) ∧
  (∀ᵐ y : Q ∂u,Nat.card (p ⁻¹' {y})=Nat.card (ActualEffectiveLinearGroup r) ∧
    Nat.card K=Nat.card (p ⁻¹' {y})*Nat.card r.ker) ∧
  (∀ᵐ y : Q ∂v,Nat.card (p ⁻¹' {y})=Nat.card (ActualEffectiveLinearGroup r)) ∧
  ∃ (U : ℕ→Opens T) (V : ℕ→Set Q),
    (∀ i,InjOn p (U i) ∧ MeasurableSet (V i) ∧ V i⊆p '' (U i:Set T)) ∧
    Pairwise (Disjoint on V) ∧ (⋃ i,V i)=p '' R ∧
    v=Measure.sum (fun i=>(Measure.map p (σ.restrict (U i))).restrict (V i)) ∧
    u=(Nat.card r.ker : ℝ≥0∞)⁻¹ •
      Measure.sum (fun i=>(Measure.map p (σ.restrict (U i))).restrict (V i))

theorem raw_chart_measure_laws (r : K→*(E≃L[ℝ]E)) (p : T→Q) (R : Set T) (σ : Measure T)
    (h : ActualFiniteChartMeasureBridge r p R σ) (g : ActualFiniteChartPrincipalBorelGluing r p R σ) :
    RawChartMeasureLaws r p R σ := by
  obtain ⟨U,V,hU,hV,hVB,hUnion,hEff,hFull⟩ := g
  refine ⟨h.factor,h.principal_open,h.principal_dense,?_,?_,
    U,V,fun i=>⟨(hU i).2.1,(hVB i).1,(hVB i).2⟩,hV,hUnion,hEff,hFull⟩
  · exact Filter.Eventually.mono (mem_ae_iff.mpr h.principal_conull.2.1) h.principal_count
  · exact Filter.Eventually.mono (mem_ae_iff.mpr h.principal_conull.2.2)
      (fun y hy=>(h.principal_count y hy).1)
end Literal

section Original
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X] [T2Space X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

theorem raw_original_window_pushforward_cardinality_and_actual_gluing
    (ψ : SmoothAction D G ES M) (η : SymplecticForm ES M)
    (O₀ : Opens M) (s₀ : X→M) (q : G×X→O₀)
    (hq : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,B)) IS ∞ q)
    (hEq : (Subtype.val : O₀→M)∘q=fun t=>ψ.action t.1 (s₀ t.2))
    (H : Subgroup G) [Finite H] [MulAction H X]
    (hC : letI := actualDiagonalSliceAction (S:=X) H; IsQuotientCoveringMap q H)
    (hS : ∀ a : H,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun x : X=>a•x))
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (x : ActualNativeFixedLevel (μ∘s₀) c) :
    let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X := ⟨O₀,s₀,q,hq,hEq⟩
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
        let R := actualNativeEffectiveTargetRegular hs C
        actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₀ x.val,x.property⟩∈O ∧
        (∀ v : actualIsotropyLinearTarget C,
          let y := (actualIsotropyChartHomeomorph C).symm v
          (p v).val=actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₀ y.val.val,y.val.property⟩) ∧
        ∀ (ν : Measure KS),Measure.IsAddHaarMeasure ν →
          RawChartMeasureLaws r p R (Measure.comap (Subtype.val : actualIsotropyLinearTarget C→KS) ν) := by
  let W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X := ⟨O₀,s₀,q,hq,hEq⟩
  letI := W.levelChart μ c hμ hmul
  letI := W.deckLevelAction H μ hμ c hC
  let hs := fun a : MulAction.stabilizer H x=>W.deckLevel_smooth H μ hμ c hC hmul hS a.val
  obtain ⟨C,O,e,hx,hP,_,hν⟩ :=
    exists_actual_original_finite_chart_Haar_pushforward W H hC hS μ hμ hmul c x
  letI := actualNativeEffectiveTargetAction hs C
  letI : MeasurableSpace KS := borel KS
  letI : BorelSpace KS := ⟨rfl⟩
  letI : MeasurableSpace O := borel O
  letI : BorelSpace O := ⟨rfl⟩
  refine ⟨C,O,e,hx,hP,?_⟩
  intro ν hh
  letI : Measure.IsAddHaarMeasure ν := hh
  exact raw_chart_measure_laws _ _ _ _ (hν ν hh)
    (actual_native_finite_chart_principal_Borel_gluing hs C ν e)
end Original

section Ineffective
variable {H E X Q : Type*} [Group H] [Finite H] [Nontrivial H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X] [MeasurableSpace Q]

theorem raw_nontrivial_entirely_ineffective_normalizations (p : X→Q) (σ : Measure X) :
    let r : H→*(E≃L[ℝ]E) := 1
    Nat.card (ActualEffectiveLinearGroup r)=1 ∧ 1<Nat.card H ∧ Nat.card r.ker=Nat.card H ∧
    actualFiniteChartPushforward (ActualEffectiveLinearGroup r) p σ=Measure.map p σ ∧
    actualFiniteChartPushforward H p σ=(Nat.card H : ℝ≥0∞)⁻¹ • Measure.map p σ := by
  let r : H→*(E≃L[ℝ]E) := 1
  have hOne (a : ActualEffectiveLinearGroup r) : a=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    apply actual_effective_linear_rep_faithful r
    rw [actual_effective_linear_rep_mk,map_one]
    rfl
  letI : Subsingleton (ActualEffectiveLinearGroup r) := ⟨fun a b=>(hOne a).trans (hOne b).symm⟩
  have hK : Nat.card (ActualEffectiveLinearGroup r)=1 := Nat.card_unique
  refine ⟨hK,Finite.one_lt_card,?_,?_,rfl⟩
  · simpa only [hK,one_mul] using (actual_effective_linear_card r).symm
  · rw [actualFiniteChartPushforward,hK,Nat.cast_one,inv_one,one_smul]
end Ineffective

#print axioms raw_original_window_pushforward_cardinality_and_actual_gluing
#print axioms raw_nontrivial_entirely_ineffective_normalizations
#print axioms actual_finite_orbit_one_sheet_pushforwards_agree
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel.IndependentPushforward
