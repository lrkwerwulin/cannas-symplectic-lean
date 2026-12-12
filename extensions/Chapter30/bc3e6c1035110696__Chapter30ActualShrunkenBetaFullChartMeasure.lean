import CannasHarness.Chapter30ActualShrunkenBetaKernelEffective
import CannasHarness.Chapter30ActualShrunkenBetaFullChartCoordinates
import CannasHarness.Chapter30ActualOriginalCrossWindowBetaDensity

/-! The beta-weighted coordinate measures are transported onto
the complete saturated native shrinks, then pushed along their
actual full quotient maps. Equality is on the SAME Borel open
orbit patch, including the exact ineffective-kernel divisor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualInvariantBeta
open Ch30ActualEffectiveLinearModel Ch30ActualCrossWindow Ch30ActualReducedBeta
open Ch30ActualLevelIsotropyLinearization

section Measures
variable {K Z₁ Z₂ Q : Type*} [Group K] [MulAction K Z₁] [MulAction K Z₂]
  [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace Q]

structure ActualShrunkenBetaMeasureLaws
    (K : Type*) [Group K] [MulAction K Z₁] [MulAction K Z₂]
    (p₁ : Z₁→Q) (p₂ : Z₂→Q) (σ₁ : Measure Z₁) (σ₂ : Measure Z₂) : Prop where
  common_kernel : (MulAction.toPermHom K Z₁).ker=(MulAction.toPermHom K Z₂).ker
  effective_card : Nat.card (ActualShrunkenEffectiveGroup K Z₁)=Nat.card (ActualShrunkenEffectiveGroup K Z₂)
  full_card : Nat.card K=Nat.card (ActualShrunkenEffectiveGroup K Z₁)*Nat.card (MulAction.toPermHom K Z₁).ker
  push_equal : Measure.map p₁ σ₁=Measure.map p₂ σ₂
  full_equal : actualFiniteChartPushforward K p₁ σ₁=actualFiniteChartPushforward K p₂ σ₂
  effective_equal :
    actualFiniteChartPushforward (ActualShrunkenEffectiveGroup K Z₁) p₁ σ₁ =
      actualFiniteChartPushforward (ActualShrunkenEffectiveGroup K Z₂) p₂ σ₂
  left_factor :
    actualFiniteChartPushforward K p₁ σ₁ =
      (Nat.card (MulAction.toPermHom K Z₁).ker : ℝ≥0∞)⁻¹ •
        actualFiniteChartPushforward (ActualShrunkenEffectiveGroup K Z₁) p₁ σ₁
  right_factor :
    actualFiniteChartPushforward K p₂ σ₂ =
      (Nat.card (MulAction.toPermHom K Z₁).ker : ℝ≥0∞)⁻¹ •
        actualFiniteChartPushforward (ActualShrunkenEffectiveGroup K Z₂) p₂ σ₂

theorem actual_shrunken_beta_measure_laws
    (p₁ : Z₁→Q) (p₂ : Z₂→Q) (σ₁ : Measure Z₁) (σ₂ : Measure Z₂)
    (hK : (MulAction.toPermHom K Z₁).ker=(MulAction.toPermHom K Z₂).ker)
    (hM : Measure.map p₁ σ₁=Measure.map p₂ σ₂) :
    ActualShrunkenBetaMeasureLaws K p₁ p₂ σ₁ σ₂ := by
  have hE : Nat.card (ActualShrunkenEffectiveGroup K Z₁)=Nat.card (ActualShrunkenEffectiveGroup K Z₂) := by
    change Nat.card (K ⧸ (MulAction.toPermHom K Z₁).ker)=Nat.card (K ⧸ (MulAction.toPermHom K Z₂).ker)
    rw [hK]
  have hN := congrArg (fun N : Subgroup K=>Nat.card N) hK
  have hR := actual_shrunken_effective_normalization K Z₂ p₂ σ₂
  rw [←hN] at hR
  refine ⟨hK,hE,actual_shrunken_effective_cardinal K Z₁,hM,?_,?_,
    actual_shrunken_effective_normalization K Z₁ p₁ σ₁,hR⟩
  · unfold actualFiniteChartPushforward
    rw [hM]
  · unfold actualFiniteChartPushforward
    rw [hE,hM]
end Measures

section Shrunk
variable {K V W L₁ L₂ Q : Type*} [Group K] [Finite K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace L₁] [ChartedSpace V L₁] [IsManifold 𝓘(ℝ,V) ∞ L₁] [T2Space L₁]
  [TopologicalSpace L₂] [ChartedSpace W L₂] [IsManifold 𝓘(ℝ,W) ∞ L₂] [T2Space L₂]
  [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [MulAction K L₁] [MulAction K L₂]
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)

/-- This is a comparison on the full smaller quotient patch
and its complete two saturated inverse images, not a piecewise
equality on an unshrunk window. -/
def ActualShrunkenBetaNormalizedOverlap
    (K : Type*) [Group K] [MulAction K L₁] [MulAction K L₂]
    (α : SymplecticForm V L₁) (β : SymplecticForm W L₂)
    (f : Diffeomorph IV IW L₁ L₂ ∞) (p₁ : L₁→Q) (p₂ : L₂→Q) (x : L₁)
    (hs₁ : ∀ k : K,ContMDiff IV IV ∞ (fun z : L₁=>k•z))
    (hs₂ : ∀ k : K,ContMDiff IW IW ∞ (fun z : L₂=>k•z))
    (hx₁ : ∀ k : K,k•x=x) (hx₂ : ∀ k : K,k•f x=f x) : Prop :=
  ∃ S : ActualInvariantBetaQuotientShrink K f p₁ p₂ x,
    letI := actualCrossWindowInvariantOpenAction S.left S.left_invariant
    letI := actualCrossWindowInvariantOpenAction S.right S.right_invariant
    letI : MeasurableSpace S.left := borel S.left
    letI : MeasurableSpace S.right := borel S.right
    let P₁ := actualShrunkenOrbitMap p₁ S.left S.carrier S.left_image
    let P₂ := actualShrunkenOrbitMap p₂ S.right S.carrier S.right_image
    IsOpenQuotientMap P₁ ∧ IsOpenQuotientMap P₂ ∧
    (MulAction.toPermHom K S.left).ker=actualCrossWindowPointJetKernel x hs₁ hx₁ ∧
    (MulAction.toPermHom K S.right).ker=actualCrossWindowPointJetKernel (f x) hs₂ hx₂ ∧
    (letI := actualShrunkenEffectiveAction K S.left
     FaithfulSMul (ActualShrunkenEffectiveGroup K S.left) S.left ∧
      ∀ u v,P₁ u=P₁ v ↔ u∈MulAction.orbit (ActualShrunkenEffectiveGroup K S.left) v) ∧
    (letI := actualShrunkenEffectiveAction K S.right
     FaithfulSMul (ActualShrunkenEffectiveGroup K S.right) S.right ∧
      ∀ u v,P₂ u=P₂ v ↔ u∈MulAction.orbit (ActualShrunkenEffectiveGroup K S.right) v) ∧
    ∃ (m : ℕ) (a : RealCoordinates (2*m)≃L[ℝ]V) (b : RealCoordinates (2*m)≃L[ℝ]W)
      (hL : (S.left:Set L₁)⊆(chartAt V x).source)
      (hR : (S.right:Set L₂)⊆(chartAt W (f x)).source),
      let A := actualShrunkenChartCoordinates a x S.left
      let t := actualBetaTransition a b x (f x) f
      ∃ hB : t '' A=actualShrunkenChartCoordinates b (f x) S.right,
        let e₁ := actualShrunkenChartHomeomorph a x S.left hL
        let e₂ := (Homeomorph.setCongr hB).trans (actualShrunkenChartHomeomorph b (f x) S.right hR)
        let σ₁ := Measure.map e₁ (actualBetaWeightedPiece α a x A)
        let σ₂ := Measure.map e₂ (actualBetaWeightedPiece β b (f x) (t '' A))
        ActualShrunkenBetaMeasureLaws K P₁ P₂ σ₁ σ₂

theorem actual_beta_construct_shrunken_normalized_overlap
    (α : SymplecticForm V L₁) (β : SymplecticForm W L₂)
    (f : Diffeomorph IV IW L₁ L₂ ∞) (he : ∀ (k : K) z,f (k•z)=k•f z)
    (p₁ : L₁→Q) (p₂ : L₂→Q) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (ho₁ : IsOpenMap p₁) (ho₂ : IsOpenMap p₂) (hπ : p₂∘f=p₁)
    (hF₁ : ∀ x y,p₁ x=p₁ y ↔ x∈MulAction.orbit K y)
    (hF₂ : ∀ x y,p₂ x=p₂ y ↔ x∈MulAction.orbit K y)
    (x : L₁) (hs₁ : ∀ k : K,ContMDiff IV IV ∞ (fun z : L₁=>k•z))
    (hs₂ : ∀ k : K,ContMDiff IW IW ∞ (fun z : L₂=>k•z))
    (hx₁ : ∀ k : K,k•x=x) (hx₂ : ∀ k : K,k•f x=f x)
    (hW : ActualBetaMatchedQuotientPieces α β f p₁ p₂ x) :
    ActualShrunkenBetaNormalizedOverlap K α β f p₁ p₂ x hs₁ hs₂ hx₁ hx₂ := by
  let y := f x
  letI : ContinuousConstSMul K L₁ := ⟨fun k=>(hs₁ k).continuous⟩
  letI : ContinuousConstSMul K L₂ := ⟨fun k=>(hs₂ k).continuous⟩
  obtain ⟨C₁⟩ := exists_actual_separated_isotropy_linearization x (fun k=>hs₁ k.val)
  obtain ⟨C₂⟩ := exists_actual_separated_isotropy_linearization y (fun k=>hs₂ k.val)
  let B₁ : Opens L₁ := ⟨(chartAt V x).source ∩ C₁.chart.source,
    (chartAt V x).open_source.inter C₁.chart.open_source⟩
  let B₂ : Opens L₂ := ⟨(chartAt W y).source ∩ C₂.chart.source,
    (chartAt W y).open_source.inter C₂.chart.open_source⟩
  have hB₁ : x∈B₁ := ⟨mem_chart_source V x,C₁.source_eq.symm ▸ C₁.neighborhood.center_mem⟩
  have hB₂ : y∈B₂ := ⟨mem_chart_source W y,C₂.source_eq.symm ▸ C₂.neighborhood.center_mem⟩
  obtain ⟨S,hL,hR⟩ := exists_actual_invariant_beta_quotient_shrink f.toHomeomorph he
    p₁ p₂ ho₁ hπ hF₁ hF₂ x hx₁ (fun k=>(hs₁ k).continuous) B₁ B₂ hB₁ hB₂
  letI := actualCrossWindowInvariantOpenAction S.left S.left_invariant
  letI := actualCrossWindowInvariantOpenAction S.right S.right_invariant
  letI : MeasurableSpace S.left := borel S.left
  letI : BorelSpace S.left := ⟨rfl⟩
  letI : MeasurableSpace S.right := borel S.right
  letI : BorelSpace S.right := ⟨rfl⟩
  let P₁ := actualShrunkenOrbitMap p₁ S.left S.carrier S.left_image
  let P₂ := actualShrunkenOrbitMap p₂ S.right S.carrier S.right_image
  have hc₂ : y∈S.right := by
    change f x∈(S.right:Set L₂)
    rw [S.exact_lift_image]
    exact ⟨x,S.center,rfl⟩
  have hK₁ := actual_bochnershrink_kernel_eq_native_jet x hs₁ hx₁ C₁
    S.left S.left_invariant S.center (fun _ hz=>(hL hz).2)
  have hK₂ := actual_bochnershrink_kernel_eq_native_jet y hs₂ hx₂ C₂
    S.right S.right_invariant hc₂ (fun _ hz=>(hR hz).2)
  have hK := actual_shrunken_common_permutation_kernel f f.injective he S
  have hQ₁ := actual_shrunken_orbit_map_open_quotient p₁ hp₁ ho₁ S.left S.carrier S.left_image
  have hQ₂ := actual_shrunken_orbit_map_open_quotient p₂ hp₂ ho₂ S.right S.carrier S.right_image
  have hFib₁ := actual_shrunken_orbit_map_fibres p₁ hF₁ S.left S.left_invariant S.carrier S.left_image
  have hFib₂ := actual_shrunken_orbit_map_fibres p₂ hF₂ S.right S.right_invariant S.carrier S.right_image
  obtain ⟨m,a,b,_,_,_,_,_,_,_,hM⟩ := hW
  have hC₁ : (S.left:Set L₁)⊆(chartAt V x).source := fun _ hz=>(hL hz).1
  have hC₂ : (S.right:Set L₂)⊆(chartAt W y).source := fun _ hz=>(hR hz).1
  let A := actualShrunkenChartCoordinates a x S.left
  let t := actualBetaTransition a b x y f
  obtain ⟨hSub,hB⟩ := actual_beta_transition_complete_shrunken_coordinates a b x y f
    S.left S.right hC₁ hC₂ S.exact_lift_image
  let e₁ := actualShrunkenChartHomeomorph a x S.left hC₁
  let e₂ := (Homeomorph.setCongr hB).trans (actualShrunkenChartHomeomorph b y S.right hC₂)
  let σ₁ := Measure.map e₁ (actualBetaWeightedPiece α a x A)
  let σ₂ := Measure.map e₂ (actualBetaWeightedPiece β b y (t '' A))
  have hM₁ :
      Measure.map (Subtype.val : S.carrier→Q) (Measure.map P₁ σ₁) =
        Measure.map (fun z : A=>p₁ (actualBetaChartParam a x z.val)) (actualBetaWeightedPiece α a x A) := by
    change Measure.map (Subtype.val : S.carrier→Q)
      (Measure.map P₁ (Measure.map e₁ (actualBetaWeightedPiece α a x A)))=_
    rw [Measure.map_map measurable_subtype_coe hQ₁.continuous.measurable,
      Measure.map_map (measurable_subtype_coe.comp hQ₁.continuous.measurable) e₁.continuous.measurable]
    rfl
  have hM₂ :
      Measure.map (Subtype.val : S.carrier→Q) (Measure.map P₂ σ₂) =
        Measure.map (fun z : t '' A=>p₂ (actualBetaChartParam b y z.val)) (actualBetaWeightedPiece β b y (t '' A)) := by
    change Measure.map (Subtype.val : S.carrier→Q)
      (Measure.map P₂ (Measure.map e₂ (actualBetaWeightedPiece β b y (t '' A))))=_
    rw [Measure.map_map measurable_subtype_coe hQ₂.continuous.measurable,
      Measure.map_map (measurable_subtype_coe.comp hQ₂.continuous.measurable) e₂.continuous.measurable]
    rfl
  have hEq : Measure.map P₁ σ₁=Measure.map P₂ σ₂ := by
    apply (MeasurableEmbedding.subtype_coe S.carrier.isOpen.measurableSet).map_injective
    exact hM₁.trans ((hM A (actual_shrunken_chart_coordinates_open a x S.left).measurableSet hSub).2.trans hM₂.symm)
  refine ⟨S,hQ₁,hQ₂,hK₁,hK₂,?_,?_,m,a,b,hC₁,hC₂,hB,
    actual_shrunken_beta_measure_laws P₁ P₂ σ₁ σ₂ hK hEq⟩
  · letI := actualShrunkenEffectiveAction K S.left
    exact ⟨actual_shrunken_effective_faithful K S.left,
      fun u v=>(hFib₁ u v).trans (actual_shrunken_effective_orbits K S.left u v).symm⟩
  · letI := actualShrunkenEffectiveAction K S.right
    exact ⟨actual_shrunken_effective_faithful K S.right,
      fun u v=>(hFib₂ u v).trans (actual_shrunken_effective_orbits K S.right u v).symm⟩
end Shrunk

#print axioms ActualShrunkenBetaMeasureLaws
#print axioms actual_shrunken_beta_measure_laws
#print axioms ActualShrunkenBetaNormalizedOverlap
#print axioms actual_beta_construct_shrunken_normalized_overlap
end CannasHarness.Smooth.Ch30ActualInvariantBeta
