import CannasHarness.Chapter30ActualOriginalShrunkenBetaNormalized

/-! No shrunk orbit patch, reduced form, homeomorphic coordinate
domain or subgroup divisor is supplied. Start with two literal
original phase covers; verify both complete saturated inverse
images and actual weighted full/effective pushforward identities. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualInvariantBeta.Independent
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualCrossWindow Ch30ActualReducedBeta

section Literal
variable {K V W L₁ L₂ Q : Type*} [Group K] [MulAction K L₁] [MulAction K L₂]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace L₁] [ChartedSpace V L₁] [IsManifold 𝓘(ℝ,V) ∞ L₁]
  [TopologicalSpace L₂] [ChartedSpace W L₂] [IsManifold 𝓘(ℝ,W) ∞ L₂]
  [TopologicalSpace Q]
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)

def RawActualSaturatedBetaNormalization
    (O : Opens Q) [MeasurableSpace O] (α : SymplecticForm V L₁) (β : SymplecticForm W L₂)
    (f : Diffeomorph IV IW L₁ L₂ ∞) (p₁ : L₁→O) (p₂ : L₂→O) (x : L₁) : Prop :=
  ∃ S : ActualInvariantBetaQuotientShrink K f p₁ p₂ x,
    let O' := (Subtype.val : O→Q) '' (S.carrier:Set O)
    letI := actualCrossWindowInvariantOpenAction S.left S.left_invariant
    letI := actualCrossWindowInvariantOpenAction S.right S.right_invariant
    letI : MeasurableSpace S.left := borel S.left
    letI : MeasurableSpace S.right := borel S.right
    let N₁ := (MulAction.toPermHom K S.left).ker
    let N₂ := (MulAction.toPermHom K S.right).ker
    let F₁ := actualShrunkenOrbitMap p₁ S.left S.carrier S.left_image
    let F₂ := actualShrunkenOrbitMap p₂ S.right S.carrier S.right_image
    IsOpen O' ∧ (p₁ x).val∈O' ∧
    (fun z : L₁=>(p₁ z).val)⁻¹' O'=(S.left:Set L₁) ∧
    (fun z : L₂=>(p₂ z).val)⁻¹' O'=(S.right:Set L₂) ∧
    IsOpenQuotientMap F₁ ∧ IsOpenQuotientMap F₂ ∧ N₁=N₂ ∧
    Nat.card K=Nat.card (K ⧸ N₁)*Nat.card N₁ ∧ Nat.card (K ⧸ N₁)=Nat.card (K ⧸ N₂) ∧
    ∃ (m : ℕ) (a : RealCoordinates (2*m)≃L[ℝ]V) (b : RealCoordinates (2*m)≃L[ℝ]W)
      (hL : (S.left:Set L₁)⊆(chartAt V x).source)
      (hR : (S.right:Set L₂)⊆(chartAt W (f x)).source),
      let A := actualShrunkenChartCoordinates a x S.left
      let t := actualBetaTransition a b x (f x) f
      ∃ hB : t '' A=actualShrunkenChartCoordinates b (f x) S.right,
        let e₁ := actualShrunkenChartHomeomorph a x S.left hL
        let e₂ := (Homeomorph.setCongr hB).trans (actualShrunkenChartHomeomorph b (f x) S.right hR)
        let μ₁ := Measure.map F₁ (Measure.map e₁ (actualBetaWeightedPiece α a x A))
        let μ₂ := Measure.map F₂ (Measure.map e₂ (actualBetaWeightedPiece β b (f x) (t '' A)))
        μ₁=μ₂ ∧
        (Nat.card K : ℝ≥0∞)⁻¹ • μ₁=(Nat.card K : ℝ≥0∞)⁻¹ • μ₂ ∧
        (Nat.card (K ⧸ N₁) : ℝ≥0∞)⁻¹ • μ₁=(Nat.card (K ⧸ N₂) : ℝ≥0∞)⁻¹ • μ₂ ∧
        (Nat.card K : ℝ≥0∞)⁻¹ • μ₁=
          (Nat.card N₁ : ℝ≥0∞)⁻¹ • ((Nat.card (K ⧸ N₁) : ℝ≥0∞)⁻¹ • μ₁) ∧
        (Nat.card K : ℝ≥0∞)⁻¹ • μ₂=
          (Nat.card N₁ : ℝ≥0∞)⁻¹ • ((Nat.card (K ⧸ N₂) : ℝ≥0∞)⁻¹ • μ₂)

theorem raw_unbundle_saturated_beta_normalization
    (O : Opens Q) [MeasurableSpace O] (α : SymplecticForm V L₁) (β : SymplecticForm W L₂)
    (f : Diffeomorph IV IW L₁ L₂ ∞) (p₁ : L₁→O) (p₂ : L₂→O) (x : L₁)
    (hs₁ : ∀ k : K,ContMDiff IV IV ∞ (fun z : L₁=>k•z))
    (hs₂ : ∀ k : K,ContMDiff IW IW ∞ (fun z : L₂=>k•z))
    (hx₁ : ∀ k : K,k•x=x) (hx₂ : ∀ k : K,k•f x=f x)
    (h : ActualShrunkenBetaNormalizedOverlap K α β f p₁ p₂ x hs₁ hs₂ hx₁ hx₂) :
    RawActualSaturatedBetaNormalization (K:=K) O α β f p₁ p₂ x := by
  obtain ⟨S,hQ₁,hQ₂,_,_,_,_,m,a,b,hL,hR,hB,hM⟩ := h
  letI := actualCrossWindowInvariantOpenAction S.left S.left_invariant
  letI := actualCrossWindowInvariantOpenAction S.right S.right_invariant
  letI : MeasurableSpace S.left := borel S.left
  letI : MeasurableSpace S.right := borel S.right
  obtain ⟨ho,hSa₁,hSa₂⟩ := actual_shrunken_beta_patch_in_literal_open O S
  have hxO : p₁ x∈S.carrier := by
    change p₁ x∈(S.carrier:Set O)
    rw [←S.left_image]
    exact ⟨x,S.center,rfl⟩
  exact ⟨S,ho,⟨p₁ x,hxO,rfl⟩,hSa₁,hSa₂,hQ₁,hQ₂,hM.common_kernel,hM.full_card,
    hM.effective_card,m,a,b,hL,hR,hB,hM.push_equal,hM.full_equal,hM.effective_equal,hM.left_factor,hM.right_factor⟩
end Literal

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

theorem raw_actual_original_beta_full_saturated_normalizations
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
    (hSame : actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₁ u.val,u.property⟩=
      actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨s₂ v.val,v.property⟩) :
    let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
    let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold 𝓘(ℝ,K₁S) ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold 𝓘(ℝ,K₂S) ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    Finite K ∧ ψ.stabilizer (s₂ v.val)=K ∧
    ∃ (h₁ : K≤H₁) (h₂ : K≤H₂),
      letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
      letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
      ∃ (g : G) (A : ActualCrossWindowPhaseLift (K₁:=K₁S) (K₂:=K₂S)
            ψ (W₁.levelAnchor μ c) (W₂.levelAnchor μ c) g u v)
        (P : ActualCrossWindowInvariantOpenDiffeomorph (H:=K) A),
        letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
        letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
        ∃ (O : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
          (χ₁ : ActualNativeOrbitQuotient K P.source≃ₜO)
          (χ₂ : ActualNativeOrbitQuotient K P.target≃ₜO)
          (α : SymplecticForm K₁S P.source) (β : SymplecticForm K₂S P.target),
          letI : MeasurableSpace O := borel O
          let π₁ := χ₁∘actualNativeOrbitClass (G:=K)
          let π₂ := χ₂∘actualNativeOrbitClass (G:=K)
          (∀ x : P.source,(π₁ x).val=actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨s₁ x.val.val,x.val.property⟩) ∧
          (∀ y : P.target,(π₂ y).val=actualOriginalLiteralFixedLevelOrbitClass μ hμ c
            ⟨s₂ y.val.val,y.val.property⟩) ∧
          α.form=Form.pullback (E:=K₁S) (Subtype.val : P.source→W₁.Level μ c)
            (Form.pullback (E:=K₁S) (s₁∘(Subtype.val : W₁.Level μ c→X₁)) η.form) ∧
          β.form=Form.pullback (E:=K₂S) (Subtype.val : P.target→W₂.Level μ c)
            (Form.pullback (E:=K₂S) (s₂∘(Subtype.val : W₂.Level μ c→X₂)) η.form) ∧
          RawActualSaturatedBetaNormalization (K:=K) O α β P.diffeo π₁ π₂ ⟨u,P.center_mem⟩ := by
  let W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁ := ⟨O₁,s₁,q₁,hQ₁,hE₁⟩
  let W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂ := ⟨O₂,s₂,q₂,hQ₂,hE₂⟩
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  letI : IsManifold 𝓘(ℝ,K₁S) ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
  letI : IsManifold 𝓘(ℝ,K₂S) ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
  obtain ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,_,hu,hv,hα,hβ,hs₁,hs₂,hx₁,hx₂,h⟩ :=
    exists_actual_original_shrunken_beta_normalized_overlap hω μ hμ hmul
      W₁ W₂ H₁ H₂ hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  letI : MeasurableSpace O := borel O
  exact ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,hu,hv,hα,hβ,
    raw_unbundle_saturated_beta_normalization O α β P.diffeo _ _ ⟨u,P.center_mem⟩ hs₁ hs₂ hx₁ hx₂ h⟩

#print axioms raw_actual_original_beta_full_saturated_normalizations
#print axioms raw_unbundle_saturated_beta_normalization
#print axioms actual_bochnershrink_kernel_eq_native_jet
end CannasHarness.Smooth.Ch30ActualInvariantBeta.Independent
