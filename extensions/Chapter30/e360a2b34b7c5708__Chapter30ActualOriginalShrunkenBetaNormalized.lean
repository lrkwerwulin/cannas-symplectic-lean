import CannasHarness.Chapter30ActualShrunkenBetaFullChartMeasure

/-! From the actual two original finite deck windows and their
same literal orbit point, obtain full smaller invariant opens.
Their true beta weighted measures give equal normalized finite
pushforwards on one genuine open subset of the original quotient.
Keep the exact, possibly nontrivial common ineffective kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualInvariantBeta
open Ch30FiniteCoverVolume Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualReducedBeta

section LiteralOpen
variable {K L₁ L₂ Y : Type*} [Group K] [TopologicalSpace L₁] [TopologicalSpace L₂]
  [TopologicalSpace Y] [MulAction K L₁] [MulAction K L₂]

/-- The nested open lives in the literal original quotient as an
actual open, and the exact saturation statements survive its
inclusion into that whole topological quotient. -/
theorem actual_shrunken_beta_patch_in_literal_open
    (O : Opens Y) {f : L₁→L₂} {p₁ : L₁→O} {p₂ : L₂→O} {x : L₁}
    (S : ActualInvariantBetaQuotientShrink K f p₁ p₂ x) :
    let O' := (Subtype.val : O→Y) '' (S.carrier:Set O)
    IsOpen O' ∧
    (fun z : L₁=>(p₁ z).val)⁻¹' O'=(S.left:Set L₁) ∧
    (fun z : L₂=>(p₂ z).val)⁻¹' O'=(S.right:Set L₂) := by
  let j : O→Y := Subtype.val
  let O' := j '' (S.carrier:Set O)
  have h : j ⁻¹' O'=(S.carrier:Set O) := preimage_image_eq _ Subtype.coe_injective
  refine ⟨O.isOpen.isOpenMap_subtype_val _ S.carrier.isOpen,?_,?_⟩
  · change p₁ ⁻¹' (j ⁻¹' O')=(S.left:Set L₁)
    rw [h,S.left_saturated]
  · change p₂ ⁻¹' (j ⁻¹' O')=(S.right:Set L₂)
    rw [h,S.right_saturated]
end LiteralOpen

section Original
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

theorem exists_actual_original_shrunken_beta_normalized_overlap
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M} (hω : ψ.IsSymplectic η)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (W₁ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₁ X₁)
    (W₂ : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B₂ X₂)
    (H₁ H₂ : Subgroup G) [Finite H₁] [Finite H₂] [MulAction H₁ X₁] [MulAction H₂ X₂]
    (hC₁ : W₁.DeckCover H₁) (hC₂ : W₂.DeckCover H₂)
    (hS₁ : ∀ k : H₁,ContMDiff 𝓘(ℝ,B₁) 𝓘(ℝ,B₁) ∞ (fun x : X₁=>k•x))
    (hS₂ : ∀ k : H₂,ContMDiff 𝓘(ℝ,B₂) 𝓘(ℝ,B₂) ∞ (fun x : X₂=>k•x))
    (c : TD) (u : W₁.Level μ c) (v : W₂.Level μ c)
    (hSame : W₁.originalOrbitAnchor μ hμ c u=W₂.originalOrbitAnchor μ hμ c v) :
    let K := ψ.stabilizer (W₁.levelAnchor μ c u)
    letI := W₁.levelChart μ c hμ hmul
    letI := W₂.levelChart μ c hμ hmul
    letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
    letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
    Finite K ∧ ψ.stabilizer (W₂.levelAnchor μ c v)=K ∧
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
          let x : P.source := ⟨u,P.center_mem⟩
          W₁.originalOrbitAnchor μ hμ c u∈O ∧
          (∀ x : P.source,(π₁ x).val=W₁.originalOrbitAnchor μ hμ c x.val) ∧
          (∀ y : P.target,(π₂ y).val=W₂.originalOrbitAnchor μ hμ c y.val) ∧
          α.form=Form.pullback (E:=K₁S) (Subtype.val : P.source→W₁.Level μ c)
            (Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) η.form) ∧
          β.form=Form.pullback (E:=K₂S) (Subtype.val : P.target→W₂.Level μ c)
            (Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) η.form) ∧
          ∃ (hs₁ : ∀ k : K,ContMDiff IK₁ IK₁ ∞ (fun z : P.source=>k•z))
            (hs₂ : ∀ k : K,ContMDiff IK₂ IK₂ ∞ (fun z : P.target=>k•z))
            (hx₁ : ∀ k : K,k•x=x) (hx₂ : ∀ k : K,k•P.diffeo x=P.diffeo x),
          ActualShrunkenBetaNormalizedOverlap K α β P.diffeo π₁ π₂ x hs₁ hs₂ hx₁ hx₂ := by
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  letI : IsManifold IK₁ ∞ (W₁.Level μ c) := W₁.levelIsManifold μ c hμ hmul
  letI : IsManifold IK₂ ∞ (W₂.Level μ c) := W₂.levelIsManifold μ c hμ hmul
  obtain ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,hu,hχ₁,hχ₂,hα,hβ,hW⟩ :=
    exists_actual_original_cross_window_beta_weighted_quotient_pieces hω μ hμ hmul
      W₁ W₂ H₁ H₂ hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI : Finite K := hFin
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  letI : MeasurableSpace O := borel O
  letI : BorelSpace O := ⟨rfl⟩
  let π₁ : P.source→O := χ₁∘actualNativeOrbitClass (G:=K)
  let π₂ : P.target→O := χ₂∘actualNativeOrbitClass (G:=K)
  let x : P.source := ⟨u,P.center_mem⟩
  have hS₁' (k : K) : ContMDiff IK₁ IK₁ ∞ (fun z : P.source=>k•z) :=
    (ContMDiff.subtypeVal_comp_iff P.source _).mp
      ((W₁.deckLevel_smooth H₁ μ hμ c hC₁ hmul hS₁ (Subgroup.inclusion h₁ k)).comp contMDiff_subtype_val)
  have hS₂' (k : K) : ContMDiff IK₂ IK₂ ∞ (fun z : P.target=>k•z) :=
    (ContMDiff.subtypeVal_comp_iff P.target _).mp
      ((W₂.deckLevel_smooth H₂ μ hμ c hC₂ hmul hS₂ (Subgroup.inclusion h₂ k)).comp contMDiff_subtype_val)
  have hEq (k : K) (z : P.source) : P.diffeo (k•z)=k•P.diffeo z :=
    Subtype.ext (P.equivariant k z)
  have hx₁ (k : K) : k•x=x := Subtype.ext (
    W₁.deck_level_fixed_of_slice_fixed H₁ μ hμ c hC₁ (Subgroup.inclusion h₁ k) u
      (W₁.deck_inclusion_fixed H₁ hC₁ u.val K h₁ le_rfl k))
  have hx₂ (k : K) : k•P.diffeo x=P.diffeo x :=
    (hEq k x).symm.trans (congrArg P.diffeo (hx₁ k))
  letI : ContinuousConstSMul K P.source := ⟨fun k=>(hS₁' k).continuous⟩
  letI : ContinuousConstSMul K P.target := ⟨fun k=>(hS₂' k).continuous⟩
  let p₁ : P.source→ActualNativeOrbitQuotient K P.source := actualNativeOrbitClass (G:=K)
  let p₂ : P.target→ActualNativeOrbitQuotient K P.target := actualNativeOrbitClass (G:=K)
  have hQ₁ : IsOpenQuotientMap p₁ := MulAction.isOpenQuotientMap_quotientMk
  have hQ₂ : IsOpenQuotientMap p₂ := MulAction.isOpenQuotientMap_quotientMk
  have hπ : π₂∘P.diffeo=π₁ := by
    funext z
    apply Subtype.ext
    let z₀ : A.domain := ⟨z.val,P.subset_domain z.property⟩
    have hAct : ψ.action ((A.phase z₀)⁻¹*g) (W₁.levelAnchor μ c z.val)=
        W₂.levelAnchor μ c (P.diffeo z).val := by
      rw [P.forward_eq z]
      exact (actual_cross_window_lift_anchor_orbit A z₀).symm
    have hClass : W₁.originalOrbitAnchor μ hμ c z.val=
        W₂.originalOrbitAnchor μ hμ c (P.diffeo z).val :=
      (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c _ _).mpr ⟨_,hAct⟩
    exact (hχ₂ _).trans (hClass.symm.trans (hχ₁ z).symm)
  have hF₁ (u v : P.source) : π₁ u=π₁ v ↔ u∈MulAction.orbit K v :=
    χ₁.injective.eq_iff.trans (actual_native_orbit_class_eq_iff u v)
  have hF₂ (u v : P.target) : π₂ u=π₂ v ↔ u∈MulAction.orbit K v :=
    χ₂.injective.eq_iff.trans (actual_native_orbit_class_eq_iff u v)
  refine ⟨hFin,hK,h₁,h₂,g,A,P,O,χ₁,χ₂,α,β,hu,hχ₁,hχ₂,hα,hβ,hS₁',hS₂',hx₁,hx₂,?_⟩
  exact actual_beta_construct_shrunken_normalized_overlap α β P.diffeo hEq π₁ π₂
    (χ₁.continuous.comp hQ₁.continuous) (χ₂.continuous.comp hQ₂.continuous)
    (χ₁.isOpenMap.comp hQ₁.isOpenMap) (χ₂.isOpenMap.comp hQ₂.isOpenMap)
    hπ hF₁ hF₂ x hS₁' hS₂' hx₁ hx₂ hW
end Original

#print axioms actual_shrunken_beta_patch_in_literal_open
#print axioms exists_actual_original_shrunken_beta_normalized_overlap
end CannasHarness.Smooth.Ch30ActualInvariantBeta
