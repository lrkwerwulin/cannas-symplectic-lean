import CannasHarness.Chapter30ActualWindowCommonStabilizerOpenPatch

/-! Two original finite phase windows, at equal original classes
in the same literal moment level. The actual common stabilizer
acts on genuine invariant open source and target, obtained by
shrinking a native inverse branch. The two true orbit models
are homeomorphic to the *same* open portion of the original
quotient. The signed form comparison is only on the lift. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralImageLevelOrbitQuotient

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

theorem exists_actual_original_cross_window_invariant_open_quotient_overlap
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
          (e : ActualNativeOrbitQuotient K P.source≃ₜActualNativeOrbitQuotient K P.target),
          W₁.originalOrbitAnchor μ hμ c u∈O ∧
          (O:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
            range (fun x : P.source=>W₁.originalOrbitAnchor μ hμ c x.val) ∧
          (O:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
            range (fun y : P.target=>W₂.originalOrbitAnchor μ hμ c y.val) ∧
          (∀ x,(χ₁ (actualNativeOrbitClass (G:=K) x)).val=W₁.originalOrbitAnchor μ hμ c x.val) ∧
          (∀ y,(χ₂ (actualNativeOrbitClass (G:=K) y)).val=W₂.originalOrbitAnchor μ hμ c y.val) ∧
          (∀ x,e (actualNativeOrbitClass (G:=K) x)=actualNativeOrbitClass (G:=K) (P.diffeo x)) ∧
          (∀ y,e.symm (actualNativeOrbitClass (G:=K) y)=actualNativeOrbitClass (G:=K) (P.diffeo.symm y)) ∧
          (χ₂ : ActualNativeOrbitQuotient K P.target→O)∘e=(χ₁ : ActualNativeOrbitQuotient K P.source→O) ∧
          Form.pullback (E:=K₁S) (P.diffeo : P.source→P.target)
              (Form.pullback (E:=K₂S) (Subtype.val : P.target→W₂.Level μ c)
                (Form.pullback (E:=K₂S) (W₂.levelAnchor μ c) η.form)) =
            Form.pullback (E:=K₁S) (Subtype.val : P.source→W₁.Level μ c)
              (Form.pullback (E:=K₁S) (W₁.levelAnchor μ c) η.form) := by
  letI := W₁.levelChart μ c hμ hmul
  letI := W₂.levelChart μ c hμ hmul
  let K := ψ.stabilizer (W₁.levelAnchor μ c u)
  obtain ⟨hFin,he,h₁,h₂,hsm₁,_,hu,_,g,A,hA,hβ,hOrb,⟨U⟩,_⟩ :=
    exists_actual_original_cross_window_common_stabilizer_overlap hω μ hμ hmul W₁ W₂
      H₁ H₂ hC₁ hC₂ hS₁ hS₂ c u v hSame
  letI := W₁.deckLevelAction H₁ μ hμ c hC₁
  letI := W₂.deckLevelAction H₂ μ hμ c hC₂
  letI := W₁.commonDeckLevelAction H₁ μ hμ c hC₁ K h₁
  letI := W₂.commonDeckLevelAction H₂ μ hμ c hC₂ K h₂
  letI : Finite K := hFin
  letI : ContinuousConstSMul H₁ (W₁.Level μ c) :=
    ⟨fun a=>(W₁.deckLevel_smooth H₁ μ hμ c hC₁ hmul hS₁ a).continuous⟩
  letI : ContinuousConstSMul H₂ (W₂.Level μ c) :=
    ⟨fun a=>(W₂.deckLevel_smooth H₂ μ hμ c hC₂ hmul hS₂ a).continuous⟩
  obtain ⟨N₁,_⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H₁) u ⊤ (by trivial)
  obtain ⟨N₂,_⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H₂) v ⊤ (by trivial)
  obtain ⟨P,hP₁,hP₂⟩ := exists_actual_cross_window_invariant_open_diffeomorph A U hA hu
    (fun k=>(hsm₁ k).continuous) N₁.carrier N₂.carrier N₁.center_mem N₂.center_mem
  have hSep₁ (a : H₁) (h : a∉MulAction.stabilizer H₁ u) :
      Disjoint ((fun x : W₁.Level μ c=>a•x) '' (P.source:Set (W₁.Level μ c))) (P.source:Set (W₁.Level μ c)) :=
    (N₁.disjoint_translate a h).mono (image_mono hP₁) hP₁
  have hSep₂ (a : H₂) (h : a∉MulAction.stabilizer H₂ v) :
      Disjoint ((fun x : W₂.Level μ c=>a•x) '' (P.target:Set (W₂.Level μ c))) (P.target:Set (W₂.Level μ c)) :=
    (N₂.disjoint_translate a h).mono (image_mono hP₂) hP₂
  letI := actualCrossWindowInvariantOpenAction P.source P.source_invariant
  letI := actualCrossWindowInvariantOpenAction P.target P.target_invariant
  obtain ⟨C₁⟩ := W₁.originalOrbitAnchor_common_stabilizer_open_chart H₁ hC₁ μ hμ c u K h₁ rfl
    P.source hSep₁ P.source_invariant
  obtain ⟨C₂⟩ := W₂.originalOrbitAnchor_common_stabilizer_open_chart H₂ hC₂ μ hμ c v K h₂ he.symm
    P.target hSep₂ P.target_invariant
  let f₁ : P.source→ActualOriginalLiteralMomentOrbitSpace μ hμ c := W₁.originalOrbitAnchor μ hμ c∘Subtype.val
  let f₂ : P.target→ActualOriginalLiteralMomentOrbitSpace μ hμ c := W₂.originalOrbitAnchor μ hμ c∘Subtype.val
  have hf (x : P.source) : f₁ x=f₂ (P.diffeo x) :=
    (hOrb ⟨x.val,P.subset_domain x.property⟩).trans
      (congrArg (W₂.originalOrbitAnchor μ hμ c) (P.forward_eq x).symm)
  obtain ⟨e,χ₂,hSet,hχ₂,hE,hE',hComm⟩ := actual_cross_window_genuine_open_quotient_commutes P f₁ f₂ hf C₁ C₂
  have hp : W₁.originalOrbitAnchor μ hμ c u∈C₁.carrier := by
    change W₁.originalOrbitAnchor μ hμ c u∈(C₁.carrier:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
    rw [C₁.exact_image]
    exact ⟨⟨u,P.center_mem⟩,rfl⟩
  exact ⟨hFin,he,h₁,h₂,g,A,P,C₁.carrier,C₁.chart,χ₂,e,hp,C₁.exact_image,hSet.trans C₂.exact_image,
    C₁.values,hχ₂,hE,hE',hComm,actual_cross_window_open_diffeomorph_signed_form A P _ _ hβ⟩

#print axioms exists_actual_original_cross_window_invariant_open_quotient_overlap
end CannasHarness.Smooth.Ch30ActualCrossWindow
