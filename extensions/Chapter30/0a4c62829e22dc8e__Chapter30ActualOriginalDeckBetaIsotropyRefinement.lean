import CannasHarness.Chapter30ActualBetaIsotropyRefinement
import CannasHarness.Chapter30ActualOriginalMomentLevelAnchorQuotient

/-! Apply the smaller-center comparison to the literal original
Hamiltonian phase-deck window. The original symplectic action
preserves the canonical signed slice pullback. The new isotropy
is exactly the original ambient stabilizer embedded through the
same deck inclusion. No global reduced measure is constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
open Ch30FiniteCoverVolume Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas
open Ch30ActualReducedBeta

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
local notation "IK" => 𝓘(ℝ,KS)
local notation "IB" => 𝓘(ℝ,B)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} {η : SymplecticForm (RealCoordinates (2*n)) M}
variable (W : ActualNativeMomentWindow (D:=D) (E:=RealCoordinates (2*n)) ψ B X)
variable (K : Subgroup G) [MulAction K X] (hC : W.DeckCover K)
variable (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ η μ) (c : D→L[ℝ]ℝ)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold IB ∞ X] [T2Space X] in
theorem actual_original_level_refinement_stabilizer (x : W.Level μ c) :
    letI := W.deckLevelAction K μ hμ c hC
    (MulAction.stabilizer K x).map K.subtype=ψ.stabilizer (W.levelAnchor μ c x) := by
  letI := W.deckLevelAction K μ hμ c hC
  ext g
  constructor
  · rintro ⟨k,hk,rfl⟩
    have h := MulAction.mem_stabilizer_iff.mp hk
    exact (W.deck_ambient_anchor_stabilizer K hC x.val k.val).mpr
      ⟨k,congrArg Subtype.val h,rfl⟩
  · intro hg
    obtain ⟨k,hk,he⟩ := (W.deck_ambient_anchor_stabilizer K hC x.val g).mp hg
    exact ⟨k,MulAction.mem_stabilizer_iff.mpr (Subtype.ext hk),he⟩

omit [T2Space X] in
theorem actual_original_level_deck_preserves_signed_beta
    (hω : ψ.IsSymplectic η)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (hs : ∀ k : K,ContMDiff IB IB ∞ (fun x : X=>k•x)) (k : K) :
    letI := W.levelChart μ c hμ hmul
    letI := W.deckLevelAction K μ hμ c hC
    let β := Form.pullback (E:=KS) (W.levelAnchor μ c) η.form
    Form.pullback (fun x : W.Level μ c=>k•x) β=β := by
  letI := W.levelChart μ c hμ hmul
  letI := W.deckLevelAction K μ hμ c hC
  let a : W.Level μ c→W.Level μ c := fun x=>k•x
  let j := W.levelAnchor μ c
  have hA := W.deckLevel_smooth K μ hμ c hC hmul hs k
  have hJ := W.levelAnchor_smooth μ c hμ hmul
  have hAct : ContMDiff IS IS ∞ (ψ.action k.val) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hEq : j∘a=ψ.action k.val∘j :=
    funext fun x=>W.deck_level_anchor_equivariant K μ hμ c hC k x
  change Form.pullback a (Form.pullback j η.form)=Form.pullback j η.form
  rw [←actual_native_cover_form_pullback_comp a j hA hJ η.form,hEq,
    actual_native_cover_form_pullback_comp j (ψ.action k.val) hJ hAct η.form,hω k.val]

/-- Around the selected actual K-fixed center, all re-centerings
inside a true K-invariant chart have the correctly normalized
measure on their actual smaller orbit patch. Frames at the new
center are independent, and a nontrivial stabilizer still counts. -/
theorem exists_actual_original_deck_beta_isotropy_refinement
    [Finite K] (hω : ψ.IsSymplectic η)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (hs : ∀ k : K,ContMDiff IB IB ∞ (fun x : X=>k•x))
    (u : W.Level μ c) (hu : ψ.stabilizer (W.levelAnchor μ c u)=K) :
    letI := W.levelChart μ c hμ hmul
    letI : IsManifold IK ∞ (W.Level μ c) := W.levelIsManifold μ c hμ hmul
    letI := W.deckLevelAction K μ hμ c hC
    letI : MeasurableSpace (W.Level μ c) := borel (W.Level μ c)
    letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ c) :=
      borel (ActualOriginalLiteralMomentOrbitSpace μ hμ c)
    ∃ (β : SymplecticForm KS (W.Level μ c)) (m : ℕ) (a : RealCoordinates (2*m)≃L[ℝ]KS)
      (V : Opens (W.Level μ c)),
      β.form=Form.pullback (E:=KS) (W.levelAnchor μ c) η.form ∧ u∈V ∧
      (V:Set (W.Level μ c))⊆(chartAt KS u).source ∧
      (∀ (k : K) z,k•z∈V ↔ z∈V) ∧
      ∀ x∈V,(MulAction.stabilizer K x).map K.subtype=ψ.stabilizer (W.levelAnchor μ c x) ∧
        ∀ b : RealCoordinates (2*m)≃L[ℝ]KS,
          ActualBetaIsotropyRefinement K β a b u V (W.originalOrbitAnchor μ hμ c) x := by
  let L := W.Level μ c
  let Q := ActualOriginalLiteralMomentOrbitSpace μ hμ c
  letI := W.levelChart μ c hμ hmul
  letI : IsManifold IK ∞ L := W.levelIsManifold μ c hμ hmul
  letI := W.deckLevelAction K μ hμ c hC
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  let β : SymplecticForm KS L := ⟨_,(W.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1⟩
  obtain ⟨m,hD⟩ := actual_reduced_beta_model_even β u
  let a : RealCoordinates (2*m)≃L[ℝ]KS :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [finrank_euclideanSpace_fin,hD])).toContinuousLinearEquiv
  have hA (k : K) : ContMDiff IK IK ∞ (fun x : L=>k•x) := W.deckLevel_smooth K μ hμ c hC hmul hs k
  have hFix (k : K) : k•u=u := by
    apply Subtype.ext
    have hk : k.val∈ψ.stabilizer (W.slice u.val) := hu.symm ▸ k.property
    obtain ⟨l,hl,he⟩ := (W.deck_ambient_anchor_stabilizer K hC u.val k.val).mp hk
    have he' : l=k := Subtype.ext he
    exact he' ▸ hl
  let B' : Opens L := ⟨(chartAt KS u).source,(chartAt KS u).open_source⟩
  obtain ⟨V,hU,hV,hI⟩ := exists_actual_finite_fixed_open_shrink u hFix (fun k=>(hA k).continuous)
    B' (mem_chart_source KS u)
  obtain ⟨hp,ho⟩ := W.originalOrbitAnchor_continuous_open μ hμ c
  have hF := W.originalOrbitAnchor_fibers_are_deck_orbits K hC μ hμ c
  refine ⟨β,m,a,V,rfl,hU,hV,hI,fun x hx=>⟨actual_original_level_refinement_stabilizer W K hC μ hμ c x,
    fun b=>?_⟩⟩
  exact actual_beta_isotropy_refinement_from_signed_action β a b u V hV hI
    (W.originalOrbitAnchor μ hμ c) hp ho hF hA
    (actual_original_level_deck_preserves_signed_beta W K hC μ hμ c hω hmul hs) x hx

#print axioms actual_original_level_refinement_stabilizer
#print axioms actual_original_level_deck_preserves_signed_beta
#print axioms exists_actual_original_deck_beta_isotropy_refinement

end CannasHarness.Smooth.Ch30ActualIsotropyBetaRefinement
