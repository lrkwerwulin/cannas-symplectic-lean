import CannasHarness.Chapter30ActualNativeEffectivePrincipalChart
import CannasHarness.Chapter30ActualIsotropyLinearOrbitModel
import CannasHarness.Chapter30ActualOriginalMomentLevelAnchorQuotient
import CannasHarness.Chapter30ActualCrossWindowInvariantQuotient

/-! Actual native Bochner chart for a literal original regular
slice level. Its effective derivative quotient gives the same
open part of the original whole moment-level orbit quotient.
The local principal stratum is open dense and coordinate-Haar
conull; its full original ambient stabilizer is the embedded
native ineffective kernel, not a supposedly free old action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
open Ch30FiniteCoverVolume Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow
open Ch30ActualLiteralSliceIsotropy Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualLevelIsotropyLinearization Ch30ActualOneLinearOrbitChart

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

theorem exists_actual_original_effective_regular_level_chart
    {ψ : SmoothAction D G ES M} {η : SymplecticForm ES M}
    (W : ActualNativeMomentWindow (D:=D) (E:=ES) ψ B X)
    (H : Subgroup G) [Finite H] [MulAction H X] (hC : W.DeckCover H)
    (hS : ∀ a : H,ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun x : X=>a•x))
    (μ : M→TD) (hμ : IsMomentMap ψ η μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (c : TD) (x : W.Level μ c) :
    letI := W.levelChart μ c hμ hmul
    letI := W.deckLevelAction H μ hμ c hC
    let s := fun a : MulAction.stabilizer H x=>W.deckLevel_smooth H μ hμ c hC hmul hS a.val
    let r := actualNativeStabilizerLinearRep x s
    ∃ C : ActualSeparatedIsotropyLinearization H KS x,
      letI := actualNativeEffectiveTargetAction s C
      letI : MeasurableSpace KS := borel KS
      ∃ (O : Opens (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
        (e : ActualNativeOrbitQuotient (ActualEffectiveLinearGroup r) (actualIsotropyLinearTarget C)≃ₜO),
        W.originalOrbitAnchor μ hμ c x∈O ∧
        (O:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))=
          range (fun y : C.neighborhood.carrier=>W.originalOrbitAnchor μ hμ c y.val) ∧
        (∀ v : actualIsotropyLinearTarget C,
          (e (actualNativeOrbitClass (G:=ActualEffectiveLinearGroup r) v)).val=
            W.originalOrbitAnchor μ hμ c ((actualIsotropyChartHomeomorph C).symm v).val) ∧
        FaithfulSMul (ActualEffectiveLinearGroup r) (actualIsotropyLinearTarget C) ∧
        (∀ a : MulAction.stabilizer H x,a∈r.ker ↔
          (fun y : W.Level μ c=>a.val•y)=ᶠ[𝓝 x](id : W.Level μ c→W.Level μ c)) ∧
        (∀ y : C.neighborhood.carrier,y∈actualNativeEffectiveSliceRegular s C →
          ψ.stabilizer (W.levelAnchor μ c y.val)=r.ker.map (H.subtype.comp (MulAction.stabilizer H x).subtype)) ∧
        ∀ (ν : Measure KS),Measure.IsAddHaarMeasure ν →
          IsOpen (actualNativeEffectiveTargetRegular s C) ∧ Dense (actualNativeEffectiveTargetRegular s C) ∧
          ν ((actualIsotropyLinearTarget C:Set KS)\actualLinearRepRegular (actualEffectiveLinearRep r))=0 ∧
          IsOpen (actualNativeEffectiveSliceRegular s C) ∧ Dense (actualNativeEffectiveSliceRegular s C) := by
  letI := W.levelChart μ c hμ hmul
  letI := W.levelIsManifold μ c hμ hmul
  letI := W.deckLevelAction H μ hμ c hC
  letI : MeasurableSpace KS := borel KS
  letI : BorelSpace KS := ⟨rfl⟩
  have hSm := W.deckLevel_smooth H μ hμ c hC hmul hS
  letI : ContinuousConstSMul H (W.Level μ c) := ⟨fun a=>(hSm a).continuous⟩
  let K := MulAction.stabilizer H x
  let s := fun a : K=>hSm a.val
  let r := actualNativeStabilizerLinearRep x s
  obtain ⟨C⟩ := exists_actual_separated_isotropy_linearization x s
  letI := actualIsotropyNeighborhoodAction C.neighborhood
  letI := actualIsotropyLinearTargetAction C s
  letI := actualNativeEffectiveTargetAction s C
  let f : C.neighborhood.carrier→ActualOriginalLiteralMomentOrbitSpace μ hμ c :=
    W.originalOrbitAnchor μ hμ c∘Subtype.val
  have hAO := W.originalOrbitAnchor_continuous_open μ hμ c
  have hf (x y : C.neighborhood.carrier) : f x=f y ↔ x∈MulAction.orbit K y :=
    (W.originalOrbitAnchor_fibers_are_deck_orbits H hC μ hμ c x.val y.val).trans
      (actual_isotropy_neighborhood_orbits_iff C.neighborhood x y)
  obtain ⟨Q⟩ := exists_actual_literal_open_orbit_quotient_chart f
    (hAO.2.comp C.neighborhood.carrier.isOpen.isOpenMap_subtype_val) (hAO.1.comp continuous_subtype_val) hf
  obtain ⟨D,_,hD⟩ := actual_isotropy_source_target_orbit_homeomorph C s
  obtain ⟨F,_,hF⟩ := actual_native_effective_target_orbit_homeomorph s C
  let e := (F.symm.trans D.symm).trans Q.chart
  have hAt (v : actualIsotropyLinearTarget C) :
      (e (actualNativeOrbitClass (G:=ActualEffectiveLinearGroup r) v)).val=
        W.originalOrbitAnchor μ hμ c ((actualIsotropyChartHomeomorph C).symm v).val := by
    change (Q.chart (D.symm (F.symm (actualNativeOrbitClass (G:=ActualEffectiveLinearGroup r) v)))).val=_
    rw [hF v,hD v,Q.values]
    rfl
  have hX : W.originalOrbitAnchor μ hμ c x∈Q.carrier := by
    change W.originalOrbitAnchor μ hμ c x∈(Q.carrier:Set (ActualOriginalLiteralMomentOrbitSpace μ hμ c))
    rw [Q.exact_image]
    exact ⟨⟨x,C.neighborhood.center_mem⟩,rfl⟩
  have hOrig (y : W.Level μ c) :
      ψ.stabilizer (W.levelAnchor μ c y)=(MulAction.stabilizer H y).map H.subtype := by
    ext a
    refine (W.deck_ambient_anchor_stabilizer H hC y.val a).trans ?_
    constructor
    · rintro ⟨b,hb,he⟩
      exact Subgroup.mem_map.mpr ⟨b,Subtype.ext hb,he⟩
    · intro h
      obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp h
      have ha : b•y=y := hb
      exact ⟨b,congrArg Subtype.val ha,he⟩
  refine ⟨C,Q.carrier,e,hX,Q.exact_image,hAt,actual_native_effective_target_faithful s C,
    fun a=>actual_native_stabilizer_kernel_iff_original_germ s C a,?_,?_⟩
  · intro y hy
    rw [hOrig,(actual_native_effective_slice_regular_stabilizer s C y).mp hy,Subgroup.map_map]
  · intro ν hν
    letI : Measure.IsAddHaarMeasure ν := hν
    exact actual_native_effective_chart_regular_open_dense_conull s C ν

#print axioms exists_actual_original_effective_regular_level_chart
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
