import CannasHarness.Chapter30ActualCrossWindowOriginalOrbitClass
import CannasHarness.Chapter30ActualMomentWindowDeckLevel

/-! A native phase window maps a slice to the *whole literal
original moment level orbit quotient*. The anchor itself is
open there, because its saturation is the actual phase-product
image by the original open map. Its orbit fibers are exactly
the actual deck orbits, not an assumed local quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCrossWindow
open Ch30FiniteCoverVolume Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction

private theorem actual_open_map_restrict_literal_preimage
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X→Y) (hF : IsOpenMap F) (V : Set Y) : IsOpenMap (V.restrictPreimage F) := by
  intro W hW
  obtain ⟨U,hU,hEq⟩ := isOpen_induced_iff.mp hW
  refine isOpen_induced_iff.mpr ⟨F '' U,hF U hU,?_⟩
  rw [←hEq,Set.image_restrictPreimage]

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  {ψ : SmoothAction D G (RealCoordinates (2*n)) M}
  {η : SymplecticForm (RealCoordinates (2*n)) M}
local notation "TD" => (D→L[ℝ]ℝ)

abbrev ActualOriginalLiteralMomentOrbitSpace (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :=
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  ActualNativeOrbitQuotient G (ActualNativeFixedLevel μ c)

theorem actual_original_literal_fixed_level_continuous_const_smul
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :
    letI := actualOriginalLiteralFixedLevelAction μ hμ c
    ContinuousConstSMul G (ActualNativeFixedLevel μ c) := by
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  refine ⟨fun g=>?_⟩
  have hg : Continuous (fun x : M=>ψ.action g x) :=
    ψ.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact (hg.comp continuous_subtype_val).subtype_mk _

namespace ActualNativeMomentWindow
variable (W : ActualNativeMomentWindow (D:=D) (E:=RealCoordinates (2*n)) ψ B X)

def originalOrbitAnchor (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD)
    (x : W.Level μ c) : ActualOriginalLiteralMomentOrbitSpace μ hμ c :=
  actualOriginalLiteralFixedLevelOrbitClass μ hμ c ⟨W.levelAnchor μ c x,x.property⟩

/-- The actual anchor is open into the genuine quotient of the
whole original level, whether or not that level is globally
regular. No quotient manifold is supplied. -/
theorem originalOrbitAnchor_continuous_open
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) :
    Continuous (W.originalOrbitAnchor μ hμ c) ∧ IsOpenMap (W.originalOrbitAnchor μ hμ c) := by
  let F := W.ambient
  let L := ActualNativeFixedLevel μ c
  let S : Set M := μ⁻¹' {c}
  have hFact := actual_original_phase_moment_factors ψ η μ hμ W.slice F W.projection_eq
  let C : G×W.Level μ c≃ₜF⁻¹'S :=
    (actualPhaseMomentLevelHomeomorph (μ∘F) (W.moment μ) hFact c).symm
  let b : G×W.Level μ c→L := actualPhaseMomentLevelProjection F μ (W.moment μ) hFact c
  have hB : b=(S.restrictPreimage F)∘C := rfl
  have hbC : Continuous b := hB ▸ ((W.ambient_localDiff.contMDiff.continuous.restrictPreimage).comp C.continuous)
  have hbO : IsOpenMap b := by
    rw [hB]
    exact (actual_open_map_restrict_literal_preimage F W.ambient_localDiff.isOpenMap S).comp C.isOpenMap
  letI := actualOriginalLiteralFixedLevelAction μ hμ c
  letI : ContinuousConstSMul G L := actual_original_literal_fixed_level_continuous_const_smul μ hμ c
  let q : L→ActualOriginalLiteralMomentOrbitSpace μ hμ c := actualOriginalLiteralFixedLevelOrbitClass μ hμ c
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  let a := W.originalOrbitAnchor μ hμ c
  have he (t : G×W.Level μ c) : q (b t)=a t.2 := by
    exact ((actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c
        (⟨W.levelAnchor μ c t.2,t.2.property⟩ : L) (b t)).mpr
      ⟨t.1,(W.ambient_apply (t.1,t.2.val)).symm⟩).symm
  have ha : q∘b∘(fun x : W.Level μ c=>((1:G),x))=a := funext fun x=>he (1,x)
  have haC : Continuous a := by
    rw [←ha]
    exact hq.continuous.comp (hbC.comp (continuous_const.prodMk continuous_id))
  refine ⟨haC,fun V hV=>?_⟩
  have hO := (hq.isOpenMap.comp hbO) ((univ:Set G)×ˢV) (isOpen_univ.prod hV)
  have hr : (q∘b) '' ((univ:Set G)×ˢV)=a '' V := by
    ext y
    constructor
    · rintro ⟨⟨g,x⟩,⟨_,hx⟩,rfl⟩
      exact ⟨x,hx,(he (g,x)).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(1,x),⟨mem_univ _,hx⟩,he (1,x)⟩
  change IsOpen (a '' V)
  rw [←hr]
  exact hO

theorem originalOrbitAnchor_fibers_are_deck_orbits
    (H : Subgroup G) [MulAction H X] (hC : W.DeckCover H)
    (μ : M→TD) (hμ : IsMomentMap ψ η μ) (c : TD) (x y : W.Level μ c) :
    letI := W.deckLevelAction H μ hμ c hC
    W.originalOrbitAnchor μ hμ c x=W.originalOrbitAnchor μ hμ c y ↔ x∈MulAction.orbit H y := by
  letI := W.deckLevelAction H μ hμ c hC
  letI d := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := d.toSMul
  let L := ActualNativeFixedLevel μ c
  have hE :
      W.originalOrbitAnchor μ hμ c y=W.originalOrbitAnchor μ hμ c x ↔
        ∃ b : G,ψ.action b (W.slice y.val)=W.slice x.val :=
    actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c
      (⟨W.levelAnchor μ c y,y.property⟩:L) (⟨W.levelAnchor μ c x,x.property⟩:L)
  constructor
  · intro h
    obtain ⟨g,hg⟩ := hE.mp h.symm
    have hf : W.ambient (1,x.val)=W.ambient (g,y.val) :=
      (W.ambient_unit x.val).trans (hg.symm.trans (W.ambient_apply (g,y.val)).symm)
    obtain ⟨a,ha⟩ := hC.apply_eq_iff_mem_orbit.mp (Subtype.ext hf)
    have ha' : a•y.val=x.val := congrArg (fun z : G×X=>z.2) ha
    exact ⟨a,Subtype.ext ha'⟩
  · rintro ⟨a,ha⟩
    exact (hE.mpr ⟨(a:G),(W.deck_level_anchor_equivariant H μ hμ c hC a y).symm.trans
      (congrArg (W.levelAnchor μ c) ha)⟩).symm

end ActualNativeMomentWindow
#print axioms actual_original_literal_fixed_level_continuous_const_smul
#print axioms ActualNativeMomentWindow.originalOrbitAnchor_continuous_open
#print axioms ActualNativeMomentWindow.originalOrbitAnchor_fibers_are_deck_orbits
end CannasHarness.Smooth.Ch30ActualCrossWindow
