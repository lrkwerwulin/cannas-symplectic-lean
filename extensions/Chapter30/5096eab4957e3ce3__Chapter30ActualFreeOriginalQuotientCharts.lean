import CannasHarness.Chapter30ActualRegularBandQuotientVolume
import CannasHarness.Chapter30ActualCoverAdaptedNativeAtlas

/-! In the free regular case the actual slice orbit anchor is an
open embedding into the SAME original topological orbit quotient.
Its genuine charts are actual stock slice coordinates, with the
correct common real dimension. The trivial subgroup hypothesis is
not applied to any nontrivial finite-stabilizer quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4750000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualBetaBorelGluing Ch30ActualRegularStabilizerFinite Ch30ActualPhaseCoarea
open Ch30ActualCoverLiouville CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

abbrev actualFreeReducedHalfDimension (I : Type) [Fintype I] (n : ℕ) : ℕ :=
  n-Module.finrank ℝ (CircleProductModel I)

def actualFreeFrameTransport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m m' : ℕ} (h : m=m') (a : RealCoordinates (2*m)≃L[ℝ]E) : RealCoordinates (2*m')≃L[ℝ]E :=
  h ▸ a

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IS" => 𝓘(ℝ,ES)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel I→L[ℝ]ℝ)
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "L" => ActualNativeFixedLevel μ c

/-- Only genuine native original coarse windows with literal
trivial stabilizer are used to make ordinary smooth charts. -/
structure ActualFreeOriginalQuotientPatch where
  val : ActualOriginalCoarseBetaWindow ψ w μ hμ hᵐ c
  property : val.H=⊥

namespace ActualFreeOriginalQuotientPatch
variable {hμ c} (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "LP" => P.val.window.Level μ c
local notation "EP" => ActualStandardLevelCoordinates P.val.model TD

theorem halfdim_eq : P.val.halfdim=actualFreeReducedHalfDimension I n := by
  have hdual : Module.finrank ℝ TD=Module.finrank ℝ D := by
    have h := (LinearMap.toContinuousLinearMap : Module.Dual ℝ D ≃ₗ[ℝ] TD).finrank_eq
    rw [Subspace.dual_finrank_eq] at h
    exact h.symm
  have hA := (P.val.window.ambient_localDiff.mfderivToContinuousLinearEquiv (by simp)
    ((1:G),P.val.center.val)).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (D×P.val.model)=Module.finrank ℝ ES at hA
  rw [Module.finrank_prod,finrank_euclideanSpace_fin] at hA
  have hB := P.val.frame.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (RealCoordinates (2*P.val.halfdim))=Module.finrank ℝ EP at hB
  simp only [finrank_euclideanSpace_fin,hdual] at hB
  change P.val.halfdim=n-Module.finrank ℝ D
  omega

def frame : EF≃L[ℝ]EP := actualFreeFrameTransport P.halfdim_eq P.val.frame

theorem anchor_injective : Injective (P.val.window.originalOrbitAnchor μ hμ c) := by
  letI := P.val.window.deckLevelAction P.val.H μ hμ c P.val.deck
  intro x y he
  obtain ⟨k,hk⟩ := (P.val.window.originalOrbitAnchor_fibers_are_deck_orbits P.val.H P.val.deck μ hμ c x y).mp he
  have hc : k.val∈(⊥:Subgroup G) := P.property ▸ k.property
  have h1 : k=(1:P.val.H) := Subtype.ext (Subgroup.mem_bot.mp hc)
  change k•y=x at hk
  rw [h1,one_smul] at hk
  exact hk.symm

theorem anchor_openEmbedding : IsOpenEmbedding (P.val.window.originalOrbitAnchor μ hμ c) := by
  obtain ⟨hC,hO⟩ := P.val.window.originalOrbitAnchor_continuous_open μ hμ c
  exact .of_continuous_injective_isOpenMap hC P.anchor_injective hO

def anchorEntry : OpenPartialHomeomorph LP Q :=
  letI : Nonempty LP := ⟨P.val.center⟩
  P.anchor_openEmbedding.toOpenPartialHomeomorph (P.val.window.originalOrbitAnchor μ hμ c)

theorem anchorEntry_source : P.anchorEntry.source=univ := by
  letI : Nonempty LP := ⟨P.val.center⟩
  exact P.anchor_openEmbedding.toOpenPartialHomeomorph_source _

theorem anchorEntry_apply (x : LP) : P.anchorEntry x=P.val.window.originalOrbitAnchor μ hμ c x := rfl

theorem anchorEntry_inverse (x : LP) :
    P.anchorEntry.symm (P.val.window.originalOrbitAnchor μ hμ c x)=x := by
  rw [←P.anchorEntry_apply x]
  apply P.anchorEntry.left_inv
  rw [P.anchorEntry_source]
  exact mem_univ x

def coordinate :
    letI := P.val.window.levelChart μ c hμ hᵐ
    PartialDiffeomorph 𝓘(ℝ,EP) 𝓘(ℝ,EF) LP EF ∞ :=
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI := P.val.window.levelIsManifold μ c hμ hᵐ
  (actualCoverTargetChart P.val.center).trans P.frame.symm.toDiffeomorph.toPartialDiffeomorph

theorem coordinate_source :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.coordinate.source=(chartAt EP P.val.center).source := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  change (chartAt EP P.val.center).source∩((chartAt EP P.val.center):LP→EP) ⁻¹' univ=_
  rw [preimage_univ,inter_univ]

theorem coordinate_target :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.coordinate.target=P.frame ⁻¹' (chartAt EP P.val.center).target := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  change (univ:Set EF)∩P.frame ⁻¹' (chartAt EP P.val.center).target=_
  rw [univ_inter]

theorem coordinate_apply (x : LP) :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.coordinate x=P.frame.symm (chartAt EP P.val.center x) := rfl

theorem coordinate_inverse (z : EF) :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.coordinate.symm z=(chartAt EP P.val.center).symm (P.frame z) := rfl

def chart : OpenPartialHomeomorph Q EF :=
  letI := P.val.window.levelChart μ c hμ hᵐ
  (P.anchorEntry.symm.trans P.coordinate.toOpenPartialHomeomorph).restr (P.val.openImage:Set Q)

theorem chart_source : P.chart.source=(P.val.openImage:Set Q) := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  unfold chart
  rw [OpenPartialHomeomorph.restr_source' _ _ P.val.openImage.isOpen,inter_eq_right]
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨?_,?_⟩
  · rw [←P.anchorEntry_apply x]
    change P.anchorEntry x∈P.anchorEntry.target
    apply P.anchorEntry.map_source
    rw [P.anchorEntry_source]
    exact mem_univ x
  · change P.anchorEntry.symm (P.val.window.originalOrbitAnchor μ hμ c x)∈P.coordinate.source
    rw [P.anchorEntry_inverse,P.coordinate_source]
    exact P.val.chart_in hx

theorem chart_apply_on_anchor (x : LP) :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.chart (P.val.window.originalOrbitAnchor μ hμ c x)=P.coordinate x := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  change P.coordinate (P.anchorEntry.symm (P.val.window.originalOrbitAnchor μ hμ c x))=_
  rw [P.anchorEntry_inverse]

theorem chart_symm_apply (z : EF) :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.chart.symm z=P.val.window.originalOrbitAnchor μ hμ c (P.coordinate.symm z) := rfl

theorem chart_target_mem (z : EF) (hz : z∈P.chart.target) :
    letI := P.val.window.levelChart μ c hμ hᵐ
    P.coordinate.symm z∈P.val.carrier ∧ z∈P.coordinate.target := by
  letI := P.val.window.levelChart μ c hμ hᵐ
  have ht : z∈(P.anchorEntry.symm.trans P.coordinate.toOpenPartialHomeomorph).target := by
    change z∈((P.anchorEntry.symm.trans P.coordinate.toOpenPartialHomeomorph).target∩_) at hz
    exact hz.1
  have hs : P.chart.symm z∈(P.val.openImage:Set Q) := by
    rw [←P.chart_source]
    exact P.chart.map_target hz
  have hz' : z∈P.coordinate.target := ht.1
  rw [P.chart_symm_apply] at hs
  obtain ⟨x,hx,he⟩ := hs
  have he' : x=P.coordinate.symm z := P.anchor_injective he
  exact ⟨he' ▸ hx,hz'⟩

end ActualFreeOriginalQuotientPatch

variable [T2Space M]

theorem exists_actual_free_original_quotient_patch
    (hω : ψ.IsSymplectic w)
    (hR : ∀ x : L,Surjective (mfderiv IS Iμ μ x.val : ES→L[ℝ]TD))
    (hFree : ∀ x : L,ψ.stabilizer x.val=⊥) (q : Q) :
    ∃ P : ActualFreeOriginalQuotientPatch hμ c,q∈P.chart.source := by
  letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
  obtain ⟨z,rfl⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective q
  obtain ⟨P,hP,_,h⟩ := exists_actual_original_regular_beta_window_packet hω μ hμ hᵐ c z (hR z)
  let A : ActualFreeOriginalQuotientPatch hμ c := ⟨P,hP.trans (hFree z)⟩
  refine ⟨A,?_⟩
  rw [A.chart_source]
  exact h

#print axioms ActualFreeOriginalQuotientPatch.halfdim_eq
#print axioms ActualFreeOriginalQuotientPatch.anchor_openEmbedding
#print axioms ActualFreeOriginalQuotientPatch.coordinate
#print axioms ActualFreeOriginalQuotientPatch.chart_source
#print axioms ActualFreeOriginalQuotientPatch.chart_target_mem
#print axioms exists_actual_free_original_quotient_patch
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
