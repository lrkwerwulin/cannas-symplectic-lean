import CannasHarness.Chapter30ActualFreeNativeWindowLevelDiffeomorph
import CannasHarness.Chapter30ActualFreeOriginalQuotientAtlas

/-! True original principal trivializations over every actual
free quotient chart carrier. The total open is the literal
preimage by the original orbit projection, not a new quotient.
The product projection and original phase equivariance are exact. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualPhaseCoarea Ch30ActualNativeOrbitWindow
open CannasHarness.Chapter29StandardCircleProductManifold

section Open
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem actual_free_native_open_val_localDiff (U : Opens M) :
    IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (Subtype.val : U→M) := by
  intro x
  refine ⟨actualNativeOpenInclusionPartial (E:=E) U x,?_,fun _ _=>rfl⟩
  rw [actual_native_open_inclusion_partial_source (E:=E)]
  exact mem_univ x
end Open

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension I n)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local notation "ID" => 𝓘(ℝ,D)
local instance chapter30ActualFreeNativePrincipalTrivializationCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {hμ : IsMomentMap ψ w μ} {c : CircleProductModel I→L[ℝ]ℝ}
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "LP" => P.val.window.Level μ c
local notation "EP" => ActualStandardLevelCoordinates P.val.model TD
local notation "IP" => 𝓘(ℝ,EP)

def originalPrincipalWindow : Opens L :=
  ⟨p ⁻¹' (P.val.openImage:Set Q),
    P.val.openImage.isOpen.preimage (actual_coarea_original_level_class_isOpenQuotientMap hμ c).continuous⟩

def phaseCarrierMap (x : G×P.val.carrier) : P.originalPrincipalWindow :=
  ⟨(P.fullLevelMap (x.1,x.2.val)).val,by
    change p (P.fullLevelMap (x.1,x.2.val)).val∈P.val.openImage
    rw [P.fullLevelMap_class]
    exact ⟨x.2.val,x.2.property,rfl⟩⟩

theorem phaseCarrierMap_class (x : G×P.val.carrier) :
    p (P.phaseCarrierMap x).val=P.val.window.originalOrbitAnchor μ hμ c x.2.val :=
  P.fullLevelMap_class (x.1,x.2.val)

variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

theorem phaseCarrierMap_bijective : Bijective P.phaseCarrierMap := by
  constructor
  · intro x y h
    have he : P.val.window.projection (x.1,x.2.val.val)=
        P.val.window.projection (y.1,y.2.val.val) :=
      Subtype.ext (congrArg (fun t : P.originalPrincipalWindow=>t.val.val) h)
    have hxy := P.fullAmbientProjection_bijective.1 he
    exact Prod.ext (congrArg (fun t : G×P.val.slice=>t.1) hxy)
      (Subtype.ext (Subtype.ext (congrArg (fun t : G×P.val.slice=>t.2) hxy)))
  · intro z
    have hz : p z.val∈P.val.openImage := z.property
    obtain ⟨x,hx,he⟩ := hz
    obtain ⟨g,hg⟩ := (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c
      ⟨P.val.window.levelAnchor μ c x,x.property⟩ z.val).mp he
    exact ⟨(g,⟨x,hx⟩),Subtype.ext (Subtype.ext ((P.fullLevelMap_val (g,x)).trans hg))⟩

theorem phaseCarrierMap_localDiff :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := P.val.window.levelChart μ c hμ hᵐ
    IsLocalDiffeomorph ((ID).prod IP) IL ∞ P.phaseCarrierMap := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := P.val.window.levelChart μ c hμ hᵐ
  let j : G×P.val.carrier→G×LP := Prod.map id Subtype.val
  let e := P.fullLevelDiffeomorph hR
  have hj : IsLocalDiffeomorph ((ID).prod IP) ((ID).prod IP) ∞ j :=
    actual_native_product_open_inclusion P.val.carrier
  apply actual_native_local_diff_lift_open_target ((ID).prod IP) P.originalPrincipalWindow P.phaseCarrierMap
  intro x
  exact ((hj x).comp IL P.fullLevelImage (e.isLocalDiffeomorph (j x))).comp IL L
    (actual_free_native_open_val_localDiff P.fullLevelImage (e (j x)))

def phaseCarrierDiffeomorph :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := P.val.window.levelChart μ c hμ hᵐ
    Diffeomorph ((ID).prod IP) IL (G×P.val.carrier) P.originalPrincipalWindow ∞ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := P.val.window.levelChart μ c hμ hᵐ
  exact (P.phaseCarrierMap_localDiff hR).diffeomorphOfBijective P.phaseCarrierMap_bijective

def carrierOrbitMap (x : P.val.carrier) : P.val.openImage :=
  ⟨P.val.window.originalOrbitAnchor μ hμ c x.val,⟨x.val,x.property,rfl⟩⟩

theorem carrierOrbitMap_bijective : Bijective P.carrierOrbitMap := by
  refine ⟨fun x y h=>Subtype.ext (P.anchor_injective
    (congrArg (Subtype.val : P.val.openImage→Q) h)),?_⟩
  rintro ⟨q,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

variable [T2Space M] (hω : ψ.IsSymplectic w)
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)

def carrierOrbitDiffeomorph :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := P.val.window.levelChart μ c hμ hᵐ
    Diffeomorph IP IF P.val.carrier P.val.openImage ∞ := by
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  have hs : IsLocalDiffeomorph IP IF ∞ P.carrierOrbitMap := by
    apply actual_native_local_diff_lift_open_target IP P.val.openImage P.carrierOrbitMap
    intro x
    exact (actual_free_native_open_val_localDiff P.val.carrier x).comp IF Q
      (P.orbitAnchor_localDiffAt_of_mem hμ c hω hR hFree x.val x.property)
  exact hs.diffeomorphOfBijective P.carrierOrbitMap_bijective

/-- The actual principal product over this exact open of the same
original native quotient. Both inverse and forward are smooth. -/
def principalDiffeomorph :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    Diffeomorph ((ID).prod IF) IL (G×P.val.openImage) P.originalPrincipalWindow ∞ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  let e : Diffeomorph IF IP P.val.openImage P.val.carrier ∞ :=
    (P.carrierOrbitDiffeomorph hR hω hFree).symm
  let d : Diffeomorph ((ID).prod IF) ((ID).prod IP)
      (G×P.val.openImage) (G×P.val.carrier) ∞ := {
    toFun := fun x=>(x.1,e x.2)
    invFun := fun x=>(x.1,e.symm x.2)
    left_inv := fun x=>Prod.ext rfl (e.symm_apply_apply x.2)
    right_inv := fun x=>Prod.ext rfl (e.apply_symm_apply x.2)
    contMDiff_toFun := contMDiff_fst.prodMk (e.contMDiff.comp contMDiff_snd)
    contMDiff_invFun := contMDiff_fst.prodMk (e.symm.contMDiff.comp contMDiff_snd) }
  exact d.trans (P.phaseCarrierDiffeomorph hR)

theorem principalDiffeomorph_class (x : G×P.val.openImage) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    p (P.principalDiffeomorph hR hω hFree x).val=x.2.val := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  let e := P.carrierOrbitDiffeomorph hR hω hFree
  change p (P.phaseCarrierMap (x.1,e.symm x.2)).val=x.2.val
  exact (P.phaseCarrierMap_class (x.1,e.symm x.2)).trans
    (congrArg (Subtype.val : P.val.openImage→Q) (e.apply_symm_apply x.2))

theorem principalDiffeomorph_phase (g : G) (x : G×P.val.openImage) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    (P.principalDiffeomorph hR hω hFree (g*x.1,x.2)).val =
      actualOriginalFreeLevelAction hμ c (g,(P.principalDiffeomorph hR hω hFree x).val) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := P.val.window.levelChart μ c hμ hᵐ
  let e := P.carrierOrbitDiffeomorph hR hω hFree
  change (P.phaseCarrierMap (g*x.1,e.symm x.2)).val=
    actualOriginalFreeLevelAction hμ c (g,(P.phaseCarrierMap (x.1,e.symm x.2)).val)
  exact P.fullLevelMap_phase g (x.1,(e.symm x.2).val)

end ActualFreeOriginalQuotientPatch
#print axioms actual_free_native_open_val_localDiff
#print axioms ActualFreeOriginalQuotientPatch.phaseCarrierMap_bijective
#print axioms ActualFreeOriginalQuotientPatch.phaseCarrierMap_localDiff
#print axioms ActualFreeOriginalQuotientPatch.carrierOrbitDiffeomorph
#print axioms ActualFreeOriginalQuotientPatch.principalDiffeomorph
#print axioms ActualFreeOriginalQuotientPatch.principalDiffeomorph_class
#print axioms ActualFreeOriginalQuotientPatch.principalDiffeomorph_phase
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
