import CannasHarness.Chapter30ActualFreeNativePrincipalLevel

/-! The whole original level through a free phase window has
the genuine product geometry. We restrict the actual ambient
diffeomorphism (trivial literal deck group) to the actual
moment equation and prove the smoothness of both restricted maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
open Ch30ActualBetaBorelGluing Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualFiniteLevelSliceAction
open Ch30ActualPhaseHaar Ch30ActualFreePhaseReduction Ch30ActualCoarseBetaAgreement
open Ch30FiniteCoverVolume Ch30FiniteStabilizerChart
open CannasHarness.Chapter29StandardCircleProductManifold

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
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "ID" => 𝓘(ℝ,D)
local instance chapter30ActualFreeNativeWindowLevelDiffeomorphCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {hμ : IsMomentMap ψ w μ} {c : CircleProductModel I→L[ℝ]ℝ}
local notation "L" => ActualNativeFixedLevel μ c
local notation "p" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c

namespace ActualFreeOriginalQuotientPatch
variable (P : ActualFreeOriginalQuotientPatch hμ c)
local notation "X" => P.val.slice
local notation "LP" => P.val.window.Level μ c
local notation "EP" => ActualStandardLevelCoordinates P.val.model TD
local notation "IB" => 𝓘(ℝ,P.val.model)
local notation "IP" => 𝓘(ℝ,EP)
local notation "A" => P.val.window.image

theorem fullAmbientProjection_bijective : Bijective P.val.window.projection := by
  letI d := actualDiagonalSliceAction (S:=X) P.val.H
  letI : SMul P.val.H (G×X) := d.toSMul
  have hD : IsQuotientCoveringMap P.val.window.projection P.val.H := P.val.deck
  refine ⟨?_,hD.surjective⟩
  intro x y he
  obtain ⟨a,ha⟩ := hD.apply_eq_iff_mem_orbit.mp he
  have h₁ : a.val∈(⊥:Subgroup G) := P.property ▸ a.property
  have h₂ : a=(1:P.val.H) := Subtype.ext (Subgroup.mem_bot.mp h₁)
  have ha' : d.toSMul.smul a y=x := ha
  have hOne : d.toSMul.smul 1 y=y := d.one_smul y
  exact ((congrArg (fun k : P.val.H=>d.toSMul.smul k y) h₂).symm.trans ha').symm.trans hOne

def fullAmbientDiffeomorph : Diffeomorph ((ID).prod IB) IS (G×X) A ∞ :=
  P.val.window.localDiff.diffeomorphOfBijective P.fullAmbientProjection_bijective

theorem fullAmbientDiffeomorph_apply (x : G×X) :
    P.fullAmbientDiffeomorph x=P.val.window.projection x := rfl

theorem fullAmbientMomentFactor (x : G×X) :
    μ (P.val.window.ambient x)=P.val.window.moment μ x.2 :=
  (congrArg μ (P.val.window.ambient_apply x)).trans
    (actual_original_phase_moment_action_invariant ψ w μ hμ x.1 (P.val.window.slice x.2))

/-- Exactly the open subset of the literal original level cut
out by the physical image of the original phase window. -/
def fullLevelImage : Opens L :=
  ⟨(Subtype.val : L→M) ⁻¹' (A:Set M),(A).isOpen.preimage continuous_subtype_val⟩

def fullLevelMap (x : G×LP) : P.fullLevelImage :=
  ⟨⟨P.val.window.ambient (x.1,x.2.val),(P.fullAmbientMomentFactor (x.1,x.2.val)).trans x.2.property⟩,
    (P.val.window.projection (x.1,x.2.val)).property⟩

def fullLevelImageToAmbient (y : P.fullLevelImage) : A := ⟨y.val.val,y.property⟩

def fullLevelInverseBody (y : P.fullLevelImage) : G×X :=
  P.fullAmbientDiffeomorph.symm (P.fullLevelImageToAmbient y)

theorem fullLevelInverseBody_moment (y : P.fullLevelImage) :
    P.val.window.moment μ (P.fullLevelInverseBody y).2=c := by
  have h := P.fullAmbientDiffeomorph.apply_symm_apply (P.fullLevelImageToAmbient y)
  exact (P.fullAmbientMomentFactor (P.fullLevelInverseBody y)).symm.trans
    ((congrArg (fun z : A=>μ z.val) h).trans y.val.property)

def fullLevelInverse (y : P.fullLevelImage) : G×LP :=
  ((P.fullLevelInverseBody y).1,⟨(P.fullLevelInverseBody y).2,P.fullLevelInverseBody_moment y⟩)

theorem fullLevelMap_val (x : G×LP) :
    (P.fullLevelMap x).val.val=P.val.window.levelProductAnchor μ c x :=
  P.val.window.ambient_apply (x.1,x.2.val)

theorem fullLevelMap_class (x : G×LP) :
    p (P.fullLevelMap x).val=P.val.window.originalOrbitAnchor μ hμ c x.2 :=
  ((actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c
    ⟨P.val.window.levelAnchor μ c x.2,x.2.property⟩ (P.fullLevelMap x).val).mpr
      ⟨x.1,(P.fullLevelMap_val x).symm⟩).symm

theorem fullLevelMap_phase (g : G) (x : G×LP) :
    (P.fullLevelMap (g*x.1,x.2)).val=
      actualOriginalFreeLevelAction hμ c (g,(P.fullLevelMap x).val) := by
  apply Subtype.ext
  rw [P.fullLevelMap_val,actual_original_free_level_action_val,P.fullLevelMap_val]
  exact ψ.mul g x.1 (P.val.window.levelAnchor μ c x.2)

variable (hR : ∀ x : ActualNativeFixedLevel μ c,
  Surjective (mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel I→L[ℝ]ℝ) μ x.val :
    RealCoordinates (2*n)→L[ℝ](CircleProductModel I→L[ℝ]ℝ)))

theorem fullLevelImageToAmbient_smooth :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    ContMDiff IL IS ∞ P.fullLevelImageToAmbient := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  exact (ContMDiff.subtypeVal_comp_iff A P.fullLevelImageToAmbient).mp
    ((actual_original_regular_level_inclusion_smooth hμ c hR).comp contMDiff_subtype_val)

theorem fullLevelMap_smooth :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := P.val.window.levelChart μ c hμ hᵐ
    ContMDiff ((ID).prod IP) IL ∞ P.fullLevelMap := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := P.val.window.levelChart μ c hμ hᵐ
  letI : ChartedSpace (D×EP) (G×LP) := prodChartedSpace D G EP LP
  let j : G×LP→G×X := fun y=>(y.1,y.2.val)
  have hj : ContMDiff ((ID).prod IP) ((ID).prod IB) ∞ j :=
    contMDiff_fst.prodMk ((P.val.window.levelIncl_smooth μ c hμ hᵐ).comp contMDiff_snd)
  let f := P.val.window.ambient∘j
  have hf : ContMDiff 𝓘(ℝ,D×EP) IS ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact P.val.window.ambient_localDiff.contMDiff.comp hj
  have hm (y : G×LP) : μ (f y)=c :=
    (P.fullAmbientMomentFactor (j y)).trans y.2.property
  apply (ContMDiff.subtypeVal_comp_iff P.fullLevelImage P.fullLevelMap).mp
  rw [←modelWithCornersSelf_prod]
  exact actual_original_regular_level_smooth_lift hμ c hR f hf hm

theorem fullLevelInverse_smooth :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := P.val.window.levelChart μ c hμ hᵐ
    ContMDiff IL ((ID).prod IP) ∞ P.fullLevelInverse := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := P.val.window.levelChart μ c hμ hᵐ
  have hd : ContMDiff IL ((ID).prod IB) ∞ P.fullLevelInverseBody :=
    P.fullAmbientDiffeomorph.symm.contMDiff.comp (P.fullLevelImageToAmbient_smooth hR)
  have hs : ContMDiff IL IP ∞ (fun y=>(P.fullLevelInverse y).2) :=
    P.val.window.levelLift_smooth μ c hμ hᵐ (fun y=>(P.fullLevelInverseBody y).2)
      (contMDiff_snd.comp hd) (P.fullLevelInverseBody_moment)
  exact (contMDiff_fst.comp hd).prodMk hs

def fullLevelDiffeomorph :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := P.val.window.levelChart μ c hμ hᵐ
    Diffeomorph ((ID).prod IP) IL (G×LP) P.fullLevelImage ∞ := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := P.val.window.levelChart μ c hμ hᵐ
  exact {
    toFun := P.fullLevelMap
    invFun := P.fullLevelInverse
    left_inv := fun x=>by
      have h : P.fullLevelInverseBody (P.fullLevelMap x)=(x.1,x.2.val) :=
        P.fullAmbientDiffeomorph.symm_apply_apply (x.1,x.2.val)
      exact Prod.ext (congrArg (fun t : G×X=>t.1) h)
        (Subtype.ext (congrArg (fun t : G×X=>t.2) h))
    right_inv := fun y=>by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (Subtype.val : A→M)
        (P.fullAmbientDiffeomorph.apply_symm_apply (P.fullLevelImageToAmbient y))
    contMDiff_toFun := P.fullLevelMap_smooth hR
    contMDiff_invFun := P.fullLevelInverse_smooth hR }

end ActualFreeOriginalQuotientPatch
#print axioms ActualFreeOriginalQuotientPatch.fullAmbientProjection_bijective
#print axioms ActualFreeOriginalQuotientPatch.fullLevelMap_class
#print axioms ActualFreeOriginalQuotientPatch.fullLevelMap_phase
#print axioms ActualFreeOriginalQuotientPatch.fullLevelMap_smooth
#print axioms ActualFreeOriginalQuotientPatch.fullLevelInverse_smooth
#print axioms ActualFreeOriginalQuotientPatch.fullLevelDiffeomorph
end CannasHarness.Smooth.Ch30ActualFreeOriginalReduction
