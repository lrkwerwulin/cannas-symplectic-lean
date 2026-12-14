import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient

/-! Cannas §24.3 b010: genuine residual quotient-group action and the
literal homeomorphism of orbit quotients for a normal subgroup.
This is the topological tier, not a theorem on reduced two-forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualNormalOrbitStages

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) [H.Normal]

abbrev FirstOrbitQuotient (X : Type*) [MulAction G X] :=
  Quotient (MulAction.orbitRel H X)

abbrev DirectOrbitQuotient (X : Type*) [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

local notation "J" => FirstOrbitQuotient H X
local notation "Q" => DirectOrbitQuotient (G := G) X
local notation "q₁" => Quotient.mk (MulAction.orbitRel H X)
local notation "qG" => Quotient.mk (MulAction.orbitRel G X)

omit [H.Normal] in
private theorem orbitImpAmbient (x y : X) (h : MulAction.orbitRel H X x y) :
    MulAction.orbitRel G X x y := by
  obtain ⟨t,ht⟩ := MulAction.orbitRel_apply.mp h
  exact MulAction.orbitRel_apply.mpr ⟨t.val,ht⟩

private theorem normalTranslateRelation (g : G) (x y : X) (h : MulAction.orbitRel H X x y) :
    MulAction.orbitRel H X (g • x) (g • y) := by
  obtain ⟨t,ht⟩ := MulAction.orbitRel_apply.mp h
  let k : H := ⟨g*t.val*g⁻¹, Subgroup.Normal.conj_mem ‹H.Normal› t.val t.property g⟩
  refine MulAction.orbitRel_apply.mpr ⟨k,?_⟩
  change (g*t.val*g⁻¹) • (g • y) = g • x
  rw [← mul_smul, mul_assoc (g*t.val), inv_mul_cancel, mul_one, mul_smul]
  exact congrArg (g • ·) ht

private def ambAction (g : G) : J → J :=
  Quotient.map (g • ·) (normalTranslateRelation H g)

@[reducible] private def ambientFirstAction : MulAction G J where
  smul := ambAction H
  one_smul p := by
    refine Quotient.inductionOn p ?_
    intro x
    exact congrArg q₁ (one_smul G x)
  mul_smul g k p := by
    refine Quotient.inductionOn p ?_
    intro x
    exact congrArg q₁ (mul_smul g k x)

private def normalStageEnd : G →* Function.End J :=
  letI : MulAction G J := ambientFirstAction H
  MulAction.toEndHom

private theorem normalSubgroup_actsTrivially : H ≤ (normalStageEnd (X := X) H).ker := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  funext p
  refine Quotient.inductionOn p ?_
  intro x
  change q₁ (g • x) = q₁ x
  exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨⟨g,hg⟩,rfl⟩)

/-- The actual action of the actual quotient group, obtained because
the normal subgroup acts trivially after the first orbit projection. -/
@[reducible] def residualAction : MulAction (G ⧸ H) J :=
  MulAction.ofEndHom (QuotientGroup.lift H (normalStageEnd H) (normalSubgroup_actsTrivially H))

attribute [local instance] residualAction

theorem residualAction_mk (g : G) (x : X) :
    (QuotientGroup.mk g : G ⧸ H) • q₁ x = q₁ (g • x) := rfl

abbrev StagedOrbitQuotient := Quotient (MulAction.orbitRel (G ⧸ H) J)
local notation "K" => StagedOrbitQuotient (X := X) H
local notation "q₂" => Quotient.mk (MulAction.orbitRel (G ⧸ H) J)

/-- The two actual orbit relations of representatives are the same. -/
theorem stagedRelation_iff (x y : X) :
    MulAction.orbitRel (G ⧸ H) J (q₁ x) (q₁ y) ↔ MulAction.orbitRel G X x y := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := MulAction.orbitRel_apply.mp h
    change a • q₁ y = q₁ x at ha
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    rw [residualAction_mk] at ha
    obtain ⟨t,ht⟩ := MulAction.orbitRel_apply.mp (Quotient.exact ha.symm)
    exact MulAction.orbitRel_apply.mpr ⟨t.val*g,(mul_smul t.val g y).trans ht⟩
  · intro h
    obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp h
    exact MulAction.orbitRel_apply.mpr ⟨QuotientGroup.mk g,(residualAction_mk H g y).trans
      (congrArg q₁ hg)⟩

private def firstToDirect : J → Q :=
  Quotient.map id (orbitImpAmbient H)

private theorem firstToDirect_stageInvariant (a b : J)
    (h : MulAction.orbitRel (G ⧸ H) J a b) : firstToDirect H a = firstToDirect H b := by
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  exact Quotient.sound ((stagedRelation_iff H x y).mp h)

def stagedToDirect : K → Q := Quotient.lift (firstToDirect H) (firstToDirect_stageInvariant H)

def directToStaged : Q → K :=
  Quotient.lift (fun x ↦ q₂ (q₁ x)) (fun x y h ↦ Quotient.sound ((stagedRelation_iff H x y).mpr h))

theorem stagedToDirect_mk (x : X) : stagedToDirect H (q₂ (q₁ x)) = qG x := rfl
theorem directToStaged_mk (x : X) : directToStaged H (qG x) = q₂ (q₁ x) := rfl

variable [TopologicalSpace X]

omit [H.Normal] in
private theorem continuous_mkFirst : Continuous (q₁ : X → J) := continuous_quot_mk
private theorem continuous_mkSecond : Continuous (q₂ : J → K) := continuous_quot_mk

private theorem continuous_stagedToDirect : Continuous (stagedToDirect (X := X) H) := by
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel (G ⧸ H) J)).continuous_iff.mpr
  change Continuous (firstToDirect H : J → Q)
  exact continuous_id.quotient_map' _

private theorem continuous_directToStaged : Continuous (directToStaged (X := X) H) := by
  apply (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G X)).continuous_iff.mpr
  exact (continuous_mkSecond H).comp (continuous_mkFirst H)

/-- Reduction of the same final subset in stages or all at once gives
the actual orbit-quotient homeomorphism, with literal forward and
inverse formulas on representatives. -/
def normalOrbitStagesHomeomorph : K ≃ₜ Q where
  toFun := stagedToDirect H
  invFun := directToStaged H
  left_inv p := by
    refine Quotient.inductionOn p ?_
    intro a
    exact Quotient.inductionOn a (fun x ↦ rfl)
  right_inv p := Quotient.inductionOn p (fun x ↦ rfl)
  continuous_toFun := continuous_stagedToDirect H
  continuous_invFun := continuous_directToStaged H

theorem normalOrbitStagesHomeomorph_mk (x : X) :
    normalOrbitStagesHomeomorph H (q₂ (q₁ x)) = qG x := rfl

theorem normalOrbitStagesHomeomorph_symm_mk (x : X) :
    (normalOrbitStagesHomeomorph H).symm (qG x) = q₂ (q₁ x) := rfl

/-- This is joint continuity for the quotient group and actual orbit
quotient, not merely a separate homeomorphism for each acting element. -/
theorem residualAction_jointContinuous [TopologicalSpace G] [IsTopologicalGroup G]
    [ContinuousSMul G X] :
    Continuous (fun p : (G ⧸ H) × J ↦ p.1 • p.2) := by
  letI : ContinuousConstSMul H X := ⟨fun h ↦ continuous_const.smul (g := id) continuous_id⟩
  have ho : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : G → G ⧸ H) (q₁ : X → J)) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap MulAction.isOpenQuotientMap_quotientMk
  apply ho.isQuotientMap.continuous_iff.mpr
  have h : (fun p : (G ⧸ H) × J ↦ p.1 • p.2) ∘ Prod.map QuotientGroup.mk (q₁ : X → J) =
      (q₁ : X → J) ∘ (fun p : G × X ↦ p.1 • p.2) := by
    funext p
    exact residualAction_mk H p.1 p.2
  rw [h]
  exact (continuous_mkFirst H).comp (continuous_fst.smul continuous_snd)

#print axioms residualAction_mk
#print axioms stagedRelation_iff
#print axioms normalOrbitStagesHomeomorph_mk
#print axioms normalOrbitStagesHomeomorph_symm_mk
#print axioms residualAction_jointContinuous
end CannasHarness.Chapter24ActualNormalOrbitStages

