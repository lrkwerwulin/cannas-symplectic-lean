import CannasHarness.Chapter26ActualSpRealRegularInverse
import CannasHarness.Chapter26ActualSpIdentityCayleyAlgebra
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! Actual quaternionic-unitary Cayley chart on the identity neighborhood
in the previously fixed inherited topology. Its target is the finite
real linear coordinate image of the actual skew-quaternion matrices. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Matrix Set Function Filter Topology
open scoped Matrix Quaternion ContDiff Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

local notation "H" => ℍ[ℝ]

def spRealSkewModel (n : Type*) : Submodule ℝ (SpRealMatrixCoordinates n) :=
  (spSubmodule n).map (spRealCoordinateLin n).toLinearMap

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n H
local notation "E" => SpRealMatrixCoordinates n
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "c" => spRealCoordinateLin n

omit [Fintype n] [DecidableEq n] in
theorem spRealSkew_mem_iff (x : E) :
    x ∈ spRealSkewModel n ↔ ((c).symm x)ᴴ = -(c).symm x := by
  change x ∈ (spSubmodule n).map (c).toLinearMap ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨A,hA,e⟩
    change c A = x at e
    rw [← e, LinearEquiv.symm_apply_apply]
    exact hA
  · intro h
    exact ⟨(c).symm x,h,(c).apply_symm_apply x⟩

def spRealCayleyGroupPatch (n : Type*) [Fintype n] [DecidableEq n] :
    Set (unitary (Matrix n n H)) :=
  {Q | IsUnit (Q.val+1)}

def spRealCayleySkewPatch (n : Type*) [Fintype n] [DecidableEq n] :
    Set (spRealSkewModel n) :=
  {x | IsUnit (1-(spRealCoordinateLin n).symm x.val)}

theorem spRealCayleyGroupPatch_open : IsOpen (spRealCayleyGroupPatch n) :=
  spRealUnitLocus_open.preimage (continuous_subtype_val.add continuous_const)

theorem spRealCayleySkewPatch_open : IsOpen (spRealCayleySkewPatch n) :=
  spRealUnitLocus_open.preimage (continuous_const.sub
    ((spRealCoordinateHomeo n).symm.continuous.comp continuous_subtype_val))

def spRealCayleyToSkew (Q : G) : K := by
  classical
  exact if h : Q ∈ spRealCayleyGroupPatch n
    then ⟨c (spCayleyMinus Q.val), by
      rw [spRealSkew_mem_iff,LinearEquiv.symm_apply_apply]
      exact spCayleyMinus_is_skew Q.val h Q.prop⟩
    else 0

def spRealCayleyFromSkew (x : K) : G := by
  classical
  exact if h : x ∈ spRealCayleySkewPatch n
    then ⟨spCayleyPlus ((c).symm x.val),
      spCayleyPlus_mem_unitary ((c).symm x.val) h ((spRealSkew_mem_iff x.val).mp x.prop)⟩
    else 1

theorem spRealCayleyToSkew_val (Q : G) (h : Q ∈ spRealCayleyGroupPatch n) :
    (spRealCayleyToSkew Q).val = c (spCayleyMinus Q.val) := by
  simp [spRealCayleyToSkew,h]

theorem spRealCayleyFromSkew_val (x : K) (h : x ∈ spRealCayleySkewPatch n) :
    (spRealCayleyFromSkew x).val = spCayleyPlus ((c).symm x.val) := by
  simp [spRealCayleyFromSkew,h]

theorem spRealCayleyToSkew_maps :
    MapsTo (spRealCayleyToSkew (n := n)) (spRealCayleyGroupPatch n) (spRealCayleySkewPatch n) := by
  intro Q hQ
  change IsUnit (1-(c).symm (spRealCayleyToSkew Q).val)
  rw [spRealCayleyToSkew_val _ hQ,LinearEquiv.symm_apply_apply]
  exact spCayleyMinus_domain_to_inverse Q.val hQ

theorem spRealCayleyFromSkew_maps :
    MapsTo (spRealCayleyFromSkew (n := n)) (spRealCayleySkewPatch n) (spRealCayleyGroupPatch n) := by
  intro x hx
  change IsUnit ((spRealCayleyFromSkew x).val+1)
  rw [spRealCayleyFromSkew_val _ hx]
  exact spCayleyPlus_domain_to_inverse ((c).symm x.val) hx

theorem spRealCayleyLeftInv :
    LeftInvOn (spRealCayleyFromSkew (n := n)) spRealCayleyToSkew (spRealCayleyGroupPatch n) := by
  intro Q hQ
  apply Subtype.ext
  rw [spRealCayleyFromSkew_val _ (spRealCayleyToSkew_maps hQ),
    spRealCayleyToSkew_val _ hQ,LinearEquiv.symm_apply_apply,spCayleyPlus_cayleyMinus _ hQ]

theorem spRealCayleyRightInv :
    LeftInvOn (spRealCayleyToSkew (n := n)) spRealCayleyFromSkew (spRealCayleySkewPatch n) := by
  intro x hx
  apply Subtype.ext
  rw [spRealCayleyToSkew_val _ (spRealCayleyFromSkew_maps hx),
    spRealCayleyFromSkew_val _ hx,spCayleyMinus_cayleyPlus _ hx,LinearEquiv.apply_symm_apply]

def spCayleyPlus_real (x : E) : E := c (spCayleyPlus ((c).symm x))

def spCayleyMinus_real (x : E) : E := c (spCayleyMinus ((c).symm x))

theorem spCayleyPlus_real_smoothAt (x : E) (h : IsUnit (1-(c).symm x)) :
    ContDiffAt ℝ ∞ (spCayleyPlus_real (n := n)) x := by
  let η : E := c (1:Mat)
  have hm : ContDiffAt ℝ ∞ (fun y : E => η-y) x := contDiffAt_const.sub contDiffAt_id
  have hp : ContDiffAt ℝ ∞ (fun y : E => η+y) x := contDiffAt_const.add contDiffAt_id
  have hi := (spRealCoordinateInv_smoothAt (η-x) (by
    simpa only [map_sub,η,LinearEquiv.symm_apply_apply] using h)).comp x hm
  have hx := (spRealCoordinateMul_smooth (n := n)).contDiffAt.comp x (hp.prodMk hi)
  change ContDiffAt ℝ ∞
    (fun y : E => c ((c).symm (η+y) * (c).symm (spRealCoordinateInv (η-y)))) x at hx
  unfold spCayleyPlus_real spCayleyPlus
  simpa only [spRealCoordinateInv,map_add,map_sub,η,LinearEquiv.symm_apply_apply] using hx

theorem spCayleyMinus_real_smoothAt (x : E) (h : IsUnit ((c).symm x+1)) :
    ContDiffAt ℝ ∞ (spCayleyMinus_real (n := n)) x := by
  let η : E := c (1:Mat)
  have hm : ContDiffAt ℝ ∞ (fun y : E => y-η) x := contDiffAt_id.sub contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (fun y : E => y+η) x := contDiffAt_id.add contDiffAt_const
  have hi := (spRealCoordinateInv_smoothAt (x+η) (by
    simpa only [map_add,η,LinearEquiv.symm_apply_apply] using h)).comp x hp
  have hx := (spRealCoordinateMul_smooth (n := n)).contDiffAt.comp x (hm.prodMk hi)
  change ContDiffAt ℝ ∞
    (fun y : E => c ((c).symm (y-η) * (c).symm (spRealCoordinateInv (y+η)))) x at hx
  unfold spCayleyMinus_real spCayleyMinus
  simpa only [spRealCoordinateInv,map_add,map_sub,η,LinearEquiv.symm_apply_apply] using hx

private theorem spRealCayleyToSkew_continuous :
    ContinuousOn (spRealCayleyToSkew (n := n)) (spRealCayleyGroupPatch n) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have he : ContinuousOn
      (fun Q : G => spCayleyMinus_real (spRealCoordinateHomeo n Q.val))
      (spRealCayleyGroupPatch n) := by
    intro Q hQ
    have hf : Continuous (fun P : G => spRealCoordinateHomeo n P.val) :=
      (spRealCoordinateHomeo n).continuous.comp continuous_subtype_val
    have hunit : IsUnit (Q.val+1) := hQ
    have hh : ContinuousAt (spCayleyMinus_real (n := n)) (spRealCoordinateHomeo n Q.val) := by
      rw [spRealCoordinateHomeo_eq_lin]
      exact (spCayleyMinus_real_smoothAt (c Q.val)
        (by simpa only [LinearEquiv.symm_apply_apply] using hunit)).continuousAt
    exact (hh.comp (f := fun P : G => spRealCoordinateHomeo n P.val)
      hf.continuousAt).continuousWithinAt
  refine he.congr fun Q hQ => ?_
  change (spRealCayleyToSkew Q).val = spCayleyMinus_real (spRealCoordinateHomeo n Q.val)
  rw [spRealCayleyToSkew_val Q hQ,spRealCoordinateHomeo_eq_lin,spCayleyMinus_real,
    LinearEquiv.symm_apply_apply]

private theorem spRealCayleyFromSkew_continuous :
    ContinuousOn (spRealCayleyFromSkew (n := n)) (spRealCayleySkewPatch n) := by
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  have he : ContinuousOn
      (fun x : K => (spRealCoordinateHomeo n).symm (spCayleyPlus_real x.val))
      (spRealCayleySkewPatch n) := by
    intro x hx
    have hh := (spCayleyPlus_real_smoothAt x.val hx).continuousAt.comp
      (continuous_subtype_val : Continuous (Subtype.val : K → E)).continuousAt
    exact ((spRealCoordinateHomeo n).symm.continuous.continuousAt.comp hh).continuousWithinAt
  refine he.congr fun x hx => ?_
  change (spRealCayleyFromSkew x).val = (spRealCoordinateHomeo n).symm (spCayleyPlus_real x.val)
  rw [spRealCayleyFromSkew_val x hx]
  apply (spRealCoordinateHomeo n).injective
  rw [Homeomorph.apply_symm_apply, spRealCoordinateHomeo_eq_lin,spCayleyPlus_real]

def actualSpIdentityCayleyChart (n : Type*) [Fintype n] [DecidableEq n] :
    OpenPartialHomeomorph (unitary (Matrix n n H)) (spRealSkewModel n) where
  toPartialEquiv := {
    toFun := spRealCayleyToSkew
    invFun := spRealCayleyFromSkew
    source := spRealCayleyGroupPatch n
    target := spRealCayleySkewPatch n
    map_source' := spRealCayleyToSkew_maps
    map_target' := spRealCayleyFromSkew_maps
    left_inv' := spRealCayleyLeftInv
    right_inv' := spRealCayleyRightInv }
  open_source := spRealCayleyGroupPatch_open
  open_target := spRealCayleySkewPatch_open
  continuousOn_toFun := spRealCayleyToSkew_continuous
  continuousOn_invFun := spRealCayleyFromSkew_continuous

theorem actualSpIdentityCayleyChart_at_one :
    (1 : G) ∈ (actualSpIdentityCayleyChart n).source ∧
      actualSpIdentityCayleyChart n (1 : G) = 0 := by
  have h : (1 : G) ∈ spRealCayleyGroupPatch n := spCayley_two_ones_isUnit
  refine ⟨h,?_⟩
  apply Subtype.ext
  change (spRealCayleyToSkew (1:G)).val = 0
  rw [spRealCayleyToSkew_val _ h]
  change c (spCayleyMinus (1:Mat)) = 0
  simp [spCayleyMinus]

theorem actualSpIdentityCayleyChart_at_zero :
    (0 : K) ∈ (actualSpIdentityCayleyChart n).target ∧
      (actualSpIdentityCayleyChart n).symm (0 : K) = 1 := by
  have h : (0 : K) ∈ spRealCayleySkewPatch n := by
    change IsUnit (1 - (c).symm (0:E))
    simp
  refine ⟨h,?_⟩
  apply Subtype.ext
  change (spRealCayleyFromSkew (0:K)).val = 1
  rw [spRealCayleyFromSkew_val _ h]
  change spCayleyPlus ((c).symm (0:E)) = 1
  simp [spCayleyPlus,Ring.inverse_one]

theorem actualSpCayleyParametrization_smoothAt (x : K) (h : x ∈ spRealCayleySkewPatch n) :
    ContDiffAt ℝ ∞ (fun y : K => c ((actualSpIdentityCayleyChart n).symm y).val) x := by
  have he := (spCayleyPlus_real_smoothAt x.val h).comp x (spRealSkewModel n).subtypeL.contDiff.contDiffAt
  apply he.congr_of_eventuallyEq
  filter_upwards [spRealCayleySkewPatch_open.mem_nhds h] with y hy
  change c (spRealCayleyFromSkew y).val = spCayleyPlus_real y.val
  rw [spRealCayleyFromSkew_val _ hy, spCayleyPlus_real]

#print axioms spRealSkew_mem_iff
#print axioms spCayleyPlus_real_smoothAt
#print axioms spCayleyMinus_real_smoothAt
#print axioms actualSpIdentityCayleyChart
#print axioms actualSpIdentityCayleyChart_at_one
#print axioms actualSpIdentityCayleyChart_at_zero
#print axioms actualSpCayleyParametrization_smoothAt

end
end CannasHarness.Smooth.Ch26CompactSymplectic
