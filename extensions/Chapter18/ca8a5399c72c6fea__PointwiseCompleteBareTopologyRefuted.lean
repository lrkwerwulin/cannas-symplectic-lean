import CannasHarness.CannasSix.Ch18.PuncturedPlaneNotAngleCylinder
import CannasHarness.CannasSix.Ch18.OpenDarbouxMoment

/-! Cannas da Silva 18.12(a), print p.110/PDF 118:b012: even
the topological cylinder conclusion alone fails under separate
completeness through the same base point. The actual regular zero
level is the twice-punctured plane at two points off both axes.
This strengthens the scope of the earlier flow-only counterexample,
without asserting failure of the whole-level Lemma 18.11 or
the standalone local Darboux clause (b). -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000

noncomputable section
open Set Function Filter TopologicalSpace
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch18BareTopologyCounterexample

open Ch18OpenDarbouxMoment Ch18PuncturedPlane

local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual open Darboux domain, with no restriction on the momenta. -/
def phaseDomain : Opens P where
  carrier := (fun p : P => euclideanPlane p.1) ⁻¹' (holesᶜ : Set Plane)
  is_open' := by
    have hc : IsClosed holes := (show holes.Finite from (Set.finite_singleton holeMinus).insert holePlus).isClosed
    exact hc.isOpen_compl.preimage (euclideanPlane.continuous.comp continuous_fst)

abbrev S := ↥phaseDomain

local notation "f" => (Ch18OpenDarbouxMoment.momentum (D := phaseDomain))
local notation "L" => (integralLevel f (0 : V))

private theorem axes_avoid_holes (i : Fin 2) (t : ℝ) :
    euclideanPlane (t • direction i).1 ∈ (holesᶜ : Set Plane) := by
  intro h
  have hh : euclideanPlane (t • direction i).1 = holePlus ∨
      euclideanPlane (t • direction i).1 = holeMinus := by
    simpa only [holes,mem_insert_iff,mem_singleton_iff] using h
  fin_cases i
  · have h0 : (euclideanPlane (t • direction (0 : Fin 2)).1).2 = 0 := by
      change (t • direction (0 : Fin 2)).1 (1 : Fin 2) = 0
      simp [direction,Ch18PointwiseComplete.direction,EuclideanSpace.single,PiLp.smul_apply]
    rcases hh with hp|hm
    · have hz : holePlus.2 = 0 := (congrArg (fun q : Plane => q.2) hp).symm.trans h0
      norm_num [holePlus] at hz
    · have hz : holeMinus.2 = 0 := (congrArg (fun q : Plane => q.2) hm).symm.trans h0
      norm_num [holeMinus] at hz
  · have h0 : (euclideanPlane (t • direction (1 : Fin 2)).1).1 = 0 := by
      change (t • direction (1 : Fin 2)).1 (0 : Fin 2) = 0
      simp [direction,Ch18PointwiseComplete.direction,EuclideanSpace.single,PiLp.smul_apply]
    rcases hh with hp|hm
    · have hz : holePlus.1 = 0 := (congrArg (fun q : Plane => q.1) hp).symm.trans h0
      norm_num [holePlus] at hz
    · have hz : holeMinus.1 = 0 := (congrArg (fun q : Plane => q.1) hm).symm.trans h0
      norm_num [holeMinus] at hz

def axisTrajectory (i : Fin 2) (t : ℝ) : S := ⟨t • direction i,axes_avoid_holes i t⟩

def origin : S := axisTrajectory 0 0

private theorem origin_val : origin.val = 0 := zero_smul ℝ _

theorem origin_mem_zeroLevel : origin ∈ L := fun i => by
  change origin.val.2 i = (0 : V) i
  rw [origin_val]
  rfl

private def speed (i : Fin 2) : ℝ →L[ℝ] P :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (direction i)

private theorem speed_apply (i : Fin 2) (t : ℝ) : speed i t = t • direction i := by
  simp [speed]

private theorem axis_contMDiff (i : Fin 2) : ContMDiff IR IP ∞ (axisTrajectory i) := by
  apply (ContMDiff.subtypeVal_comp_iff phaseDomain (axisTrajectory i)).mp
  have h : (Subtype.val : S → P) ∘ axisTrajectory i = speed i := by
    funext t
    exact (speed_apply i t).symm
  rw [h]
  exact (speed i).contDiff.contMDiff

theorem axisTrajectory_isIntegralCurve (i : Fin 2) :
    IsMIntegralCurve (I := IP) (axisTrajectory i)
      (hamiltonianVector (symplectic phaseDomain) (f i)) := by
  intro t
  have hAxis := (axis_contMDiff i).mdifferentiableAt (x := t) (by simp)
  have h := (openSubtypeInclusion_hasMFDerivAt (axisTrajectory i t)).comp t hAxis.hasMFDerivAt
  have hval : (Subtype.val : S → P) ∘ axisTrajectory i = speed i := by
    funext u
    exact (speed_apply i u).symm
  have hD := h.mfderiv
  rw [hval,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at hD
  change speed i = (ContinuousLinearMap.id ℝ P).comp
    (show ℝ →L[ℝ] P from mfderiv IR IP (axisTrajectory i) t) at hD
  rw [ContinuousLinearMap.id_comp] at hD
  rw [momentum_hamiltonian]
  exact (congrArg (fun A : ℝ →L[ℝ] P =>
    HasMFDerivAt IR IP (axisTrajectory i) t A) hD.symm).mp hAxis.hasMFDerivAt

theorem origin_complete (i : Fin 2) :
    IntegralFlowCompleteAt (symplectic phaseDomain) (f i) origin :=
  ⟨axisTrajectory i,Subtype.ext ((zero_smul ℝ (direction i)).trans origin_val.symm),
    axisTrajectory_isIntegralCurve i⟩

/-- The entire genuine zero level is exactly the open real plane with
the two indicated points deleted. -/
def zeroLevelHomeomorph : L ≃ₜ UnpuncturedPoints where
  toFun x := ⟨euclideanPlane x.val.val.1,x.val.property⟩
  invFun y := ⟨⟨(euclideanPlane.symm y.val,0),by
    change euclideanPlane (euclideanPlane.symm y.val) ∈ (holesᶜ : Set Plane)
    rw [euclideanPlane.apply_symm_apply]
    exact y.property⟩, fun _ => rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact euclideanPlane.symm_apply_apply x.val.val.1
    · ext i
      exact (x.property i).symm
  right_inv y := Subtype.ext (euclideanPlane.apply_symm_apply y.val)
  continuous_toFun := by
    have h : Continuous (fun x : L => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (euclideanPlane.continuous.comp (continuous_fst.comp h)).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun y : UnpuncturedPoints => (euclideanPlane.symm y.val,(0 : V))) :=
      (euclideanPlane.symm.continuous.comp continuous_subtype_val).prodMk continuous_const
    exact (h.subtype_mk _).subtype_mk _

theorem origin_component_is_zeroLevel : connectedComponentIn L origin = L := by
  letI : PathConnectedSpace UnpuncturedPoints :=
    isPathConnected_iff_pathConnectedSpace.mp twice_punctured_plane_pathConnected
  letI : PathConnectedSpace L :=
    zeroLevelHomeomorph.symm.surjective.pathConnectedSpace zeroLevelHomeomorph.symm.continuous
  have h : IsPreconnected L := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact (connectedComponentIn_subset L origin).antisymm
    (h.subset_connectedComponentIn origin_mem_zeroLevel subset_rfl)

theorem component_not_homeomorphicTo_any_angleCylinder (k : ℕ) (hk : k ≤ 2) :
    ¬ Nonempty ((connectedComponentIn L origin : Set S) ≃ₜ CylinderOfAngles 2 k) := by
  rintro ⟨e⟩
  let q := zeroLevelHomeomorph.symm.trans (Homeomorph.setCongr origin_component_is_zeroLevel.symm)
  exact twice_punctured_plane_not_angleCylinder k hk ⟨q.trans e⟩

/-- Counterexample to the precise pointwise-completeness implication
with only a homeomorphism to a rank-two angle cylinder as conclusion. -/
theorem original_18_12a_bare_topology_refuted :
    IsIntegrableFamily (system phaseDomain) f ∧
    IsRegularIntegralValue (E := P) f (0 : V) ∧
    origin ∈ L ∧ (∀ i, IntegralFlowCompleteAt (symplectic phaseDomain) (f i) origin) ∧
    ¬ (∃ k ≤ 2, Nonempty ((connectedComponentIn L origin : Set S) ≃ₜ CylinderOfAngles 2 k)) := by
  refine ⟨integrable phaseDomain,regular_zero phaseDomain,origin_mem_zeroLevel,origin_complete,?_⟩
  rintro ⟨k,hk,h⟩
  exact component_not_homeomorphicTo_any_angleCylinder k hk h

end CannasHarness.Smooth.Ch18BareTopologyCounterexample
