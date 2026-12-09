import CannasHarness.CannasSix.Ch18.PointwiseCompleteArnoldLiouvilleCounterexample

/-! Theorem 18.12(a), printed p.110 / physical PDF 118:b012:
a counterexample to the original one-point-completeness inference.
The accepted Euclidean Darboux domain is open, with genuine momenta,
canonical native Hamiltonian fields, and regular zero level. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000

noncomputable section
open Set Function Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18PointwiseComplete

local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)

def origin : S := ⟨0,by change (0 : V) (0 : Fin 2) * (0 : V) (1 : Fin 2) < 1; simp⟩

private theorem xy_axis_eq_zero (i : Fin 2) (t : ℝ) :
    (t • direction i).1 (0 : Fin 2) * (t • direction i).1 (1 : Fin 2) = 0 := by
  fin_cases i <;>
    simp [direction, EuclideanSpace.single, PiLp.smul_apply]

def axisTrajectory (i : Fin 2) (t : ℝ) : S :=
  ⟨t • direction i, by change _ < (1 : ℝ); rw [xy_axis_eq_zero]; norm_num⟩

private def velocity (i : Fin 2) : ℝ →L[ℝ] P :=
  (1 : ℝ →L[ℝ] ℝ).smulRight (direction i)

private theorem velocity_apply (i : Fin 2) (t : ℝ) :
    velocity i t = t • direction i := by simp [velocity]

private theorem axis_contMDiff (i : Fin 2) : ContMDiff IR IP ∞ (axisTrajectory i) := by
  apply (ContMDiff.subtypeVal_comp_iff domain (axisTrajectory i)).mp
  have h : (Subtype.val : S → P) ∘ axisTrajectory i = velocity i := by
    funext t
    exact (velocity_apply i t).symm
  rw [h]
  exact (velocity i).contDiff.contMDiff

theorem axisTrajectory_isIntegralCurve (i : Fin 2) :
    IsMIntegralCurve (I := IP) (axisTrajectory i) (hamiltonianVector symplectic (momentum i)) := by
  intro t
  have hAxis := (axis_contMDiff i).mdifferentiableAt (x := t) (by simp)
  have h := (openSubtypeInclusion_hasMFDerivAt (axisTrajectory i t)).comp t hAxis.hasMFDerivAt
  have hval : (Subtype.val : S → P) ∘ axisTrajectory i = velocity i := by
    funext u
    exact (velocity_apply i u).symm
  have hD := h.mfderiv
  rw [hval, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hD
  change velocity i = (ContinuousLinearMap.id ℝ P).comp
    (show ℝ →L[ℝ] P from mfderiv IR IP (axisTrajectory i) t) at hD
  rw [ContinuousLinearMap.id_comp] at hD
  rw [momentum_hamiltonian]
  exact (congrArg (fun A : ℝ →L[ℝ] P =>
    HasMFDerivAt IR IP (axisTrajectory i) t A) hD.symm).mp hAxis.hasMFDerivAt

theorem origin_complete_all (i : Fin 2) :
    IntegralFlowCompleteAt symplectic (momentum i) origin :=
  ⟨axisTrajectory i,Subtype.ext (zero_smul ℝ (direction i)),axisTrajectory_isIntegralCurve i⟩

private theorem axis_mem_level (i : Fin 2) (t : ℝ) :
    axisTrajectory i t ∈ integralLevel momentum (0 : V) := by
  intro j
  change (t • direction i).2 j = (0 : V) j
  simp [direction]

theorem origin_level : origin ∈ integralLevel momentum (0 : V) :=
  fun i => by rfl

def incompletePoint : S := axisTrajectory 1 1

theorem incompletePoint_in_origin_component :
    incompletePoint ∈ connectedComponentIn (integralLevel momentum (0 : V)) origin := by
  let Y := range (axisTrajectory (1 : Fin 2))
  have hY : IsPreconnected Y := isPreconnected_range ((axis_contMDiff 1).continuous)
  have hp : origin ∈ Y := ⟨0,Subtype.ext (zero_smul ℝ _)⟩
  have hL : Y ⊆ integralLevel momentum (0 : V) := by
    rintro _ ⟨t,rfl⟩
    exact axis_mem_level 1 t
  exact hY.subset_connectedComponentIn hp hL (show incompletePoint ∈ Y from ⟨1,rfl⟩)

/-- Derivative uniqueness in the ambient real model forces every
purported global curve through this point to hit the excluded wall. -/
theorem incompletePoint_not_complete :
    ¬ IntegralFlowCompleteAt symplectic (momentum (0 : Fin 2)) incompletePoint := by
  rintro ⟨γ,hzero,hflow⟩
  let u : ℝ → P := (Subtype.val : S → P) ∘ γ
  let a : ℝ → P := fun t => velocity 0 t + incompletePoint.val
  have hu (t : ℝ) : HasFDerivAt u (velocity 0) t := by
    have F := (openSubtypeInclusion_hasMFDerivAt (γ t)).comp t (hflow t)
    have hF : HasFDerivAt u ((ContinuousLinearMap.id ℝ P).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (show P from hamiltonianVector symplectic (momentum 0) (γ t)))) t :=
      F.hasFDerivAt
    rw [ContinuousLinearMap.id_comp, momentum_hamiltonian] at hF
    exact hF
  have ha (t : ℝ) : HasFDerivAt a (velocity 0) t := (velocity 0).hasFDerivAt.add_const _
  have he := eq_of_fderiv_eq (fun t => (hu t).differentiableAt)
    (fun t => (ha t).differentiableAt)
    (fun t => (hu t).fderiv.trans (ha t).fderiv.symm) 0 (by
      change (γ 0).val = velocity 0 0 + incompletePoint.val
      rw [hzero,map_zero,zero_add])
  have hwall := congrFun he 1
  change (γ 1).val = velocity 0 1 + incompletePoint.val at hwall
  have hz := (γ 1).property
  change (γ 1).val.1 (0 : Fin 2) * (γ 1).val.1 (1 : Fin 2) < 1 at hz
  rw [hwall, velocity_apply] at hz
  simp [incompletePoint,axisTrajectory,direction, EuclideanSpace.single] at hz

theorem component_not_linearFlowCoordinates :
    ¬ HasLinearFlowCoordinates symplectic momentum
      (connectedComponentIn (integralLevel momentum (0 : V)) origin) := by
  rintro ⟨k,e,L,_,_,hcurves⟩
  let q : connectedComponentIn (integralLevel momentum (0 : V)) origin :=
    ⟨incompletePoint,incompletePoint_in_origin_component⟩
  let γ : ℝ → S := fun t =>
    (e.symm (translateAngles (L (EuclideanSpace.single (0 : Fin 2) t)) (e q))).val
  apply incompletePoint_not_complete
  refine ⟨γ,?_,hcurves 0 q⟩
  have hz : (EuclideanSpace.single (0 : Fin 2) (0 : ℝ) : V) = 0 := by
    ext i
    simp [EuclideanSpace.single,PiLp.single_apply]
  have hT : translateAngles (L (0 : V)) (e q) = e q := by
    ext j <;> simp [translateAngles]
  have h₀ : e.symm (translateAngles (L (EuclideanSpace.single (0 : Fin 2) 0)) (e q)) = q := by
    rw [hz,hT,e.symm_apply_apply]
  exact congrArg Subtype.val h₀

/-- Refutes the precise archived literal proposition insofar as it
contains its global linear-flow conclusion in part (a). No assertion
is made about the standalone local Darboux-chart clause in part (b). -/
theorem original_arnoldLiouvilleStatement_false :
    ¬ arnoldLiouvilleStatement system momentum (0 : V) := by
  intro h
  have hC := (h integrable regular_zero).2 origin origin_level origin_complete_all
  exact component_not_linearFlowCoordinates hC.1

end CannasHarness.Smooth.Ch18PointwiseComplete
