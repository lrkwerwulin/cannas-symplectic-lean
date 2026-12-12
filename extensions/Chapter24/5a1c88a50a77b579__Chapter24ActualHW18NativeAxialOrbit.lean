import CannasHarness.Chapter24ActualHW18NativeAxialSymmetry
import CannasHarness.Chapter24ActualHW18RoundMetricSmoothEnergy

/-! Actual infinitesimal axial rotation. Work directly with the
time derivative of the smooth joint action, compared explicitly with
the derivative of the genuine one-parameter orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 85000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance nativeAxialOrbitFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,PendulumPhaseModel)

def actualPendulumAxialOrbit (p : Phase) (t : ℝ) : Phase := cotangentTurn (Circle.exp t) p

theorem actualPendulumAxialOrbit_zero (p : Phase) : actualPendulumAxialOrbit p 0 = p := by
  rw [actualPendulumAxialOrbit,Circle.exp_zero,cotangentTurn_one]

theorem actualPendulumAxialOrbit_joint_smooth :
    ContMDiff IT IP ∞ (fun x : ℝ × Phase => actualPendulumAxialOrbit x.2 x.1) := by
  rw [pendulumPhaseModel_withCorners]
  exact cotangentTurn_joint_smooth.comp (contMDiff_circleExp.prodMap contMDiff_id)

def actualPendulumAxialTimeTangent (x : ℝ × Phase) : PendulumPhaseModel :=
  mfderiv IT IP (fun x : ℝ × Phase => actualPendulumAxialOrbit x.2 x.1) x (1,0)

def actualPendulumAxialGenerator (p : Phase) : PendulumPhaseModel :=
  actualPendulumAxialTimeTangent (0,p)

set_option maxHeartbeats 100000 in
theorem actualPendulumAxialTimeTangent_eq_orbit_derivative (p : Phase) (t : ℝ) :
    actualPendulumAxialTimeTangent (t,p) = mfderiv JR IP (actualPendulumAxialOrbit p) t (1 : ℝ) := by
  let F : ℝ × Phase → Phase := fun x => actualPendulumAxialOrbit x.2 x.1
  have hF : MDifferentiableAt IT IP F (t,p) :=
    actualPendulumAxialOrbit_joint_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_prod_eq_add_apply (I := JR) (I' := IP) (I'' := IP)
    (v := ((1,0) : ℝ × PendulumPhaseModel)) hF
  change actualPendulumAxialTimeTangent (t,p) =
    mfderiv JR IP (actualPendulumAxialOrbit p) t (1 : ℝ) +
      mfderiv IP IP (fun z : Phase => actualPendulumAxialOrbit z t) p 0 at h
  rwa [map_zero,add_zero] at h

theorem actualPendulumAxialOrbit_mdifferentiableAt (p : Phase) (t : ℝ) :
    MDifferentiableAt JR IP (actualPendulumAxialOrbit p) t := by
  let F : ℝ × Phase → Phase := fun x => actualPendulumAxialOrbit x.2 x.1
  let Q : ℝ → ℝ × Phase := fun r => (r,p)
  have hId : MDifferentiableAt JR JR (id : ℝ → ℝ) t := mdifferentiableAt_id
  have hP : MDifferentiableAt JR IP (fun _ : ℝ => p) t := mdifferentiableAt_const
  have hQ : MDifferentiableAt JR IT Q t :=
    MDifferentiableAt.prodMk (I := JR) (I' := JR) (I'' := IP) hId hP
  have hF : MDifferentiableAt IT IP F (Q t) :=
    actualPendulumAxialOrbit_joint_smooth.contMDiffAt.mdifferentiableAt (by simp)
  change MDifferentiableAt JR IP (F ∘ Q) t
  exact MDifferentiableAt.comp (I := JR) (I' := IT) (I'' := IP) t hF hQ

#print axioms actualPendulumAxialOrbit_joint_smooth
#print axioms actualPendulumAxialTimeTangent_eq_orbit_derivative
end CannasHarness.Smooth.Ch24HW18
