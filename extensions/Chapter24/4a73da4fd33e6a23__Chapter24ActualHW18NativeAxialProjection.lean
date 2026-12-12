import CannasHarness.Chapter24ActualHW18NativeAxialOrbit

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 85000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap
namespace CannasHarness.Smooth.Ch24HW18

local instance nativeAxialProjectionFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "IT" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,PendulumPhaseModel)

theorem actualPendulumAxialTimeTangent_projects (t : ℝ) (p : Phase) :
    mfderiv IP IS (fun b : Phase => b.proj) (actualPendulumAxialOrbit p t)
      (actualPendulumAxialTimeTangent (t,p)) = nativeAxialVelocity (actualPendulumAxialOrbit p t).proj := by
  let P : Phase → Sphere := fun p => p.proj
  let F := actualPendulumAxialOrbit p
  have hP : MDifferentiableAt IP IS P (F t) := by
    rw [pendulumPhaseModel_withCorners]
    exact actualPhaseProjection_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hF : MDifferentiableAt JR IP F t := actualPendulumAxialOrbit_mdifferentiableAt p t
  have h := mfderiv_comp (I := JR) (I' := IP) (I'' := IS) t hP hF
  have he : P ∘ F = sphereRealOrbit p.proj := rfl
  rw [he] at h
  have hv := congrArg (fun L : ℝ →L[ℝ] Model => L 1) h
  change (mfderiv JR IS (sphereRealOrbit p.proj) t (1 : ℝ) : Model) =
    mfderiv IP IS P (F t) (mfderiv JR IP F t (1 : ℝ)) at hv
  rw [actualPendulumAxialTimeTangent_eq_orbit_derivative]
  exact hv.symm.trans (sphereOrbit_mfderiv_at_time_one p.proj t)

theorem actualPendulumAxialOrbit_tautological_time (p : Phase) (t : ℝ) :
    nativePendulumTautological (actualPendulumAxialOrbit p t)
      (mfderiv JR IP (actualPendulumAxialOrbit p) t (1 : ℝ)) = nativeAngularMomentum p := by
  rw [← actualPendulumAxialTimeTangent_eq_orbit_derivative]
  let b := actualPendulumAxialOrbit p t
  let y := actualPendulumAxialTimeTangent (t,p)
  let a : Model → ℝ := b.snd
  have h : (mfderiv PhaseI IS (fun b : Phase => b.proj) b : PendulumPhaseModel →L[ℝ] Model) =
    mfderiv IP IS (fun b : Phase => b.proj) b := by
    rw [pendulumPhaseModel_withCorners]
  change a (mfderiv PhaseI IS (fun b : Phase => b.proj) b y) = _
  exact (congrArg (fun L : PendulumPhaseModel →L[ℝ] Model => a (L y)) h).trans
    ((congrArg a (actualPendulumAxialTimeTangent_projects t p)).trans
      (nativeAngularMomentum_turn (Circle.exp t) p))

theorem actualPendulumAxialGenerator_tautological (p : Phase) :
    nativePendulumTautological p (actualPendulumAxialGenerator p) = nativeAngularMomentum p := by
  have h := actualPendulumAxialOrbit_tautological_time p 0
  rw [← actualPendulumAxialTimeTangent_eq_orbit_derivative,actualPendulumAxialOrbit_zero] at h
  exact h

#print axioms actualPendulumAxialTimeTangent_projects
#print axioms actualPendulumAxialGenerator_tautological
#print axioms actualPendulumAxialOrbit_tautological_time
end CannasHarness.Smooth.Ch24HW18
