import CannasHarness.Chapter24ActualHW18OriginalTrajectoryLocalCoordinates

/-! The circle-valued azimuth of an arbitrary actual original solution
satisfies the angular equation in the ambient complex plane. Changing
local angle charts therefore causes no difficulty. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
namespace CannasHarness.Smooth.Ch24HW18

attribute [local instance] finrank_real_complex_fact'
local instance originalTrajectoryAzimuthFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)

def actualOriginalPendulumAzimuth {j : ℝ} (hj : j ≠ 0) (η : ℝ → MomentumLevel j) (t : ℝ) : Circle :=
  (actualPendulumLevelHeightProduct hj (η t)).1

theorem coeCircleClock_hasDerivAt (g : Circle) {θ : ℝ → ℝ} {t a : ℝ} (h : HasDerivAt θ a t) :
    HasDerivAt (fun s => ((circleClock g (θ s) : Circle) : ℂ))
      ((a : ℂ)*Complex.I*(circleClock g (θ t) : ℂ)) t := by
  let F : ℝ → ℂ := fun s => Complex.exp ((θ s : ℂ)*Complex.I)*(g : ℂ)
  let c := Complex.exp ((θ t : ℂ)*Complex.I)
  have h0 : HasDerivAt F (c*((a : ℂ)*Complex.I)*(g : ℂ)) t :=
    ((h.ofReal_comp.mul_const Complex.I).cexp).mul_const (g : ℂ)
  change HasDerivAt F ((a : ℂ)*Complex.I*(c*(g : ℂ))) t
  exact h0.congr_deriv (by ring)

theorem actualOriginalTrajectory_azimuth_derivative {j : ℝ} (hj : j ≠ 0) (η : ℝ → MomentumLevel j)
    {U : Set ℝ} (hη : IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (η t).val) U)
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s => (actualOriginalPendulumAzimuth hj η s : ℂ))
      ((sphericalAngularSpeed j (actualReducedPendulumHeightPath hj (pendulumOrbitProjection ∘ η) t).val : ℂ) *
        Complex.I * (actualOriginalPendulumAzimuth hj η t : ℂ)) t := by
  let z := actualReducedPendulumHeightPath hj (pendulumOrbitProjection ∘ η)
  let g := (actualPendulumLevelHeightProduct hj (η t)).1
  let p := originalLevelLocalCenter hj (η t)
  let A : PendulumVaryingCoordinates → ℝ := fun x => x.1.1
  obtain ⟨Q,hQt,hC,hQ,hv⟩ := actualOriginalTrajectory_localCoordinates hj η hη ht
  change Q t = p at hQt
  change (fun s => actualPendulumLevelHeightProduct hj (η s)) =ᶠ[𝓝 t]
      (varyingAngleLevelCoordinates g ∘ Q) at hC
  let θ : ℝ → ℝ := A ∘ Q
  let DQ : ℝ →L[ℝ] PendulumVaryingModel := mfderiv JR JF Q t
  let Dθ : PendulumVaryingModel →L[ℝ] ℝ := mfderiv JF JR A (Q t)
  let D : PendulumVaryingModel →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ PendulumReducedModel).comp (ContinuousLinearMap.fst ℝ PendulumAngularModel ℝ)
  have hA : MDifferentiableAt JF JR A (Q t) :=
    varyingParameterAngle_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hc : (mfderiv JR JR θ t : ℝ →L[ℝ] ℝ) = Dθ.comp DQ := mfderiv_comp t hA hQ
  have hDθ : Dθ = D := varyingParameterAngle_mfderiv (Q t)
  have hDQ : DQ 1 = sphericalVaryingHamiltonianVector (includeVaryingCoordinates p) := hv
  rw [hDθ] at hc
  have hd := congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) hc
  change mfderiv JR JR θ t (1 : ℝ) = D (DQ (1 : ℝ)) at hd
  have hz : (z t).val = (includeVaryingCoordinates p).1.2.1 :=
    congrArg (fun r : PendulumReducedCoordinates => r.1.val)
      (actualPendulumLevelHeightProduct_projection hj (η t))
  have hAngular : mfderiv JR JR θ t (1 : ℝ) = sphericalAngularSpeed j (z t).val := by
    rw [hd,hDQ,hz]
    rfl
  have hθD : DifferentiableAt ℝ θ t := (hA.comp t hQ).differentiableAt
  have hθF : HasFDerivAt θ (mfderiv JR JR θ t) t := by
    rw [mfderiv_eq_fderiv]
    exact hθD.hasFDerivAt
  have hθ : HasDerivAt θ (sphericalAngularSpeed j (z t).val) t := by
    rw [← hAngular]
    exact hθF.hasDerivAt
  have hClock := coeCircleClock_hasDerivAt g hθ
  have hEq : (fun s => (actualOriginalPendulumAzimuth hj η s : ℂ)) =ᶠ[𝓝 t]
      (fun s => ((circleClock g (θ s) : Circle) : ℂ)) := by
    filter_upwards [hC] with s hs
    exact congrArg (fun x : PendulumLevelCoordinates => (x.1 : ℂ)) hs
  let G : ℝ → ℂ := fun s => (actualOriginalPendulumAzimuth hj η s : ℂ)
  have hval : G t = (circleClock g (θ t) : ℂ) := hEq.self_of_nhds
  change HasDerivAt G ((sphericalAngularSpeed j (z t).val : ℂ)*Complex.I*(G t)) t
  rw [hval]
  exact hClock.congr_of_eventuallyEq hEq

#print axioms coeCircleClock_hasDerivAt
#print axioms actualOriginalTrajectory_azimuth_derivative
end CannasHarness.Smooth.Ch24HW18
