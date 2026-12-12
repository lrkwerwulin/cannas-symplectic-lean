import CannasHarness.Chapter24ActualHW18GlobalAxialMomentum
import CannasHarness.Chapter24ActualHW18PrintedPolarHamiltonEquations
import CannasHarness.Chapter24ActualHW18QuadratureLift
import Mathlib.Analysis.Calculus.MeanValue

/-! Original Homework 18 (3): the actual lifted rotation is a symmetry,
and the intrinsic generator momentum is
conserved by every original Hamiltonian trajectory, through the poles
as well. The very same momentum is the printed azimuthal covector slot. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch24HW18

local instance originalNoetherFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "E" => PendulumPhaseModel
attribute [local instance] nativeModelPhaseIsManifold

set_option maxHeartbeats 300000 in
theorem actualPendulumAxialGenerator_energy_zero (p : Phase) :
    mfderiv IP JR actualSphericalPendulumEnergy p (actualPendulumAxialGenerator p) = 0 := by
  let H := actualSphericalPendulumEnergy
  let F := actualPendulumAxialOrbit p
  let D : Phase → PendulumPhaseModel →L[ℝ] ℝ := fun z => mfderiv IP JR H z
  let V : PendulumPhaseModel := mfderiv JR IP F 0 (1 : ℝ)
  have hF : MDifferentiableAt JR IP F 0 := actualPendulumAxialOrbit_mdifferentiableAt p 0
  have hH : MDifferentiableAt IP JR H (F 0) := by
    rw [pendulumPhaseModel_withCorners]
    exact actualSphericalPendulumEnergy_smooth_all.contMDiffAt.mdifferentiableAt (by simp)
  have he : H ∘ F = fun _ => H p := funext fun t => actualSphericalPendulumEnergy_turn (Circle.exp t) p
  have hc := mfderiv_comp (I := JR) (I' := IP) (I'' := JR) 0 hH hF
  have hv := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hc
  change mfderiv JR JR (H ∘ F) 0 (1 : ℝ) = D (F 0) V at hv
  rw [he,mfderiv_const,show F (0 : ℝ)=p from actualPendulumAxialOrbit_zero p] at hv
  have hg : actualPendulumAxialGenerator p = V := actualPendulumAxialTimeTangent_eq_orbit_derivative p 0
  change D p (actualPendulumAxialGenerator p) = 0
  rw [hg]
  exact hv.symm

theorem actualPendulumCanonical_swap (p : Phase) (u v : E) :
    Form.eval₂ nativeSphericalPendulumCanonical p v u =
      -Form.eval₂ nativeSphericalPendulumCanonical p u v := by
  let D := nativeSphericalPendulumCanonical p
  have h := D.toAlternatingMap.map_swap (![u,v] : Fin 2 → E)
    (i := 0) (j := 1) (by decide)
  have hV : (![u,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext i
    fin_cases i <;> simp
  rw [hV] at h
  exact h

theorem actualAngularMomentum_derivative_annihilates_Hamiltonian (p : Phase) (v : E)
    (hv : IsActualSphericalPendulumHamiltonianVector p v) :
    mfderiv IP JR nativeAngularMomentum p v = 0 := by
  let Y := actualPendulumAxialGenerator p
  have h := (hv.2 Y).trans (actualPendulumAxialGenerator_energy_zero p)
  rw [← actualPendulumAxialGenerator_signed_momentum,actualPendulumCanonical_swap]
  change -(Form.eval₂ nativeSphericalPendulumCanonical p v Y) = 0
  rw [h,neg_zero]

theorem actualAngularMomentum_derivative_zero_on_Hamiltonian_curve {f : ℝ → Phase} {U : Set ℝ}
    (hf : IsActualOriginalSphericalPendulumIntegralCurveOn f U) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (nativeAngularMomentum ∘ f) 0 t := by
  have hJ : MDifferentiableAt IP JR nativeAngularMomentum (f t) := by
    rw [pendulumPhaseModel_withCorners]
    exact nativeAngularMomentum_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp t hJ (hf t ht).1
  rw [mfderiv_eq_fderiv] at h
  have h' := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  have h0 : deriv (nativeAngularMomentum ∘ f) t = 0 :=
    h'.trans (actualAngularMomentum_derivative_annihilates_Hamiltonian _ _ (hf t ht).2)
  have hd : DifferentiableAt ℝ (nativeAngularMomentum ∘ f) t :=
    mdifferentiableAt_iff_differentiableAt.1 (hJ.comp t (hf t ht).1)
  simpa only [h0] using hd.hasDerivAt

theorem actualAngularMomentum_conserved_on_Hamiltonian_curve {f : ℝ → Phase} {U : Set ℝ}
    (hU : IsOpen U) (hI : OrdConnected U)
    (hf : IsActualOriginalSphericalPendulumIntegralCurveOn f U)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    nativeAngularMomentum (f t) = nativeAngularMomentum (f t₀) :=
  hU.is_const_of_deriv_eq_zero hI.isPreconnected
    (fun _ hx => (actualAngularMomentum_derivative_zero_on_Hamiltonian_curve hf hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (actualAngularMomentum_derivative_zero_on_Hamiltonian_curve hf hx).deriv) ht ht₀

theorem actualPrintedPolarMomentum_azimuth_coordinate (p : PendulumPrintedPhaseCoordinates) :
    let x : PendulumPrintedAngles := (p.1.2.1,p.1.1)
    let D : (ℝ × ℝ) →L[ℝ] Model :=
      mfderiv JP IS (fun y : PendulumPrintedAngles => actualPolarSphereBase y.1 y.2) x
    (show Model from nativeAxialVelocity (actualPrintedPolarPhase p).proj) = D (0,1) ∧
      nativeAngularMomentum (actualPrintedPolarPhase p) = p.2 := by
  let φ := p.1.2.1
  let g := Circle.exp p.1.1
  have hV : actualPolarVelocity φ g (0,1) =
      (show Model from nativeAxialVelocity (sphereTurn g (bandMeridian (pendulumInclinationHeight φ)))) := by
    unfold actualPolarVelocity actualMeridianPolarVelocity
    simp only [one_smul,mul_zero,_root_.map_zero,add_zero,sphereTurnDerivative_axial]
  have hP : (actualPrintedPolarPhase p).proj = sphereTurn g (bandMeridian (pendulumInclinationHeight φ)) :=
    actualPrintedPolarPhase_proj p
  have hD := actualPolarSphereBase_mfderiv (φ,p.1.1) (0,1)
  refine ⟨?_,?_⟩
  · exact (congrArg (fun q : Sphere => (show Model from nativeAxialVelocity q)) hP).trans
      (hD.trans hV).symm
  · rw [actualPrintedPolarPhase_is_actual]
    change (actualPolarPhase φ g p.1.2.2 p.2).snd
      (show Model from nativeAxialVelocity (sphereTurn g (bandMeridian (pendulumInclinationHeight φ)))) = p.2
    rw [← hV,actualPolarPhase_evaluates_printed_momenta]
    ring

theorem actualPrintedAzimuthMomentum_conserved {f : ℝ → PendulumPrintedPhaseCoordinates}
    {U : Set ℝ} (hU : IsOpen U) (hI : OrdConnected U)
    (hf : IsActualOriginalSphericalPendulumIntegralCurveOn (actualPrintedPolarPhase ∘ f) U)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) : (f t).2 = (f t₀).2 := by
  have h := actualAngularMomentum_conserved_on_Hamiltonian_curve hU hI hf ht₀ ht
  change nativeAngularMomentum (actualPrintedPolarPhase (f t)) =
    nativeAngularMomentum (actualPrintedPolarPhase (f t₀)) at h
  rwa [(actualPrintedPolarMomentum_azimuth_coordinate _).2,
    (actualPrintedPolarMomentum_azimuth_coordinate _).2] at h

#print axioms actualPendulumAxialGenerator_energy_zero
#print axioms actualPendulumCanonical_swap
#print axioms actualAngularMomentum_derivative_annihilates_Hamiltonian
#print axioms actualAngularMomentum_derivative_zero_on_Hamiltonian_curve
#print axioms actualAngularMomentum_conserved_on_Hamiltonian_curve
#print axioms actualPrintedPolarMomentum_azimuth_coordinate
#print axioms actualPrintedAzimuthMomentum_conserved
end CannasHarness.Smooth.Ch24HW18
