import CannasHarness.Chapter24ActualHW18SphericalPendulumNoether

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHW18Exercise3OriginalGate

local instance nativeNoetherRAWFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

theorem native_rotations_are_symmetries_of_actual_spherical_pendulum (g : Circle) :
    (∀ p : Phase, actualSphericalPendulumEnergy (cotangentTurn g p) = actualSphericalPendulumEnergy p) ∧
    Form.pullback (E := PendulumPhaseModel) (F := PendulumPhaseModel)
      (cotangentTurn g) nativeSphericalPendulumLiouville = nativeSphericalPendulumLiouville ∧
    Form.pullback (E := PendulumPhaseModel) (F := PendulumPhaseModel)
      (cotangentTurn g) nativeSphericalPendulumCanonical = nativeSphericalPendulumCanonical :=
  ⟨actualSphericalPendulumEnergy_turn g,actualCotangentTurn_pullback_liouville g,
    actualCotangentTurn_pullback_canonical g⟩

theorem literal_printed_azimuth_momentum (p : PendulumPrintedPhaseCoordinates) :
    let x : PendulumPrintedAngles := (p.1.2.1,p.1.1)
    let DX := mfderiv JP IS (fun y : PendulumPrintedAngles => actualPolarSphereBase y.1 y.2) x
    (show Model from nativeAxialVelocity (actualPrintedPolarPhase p).proj) = DX (0,1) ∧
      nativeAngularMomentum (actualPrintedPolarPhase p) = p.2 :=
  actualPrintedPolarMomentum_azimuth_coordinate p

theorem original_coordinate_free_momentum_including_poles (p : Phase) :
    nativeAngularMomentum p =
      p.snd (mfderiv JR IS (fun t : ℝ => sphereTurn (Circle.exp t) p.proj) 0 (1 : ℝ)) ∧
    ((p.proj = northPole ∨ p.proj = southPole) → nativeAngularMomentum p = 0) := by
  refine ⟨rfl,?_⟩
  intro h
  apply nativeAngularMomentum_eq_zero_on_axis
  exact (axial_is_north_or_south p.proj).2 h

theorem signed_original_axial_generator_equation_all_fibers (p : Phase) (u : PendulumPhaseModel) :
    Form.eval₂ nativeSphericalPendulumCanonical p
      (mfderiv JR IP (fun t : ℝ => cotangentTurn (Circle.exp t) p) 0 (1 : ℝ)) u =
      mfderiv IP JR nativeAngularMomentum p u :=
  by
    change Form.eval₂ nativeSphericalPendulumCanonical p (mfderiv JR IP (actualPendulumAxialOrbit p) 0 (1 : ℝ)) u = _
    rw [← actualPendulumAxialTimeTangent_eq_orbit_derivative]
    exact actualPendulumAxialGenerator_signed_momentum p u

theorem native_momentum_first_integral_all_phase_and_printed (U : Set ℝ) (hU : IsOpen U)
    (hI : OrdConnected U) (t₀ t : ℝ) (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    (∀ f : ℝ → Phase, IsActualOriginalSphericalPendulumIntegralCurveOn f U →
      nativeAngularMomentum (f t) = nativeAngularMomentum (f t₀)) ∧
    (∀ f : ℝ → PendulumPrintedPhaseCoordinates,
      IsActualOriginalSphericalPendulumIntegralCurveOn (actualPrintedPolarPhase ∘ f) U →
      (f t).2 = (f t₀).2) :=
  ⟨fun _ h => actualAngularMomentum_conserved_on_Hamiltonian_curve hU hI h ht₀ ht,
    fun _ h => actualPrintedAzimuthMomentum_conserved hU hI h ht₀ ht⟩

#print axioms native_rotations_are_symmetries_of_actual_spherical_pendulum
#print axioms literal_printed_azimuth_momentum
#print axioms original_coordinate_free_momentum_including_poles
#print axioms signed_original_axial_generator_equation_all_fibers
#print axioms native_momentum_first_integral_all_phase_and_printed
end CannasHW18Exercise3OriginalGate
