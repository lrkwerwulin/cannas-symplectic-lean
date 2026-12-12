import CannasHarness.Chapter24ActualHW18PrintedPolarHamiltonEquations

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Function Bundle
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18

namespace CannasHW18Exercise1OriginalGate

attribute [local instance] finrank_real_complex_fact'
local instance printedExerciseGateFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "IS" => 𝓡 2
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem printed_actual_native_spherical_coordinates (p : PendulumPrintedPhaseCoordinates) :
    let φ := p.1.2.1.val
    let θ := p.1.1
    0 < φ ∧ φ < Real.pi ∧
    (actualPrintedPolarPhase p).proj.val =
      WithLp.toLp 2 ![Real.sin φ*Real.cos θ,Real.sin φ*Real.sin θ,Real.cos φ] ∧
    IsLocalDiffeomorphAt JF IP ∞ actualPrintedPolarPhase p := by
  refine ⟨p.1.2.1.property.1,p.1.2.1.property.2,?_,actualPrintedPolarPhase_localDiffeomorph p⟩
  rw [actualPrintedPolarPhase_proj,actualPolarSphereBase_ambient]

theorem native_round_metric_and_induced_cotangent_components (p : PendulumPrintedPhaseCoordinates)
    (u v : ℝ × ℝ) :
    let φ := p.1.2.1
    let θ := p.1.1
    let q := (actualPrintedPolarPhase p).proj
    let D := mfderiv JP IS (fun y : PendulumPrintedAngles => actualPolarSphereBase y.1 y.2) (φ,θ)
    ⟪sphereInclusionDerivative q (D u),sphereInclusionDerivative q (D v)⟫_ℝ =
      u.1*v.1+Real.sin φ.val^2*u.2*v.2 ∧
    (actualPrintedPolarPhase p).snd (D v) = p.1.2.2*v.1+p.2*v.2 := by
  dsimp only
  rw [actualPolarSphereBase_mfderiv,actualPolarSphereBase_mfderiv]
  constructor
  · rw [actualPrintedPolarPhase_proj]
    exact nativePolarRoundMetric _ _ _ _
  · rw [actualPrintedPolarPhase_is_actual]
    exact actualPolarPhase_evaluates_printed_momenta _ _ _ _ _

theorem printed_H_is_actual_unit_mechanics (p : PendulumPrintedPhaseCoordinates) :
    let φ := p.1.2.1
    let η := p.1.2.2
    let ξ := p.2
    let g := Circle.exp p.1.1
    let v : ℝ × ℝ := (η,ξ/(Real.sin φ.val)^2)
    actualSphericalPendulumEnergy (actualPrintedPolarPhase p) =
      (η^2+ξ^2/(Real.sin φ.val)^2)/2+Real.cos φ.val ∧
    actualPolarMechanicalLegendre φ g v = actualPrintedPolarPhase p ∧
    actualSphericalPendulumEnergy (actualPrintedPolarPhase p) =
      (actualPrintedPolarPhase p).snd (actualPolarVelocity φ g v)-
        actualPolarMechanicalLagrangian φ g v :=
  actualPrintedPolarPhase_energy_and_Legendre p

theorem polar_pullback_is_original_canonical_and_dynamics (p : PendulumPrintedPhaseCoordinates)
    (v w : PendulumVaryingModel) :
    let F := actualPrintedPolarPhase
    let D := mfderiv JF IP F p
    Form.eval₂ nativeSphericalPendulumCanonical (F p) (D v) (D w) =
      v.1.1*w.2-w.1.1*v.2+v.1.2.1*w.1.2.2-w.1.2.1*v.1.2.2 ∧
    (IsActualSphericalPendulumHamiltonianVector (F p) (D v) ↔
      v = ((p.2/(Real.sin p.1.2.1.val)^2,
        (p.1.2.2,Real.sin p.1.2.1.val+p.2^2*Real.cos p.1.2.1.val/(Real.sin p.1.2.1.val)^3)),0)) := by
  refine ⟨?_,actualPrintedPolarPhase_HamiltonianVector p v⟩
  rw [actualPrintedPolarPhase_canonical]
  ring

theorem exact_printed_slit_phase_chart_injective :
    InjOn actualPrintedPolarPhase {p | p.1.1 ∈ Ioo 0 (2*Real.pi)} :=
  actualPrintedPolarPhase_slit_injective

#print axioms printed_actual_native_spherical_coordinates
#print axioms native_round_metric_and_induced_cotangent_components
#print axioms printed_H_is_actual_unit_mechanics
#print axioms polar_pullback_is_original_canonical_and_dynamics
#print axioms exact_printed_slit_phase_chart_injective
end CannasHW18Exercise1OriginalGate
