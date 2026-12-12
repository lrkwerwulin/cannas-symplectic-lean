import CannasHarness.Chapter24ActualHW18PolarNativeMetric

/-! The covector induced by the actual spherical coordinate
differential, and the real normalized mechanical Legendre transform.
The original native round energy is its Hamiltonian, not a new
coordinate-only Hamiltonian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance polarMechanicalFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

def actualPolarPhase (φ : PendulumInclinationDomain) (g : Circle) (η ξ : ℝ) : Phase :=
  cotangentTurn g (meridianCotangentPoint (pendulumInclinationHeight φ) ξ (-η / Real.sin φ.val))

theorem actualPolarPhase_proj (φ : PendulumInclinationDomain) (g : Circle) (η ξ : ℝ) :
    (actualPolarPhase φ g η ξ).proj = sphereTurn g (bandMeridian (pendulumInclinationHeight φ)) := rfl

theorem actualPolarPhase_evaluates_printed_momenta (φ : PendulumInclinationDomain) (g : Circle)
    (η ξ : ℝ) (v : ℝ × ℝ) :
    (actualPolarPhase φ g η ξ).snd (actualPolarVelocity φ g v) = η*v.1+ξ*v.2 := by
  let z := pendulumInclinationHeight φ
  let k := -η / Real.sin φ.val
  have hs := (pendulumInclination_sin_pos φ).ne'
  change (cotangentTurn g (meridianCotangentPoint z ξ k)).snd
    (sphereTurnDerivative g (meridianCotangentPoint z ξ k).proj (actualMeridianPolarVelocity φ v)) =
      η*v.1+ξ*v.2
  rw [cotangentTurn_evaluates_actual_pushforward]
  change (ξ/axialRadius z.val)*(meridianFibreCoordinates z (actualMeridianPolarVelocity φ v)).1 +
    k*(meridianFibreCoordinates z (actualMeridianPolarVelocity φ v)).2 = _
  rw [meridianPolarVelocity_components]
  have hR : axialRadius z.val = Real.sin φ.val := pendulumInclination_radius φ
  rw [hR]
  dsimp only [k]
  field_simp [hs]
  ring

def sphericalPrintedHamiltonian (φ η ξ : ℝ) : ℝ :=
  (η^2+ξ^2/(Real.sin φ)^2)/2+Real.cos φ

theorem actualPolarPhase_printed_energy (φ : PendulumInclinationDomain) (g : Circle) (η ξ : ℝ) :
    actualSphericalPendulumEnergy (actualPolarPhase φ g η ξ) =
      sphericalPrintedHamiltonian φ.val η ξ := by
  unfold actualPolarPhase
  rw [actualSphericalPendulumEnergy_turn,actualSphericalPendulumEnergy_meridian]
  unfold sphericalReducedHeightEnergy sphericalPrintedHamiltonian
  rw [pendulumInclination_radicand]
  change (Real.sin φ.val ^ 2 * (-η / Real.sin φ.val)^2 + ξ^2/Real.sin φ.val^2)/2 + Real.cos φ.val =
    (η^2+ξ^2/(Real.sin φ.val)^2)/2+Real.cos φ.val
  field_simp [(pendulumInclination_sin_pos φ).ne']

def actualPolarMechanicalLagrangian (φ : PendulumInclinationDomain) (g : Circle) (v : ℝ × ℝ) : ℝ :=
  let q := sphereTurn g (bandMeridian (pendulumInclinationHeight φ))
  ‖sphereInclusionDerivative q (actualPolarVelocity φ g v)‖^2/2 - axialHeight q

theorem actualPolarMechanicalLagrangian_formula (φ : PendulumInclinationDomain) (g : Circle)
    (v : ℝ × ℝ) :
    actualPolarMechanicalLagrangian φ g v =
      (v.1^2+Real.sin φ.val^2*v.2^2)/2-Real.cos φ.val := by
  unfold actualPolarMechanicalLagrangian
  dsimp only
  rw [← real_inner_self_eq_norm_sq,nativePolarRoundMetric]
  change (v.1*v.1+Real.sin φ.val^2*v.2*v.2)/2-Real.cos φ.val = _
  ring

def actualPolarMechanicalLegendre (φ : PendulumInclinationDomain) (g : Circle) (v : ℝ × ℝ) : Phase :=
  actualPolarPhase φ g v.1 (Real.sin φ.val^2*v.2)

theorem actualPolarMechanicalLegendre_is_round_dual (φ : PendulumInclinationDomain) (g : Circle)
    (v : ℝ × ℝ) :
    IsNativeRoundCovectorDual (actualPolarMechanicalLegendre φ g v) (actualPolarVelocity φ g v) := by
  intro w
  obtain ⟨u,rfl⟩ := actualPolarVelocity_surjective φ g w
  let q := sphereTurn g (bandMeridian (pendulumInclinationHeight φ))
  change (actualPolarPhase φ g v.1 (Real.sin φ.val^2*v.2)).snd (actualPolarVelocity φ g u) =
    ⟪sphereInclusionDerivative q (actualPolarVelocity φ g v),
      sphereInclusionDerivative q (actualPolarVelocity φ g u)⟫_ℝ
  rw [actualPolarPhase_evaluates_printed_momenta]
  exact (nativePolarRoundMetric φ g v u).symm

theorem actualPolarMechanicalLegendre_tangent_recovered (φ : PendulumInclinationDomain) (g : Circle)
    (v : ℝ × ℝ) :
    nativeRoundMetricDual (actualPolarMechanicalLegendre φ g v) = actualPolarVelocity φ g v :=
  nativeRoundCovectorDual_unique _ _ _ (nativeRoundMetricDual_spec _)
    (actualPolarMechanicalLegendre_is_round_dual φ g v)

theorem actualPolarMechanicalLegendre_surjects_momenta (φ : PendulumInclinationDomain) (g : Circle) (η ξ : ℝ) :
    actualPolarMechanicalLegendre φ g (η,ξ/(Real.sin φ.val)^2) = actualPolarPhase φ g η ξ := by
  change actualPolarPhase φ g η (Real.sin φ.val^2*(ξ/Real.sin φ.val^2)) =
    actualPolarPhase φ g η ξ
  rw [mul_comm,div_mul_cancel₀ _ (pow_ne_zero _ (pendulumInclination_sin_pos φ).ne')]

theorem actualPolarMechanicalLegendre_energy_identity (φ : PendulumInclinationDomain) (g : Circle) (η ξ : ℝ) :
    let v : ℝ × ℝ := (η,ξ/(Real.sin φ.val)^2)
    actualPolarMechanicalLegendre φ g v = actualPolarPhase φ g η ξ ∧
    actualSphericalPendulumEnergy (actualPolarPhase φ g η ξ) =
      (actualPolarPhase φ g η ξ).snd (actualPolarVelocity φ g v) - actualPolarMechanicalLagrangian φ g v := by
  refine ⟨actualPolarMechanicalLegendre_surjects_momenta φ g η ξ,?_⟩
  rw [actualPolarPhase_printed_energy,actualPolarPhase_evaluates_printed_momenta,
    actualPolarMechanicalLagrangian_formula]
  unfold sphericalPrintedHamiltonian
  change (η^2+ξ^2/(Real.sin φ.val)^2)/2+Real.cos φ.val =
    η*η+ξ*(ξ/Real.sin φ.val^2)-
      ((η^2+Real.sin φ.val^2*(ξ/Real.sin φ.val^2)^2)/2-Real.cos φ.val)
  field_simp [(pendulumInclination_sin_pos φ).ne']
  ring

#print axioms actualPolarPhase_evaluates_printed_momenta
#print axioms actualPolarPhase_printed_energy
#print axioms actualPolarMechanicalLagrangian_formula
#print axioms actualPolarMechanicalLegendre_is_round_dual
#print axioms actualPolarMechanicalLegendre_tangent_recovered
#print axioms actualPolarMechanicalLegendre_energy_identity
end CannasHarness.Smooth.Ch24HW18
