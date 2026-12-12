import CannasHarness.Chapter24ActualHW18MeridianOrbit

set_option autoImplicit false
set_option warningAsError true
open CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OrbitRaw

theorem raw_uses_actual_lifted_circle_orbits (j : ℝ) (p q : MomentumLevel j) :
    pendulumOrbitProjection p = pendulumOrbitProjection q ↔
      ∃ g : Circle, (actualMomentumLevelCircleAction j).smul g q = p := by
  change Quotient.mk (actualPendulumOrbitSetoid j) p =
    Quotient.mk (actualPendulumOrbitSetoid j) q ↔ _
  constructor
  · intro h
    exact @Quotient.exact (MomentumLevel j) (actualPendulumOrbitSetoid j) p q h
  · intro h
    exact @Quotient.sound (MomentumLevel j) (actualPendulumOrbitSetoid j) p q h

theorem raw_topological_orbit_meridian (j : ℝ) (hj : j ≠ 0) :
    ∃ e : ActualPendulumOrbit j ≃ₜ ActualMeridianSlice hj, ∀ p : MomentumLevel j,
      e (pendulumOrbitProjection p) = normalizePendulumLevel hj p ∧
      (e (pendulumOrbitProjection p)).val =
        (actualMomentumLevelCircleAction j).smul (pendulumLevelAzimuth hj p)⁻¹ p := by
  refine ⟨actualPendulumOrbitMeridian hj,?_⟩
  intro p
  exact ⟨actualPendulumOrbitMeridian_mk hj p,rfl⟩

#print axioms raw_uses_actual_lifted_circle_orbits
#print axioms raw_topological_orbit_meridian
end CannasHarness.Smooth.Ch24HW18.OrbitRaw
