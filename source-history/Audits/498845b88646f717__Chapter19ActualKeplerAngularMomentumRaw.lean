import CannasHarness.Chapter19ActualKeplerAngularMomentum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.RAW.Chapter19ActualKeplerAngularMomentum
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum

/-- Ordered native unit rays e₁ and 2e₂ give the positive third
angular coordinate, and the actual perpendicular plane has dimension two. -/
theorem literal_orientation_and_orbit_plane :
    let q : Position := PiLp.single 2 (0:Fin 3) (1:ℝ)
    let p : Position := PiLp.single 2 (1:Fin 3) (2:ℝ)
    angularMomentum q p 2 = 2 ∧
      Module.finrank ℝ (orbitPlane (angularMomentum q p)) = 2 := by
  let q : Position := PiLp.single 2 (0:Fin 3) (1:ℝ)
  let p : Position := PiLp.single 2 (1:Fin 3) (2:ℝ)
  have hl : angularMomentum q p 2 = 2 := by
    rw [angularMomentum_third]
    norm_num [q,p,PiLp.single_apply]
  refine ⟨hl,orbitPlane_finrank_two ?_⟩
  intro h
  rw [h] at hl
  norm_num at hl

#print axioms literal_orientation_and_orbit_plane
end CannasHarness.RAW.Chapter19ActualKeplerAngularMomentum
