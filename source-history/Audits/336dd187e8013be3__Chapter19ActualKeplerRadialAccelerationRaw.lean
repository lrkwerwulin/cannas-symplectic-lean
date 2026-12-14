import CannasHarness.Chapter19ActualKeplerRadialAcceleration

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.RAW.Chapter19ActualKeplerRadialAcceleration
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum
  CannasHarness.Chapter19ActualKeplerRadialEnergy
  CannasHarness.Chapter19ActualKeplerRadialAcceleration

/-- Literal zero-speed state with m=2, κ=-1, q=2e₁ and p=3e₂:
the signed radial acceleration is +1, not undefined. -/
theorem literal_turning_acceleration_mass_two :
    let q : Position := PiLp.single 2 (0:Fin 3) (2:ℝ)
    let p : Position := PiLp.single 2 (1:Fin 3) (3:ℝ)
    radialSpeed 2 q p = 0 ∧ radialAcceleration 2 (-1) (angularMomentum q p) ‖q‖ = 1 := by
  let q : Position := PiLp.single 2 (0:Fin 3) (2:ℝ)
  let p : Position := PiLp.single 2 (1:Fin 3) (3:ℝ)
  have hNq : ‖q‖ = ‖(2:ℝ)‖ := PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (0:Fin 3) 2
  have hNp : ‖p‖ = ‖(3:ℝ)‖ := PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (1:Fin 3) 3
  have hq : ‖q‖ = 2 := by simpa using hNq
  have hp : ‖p‖ = 3 := by simpa using hNp
  have hD : ⟪q,p⟫_ℝ = 0 := by
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    have h₂₀ : (2:Fin 3) ≠ 0 := by decide
    norm_num [q,p,Real.inner_apply,PiLp.single_apply,h₂₀]
  constructor
  · change radialSpeed 2 q p = 0
    rw [radialSpeed,hD,zero_div]
  · change radialAcceleration 2 (-1) (angularMomentum q p) ‖q‖ = 1
    rw [radialAcceleration,angularMomentum_norm_sq,hq,hp,hD]
    norm_num

#print axioms literal_turning_acceleration_mass_two
end CannasHarness.RAW.Chapter19ActualKeplerRadialAcceleration
