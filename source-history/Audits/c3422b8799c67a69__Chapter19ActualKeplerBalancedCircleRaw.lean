import CannasHarness.Chapter19ActualKeplerBalancedCircle

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.RAW.Chapter19ActualKeplerBalancedCircle
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerRadialEnergy
  CannasHarness.Chapter19ActualKeplerTurningExtrema
  CannasHarness.Chapter19ActualKeplerBalancedCircle

/-- Literal signed well minimum for m=2, κ=-1, L=6e₃:
among positive radii, effective energy -1/36 occurs exactly at 18. -/
theorem literal_sharp_floor_equality :
    let L : Position := PiLp.single 2 (2:Fin 3) (6:ℝ)
    ∀ r : ℝ, 0 < r → (effectivePotential 2 (-1) L r = -1/36 ↔ r = 18) := by
  let L : Position := PiLp.single 2 (2:Fin 3) (6:ℝ)
  have hN : ‖L‖ = ‖(6:ℝ)‖ := PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (2:Fin 3) 6
  have hL : ‖L‖ = 6 := by simpa using hN
  have hL0 : L ≠ 0 := by
    apply norm_ne_zero_iff.mp
    norm_num [hL]
  have hb : circularBalanceRadius 2 (-1) L = 18 := by
    rw [circularBalanceRadius,hL]
    norm_num
  have hFloor : effectivePotentialFloor 2 (-1) L = -1/36 := by
    rw [effectivePotentialFloor,hL]
    norm_num
  change ∀ r : ℝ, 0 < r → (effectivePotential 2 (-1) L r = -1/36 ↔ r = 18)
  intro r hr
  rw [← hFloor,effectivePotential_floor_equality_iff (by norm_num) hr (-1) hL0,hb]

#print axioms literal_sharp_floor_equality
end CannasHarness.RAW.Chapter19ActualKeplerBalancedCircle
