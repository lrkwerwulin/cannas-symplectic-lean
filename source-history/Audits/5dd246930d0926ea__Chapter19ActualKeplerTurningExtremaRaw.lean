import CannasHarness.Chapter19ActualKeplerTurningExtrema

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.RAW.Chapter19ActualKeplerTurningExtrema
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerRadialAcceleration
  CannasHarness.Chapter19ActualKeplerTurningExtrema

/-- Literal attractive normalization m=2, κ=-1 and L=6e₃ has balance
radius 18; the actual signed acceleration on either side is opposite.
This checks a scalar cutoff, not existence of a circular orbit. -/
theorem literal_balance_radius_eighteen :
    let L : Position := PiLp.single 2 (2:Fin 3) (6:ℝ)
    circularBalanceRadius 2 (-1) L = 18 ∧
      radialAcceleration 2 (-1) L 18 = 0 ∧
      0 < radialAcceleration 2 (-1) L 2 ∧
      radialAcceleration 2 (-1) L 20 < 0 := by
  let L : Position := PiLp.single 2 (2:Fin 3) (6:ℝ)
  have hN : ‖L‖ = ‖(6:ℝ)‖ := PiLp.norm_single (2:ENNReal) (fun _ : Fin 3 ↦ ℝ) (2:Fin 3) 6
  have hL : ‖L‖ = 6 := by simpa using hN
  have hb : circularBalanceRadius 2 (-1) L = 18 := by
    rw [circularBalanceRadius,hL]
    norm_num
  refine ⟨hb,?_,?_,?_⟩
  · exact (radial_sign_cut (by norm_num) (by norm_num) (by norm_num) L).2.1.mpr hb.symm
  · apply (radial_sign_cut (by norm_num) (by norm_num) (by norm_num) L).1.mpr
    norm_num [hb]
  · apply (radial_sign_cut (by norm_num) (by norm_num) (by norm_num) L).2.2.mpr
    norm_num [hb]

#print axioms literal_balance_radius_eighteen
end CannasHarness.RAW.Chapter19ActualKeplerTurningExtrema
