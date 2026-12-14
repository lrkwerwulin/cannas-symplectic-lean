import CannasHarness.Chapter19ActualFreeRodGreatCircle

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped InnerProductSpace
namespace CannasHarness.RAW.Chapter19ActualFreeRodGreatCircle
open CannasHarness.Chapter19ActualTwoMassRigidRod
  CannasHarness.Chapter19ActualFreeRodReaction
  CannasHarness.Chapter19ActualFreeRodGreatCircle

theorem literal_stationary_axis_on_supplied_unit_window {q v : ℝ → Pair} {τ : ℝ → ℝ}
    (h : IsFreeAxialRodOn 2 3 5 (Ioo 0 1) q v τ)
    (hzero : axisVelocity (v (1/2)) = 0) :
    ∀ t ∈ Ioo (0:ℝ) 1, axisVelocity (v t) = 0 ∧
      axisVelocity (q t) = axisVelocity (q (1/2)) :=
  actual_zero_speed_axis_stationary h isOpen_Ioo isPreconnected_Ioo (by norm_num) hzero

theorem literal_axis_tangent_plane_rank_two :
    let d : Position := PiLp.single 2 (0:Fin 3) (5:ℝ)
    let u : Position := PiLp.single 2 (1:Fin 3) (3:ℝ)
    Module.finrank ℝ (initialAxisPlane d u) = 2 := by
  let d : Position := PiLp.single 2 (0:Fin 3) (5:ℝ)
  let u : Position := PiLp.single 2 (1:Fin 3) (3:ℝ)
  have hd : ‖d‖ = 5 := by simp [d]
  have hu : ‖u‖ = 3 := by simp [u]
  change Module.finrank ℝ (initialAxisPlane d u) = 2
  apply initialAxisPlane_finrank_two
  · apply norm_ne_zero_iff.mp
    norm_num [hd]
  · apply norm_ne_zero_iff.mp
    norm_num [hu]
  · rw [PiLp.inner_apply,Fin.sum_univ_three]
    have h₂₀ : (2:Fin 3) ≠ 0 := by decide
    norm_num [d,u,Real.inner_apply,PiLp.single_apply,h₂₀]

#print axioms literal_stationary_axis_on_supplied_unit_window
#print axioms literal_axis_tangent_plane_rank_two
end CannasHarness.RAW.Chapter19ActualFreeRodGreatCircle
