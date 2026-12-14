import CannasHarness.Chapter19ActualFreeRodReaction

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
namespace CannasHarness.RAW.Chapter19ActualFreeRodReaction
open CannasHarness.Chapter19ActualTwoMassRigidRod
  CannasHarness.Chapter19ActualFreeRodReaction

/-- In a supplied length-five free rod with masses two and three, at
relative speed five the true multiplier is 6/5 and the actual relative
acceleration is minus its current rod vector. No path is constructed. -/
theorem literal_free_rod_reaction {s : Set ℝ} {q v : ℝ → Pair} {τ : ℝ → ℝ}
    (h : IsFreeAxialRodOn 2 3 5 s q v τ) (hs : IsOpen s) {t : ℝ} (ht : t ∈ s)
    (hv : ‖axisVelocity (v t)‖ = 5) :
    τ t = 6/5 ∧ HasDerivAt (fun u ↦ deriv (fun w ↦ axisVelocity (q w)) u)
      (-axisVelocity (q t)) t := by
  have hτ := actual_axial_reaction_multiplier h hs ht
  have hd := actual_axis_spherical_geodesic_equation h hs ht
  refine ⟨?_,by simpa [hv] using hd⟩
  norm_num [hv,reducedMass] at hτ
  exact hτ

#print axioms literal_free_rod_reaction
end CannasHarness.RAW.Chapter19ActualFreeRodReaction
