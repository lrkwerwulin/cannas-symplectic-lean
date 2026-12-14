import CannasHarness.Chapter19ActualKeplerCircularPhase

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
namespace CannasHarness.RAW.Chapter19ActualKeplerCircularPhase
open CannasHarness.Chapter19ActualInverseSquarePotential
  CannasHarness.Chapter19ActualKeplerAngularMomentum
  CannasHarness.Chapter19ActualKeplerTurningExtrema
  CannasHarness.Chapter19ActualKeplerCircularPhase

/-- If a supplied balanced path of mass one, coefficient -8 and
radius two contains both times, a positive quarter-time shift sends
position to its original momentum and momentum to minus position. -/
theorem literal_positive_quarter_turn_of_supplied_path {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn 1 (-8) s q p) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (hbal : ‖q t₀‖ = circularBalanceRadius 1 (-8) (angularMomentum (q t₀) (p t₀)))
    (hz : deriv (fun u ↦ ‖q u‖) t₀ = 0)
    (hR : circularBalanceRadius 1 (-8) (angularMomentum (q t₀) (p t₀)) = 2)
    (hθ : t-t₀ = Real.pi/2) :
    q t = p t₀ ∧ p t = -q t₀ := by
  have hF : rotationFrequency 1 (-8) 2 = 1 := by norm_num [rotationFrequency]
  have hh := actual_balanced_circle_phase h (by norm_num) hs hc ht ht₀ hL hbal hz
  dsimp at hh
  rw [hR,hF,hθ] at hh
  simpa [Real.sin_pi_div_two,Real.cos_pi_div_two] using hh

#print axioms literal_positive_quarter_turn_of_supplied_path
end CannasHarness.RAW.Chapter19ActualKeplerCircularPhase
