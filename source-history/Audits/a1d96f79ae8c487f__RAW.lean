import CannasHarness.Chapter19ActualHarmonicActionNonMinimum
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace Interval
open CannasHarness.Smooth.Ch19LeastAction

namespace CannasRawCh19LeastAction

abbrev V := EuclideanSpace ℝ (Fin 3)

private def literalAction (γ : ℝ → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1/2 : ℝ) * ‖derivWithin γ (Icc 0 1) t‖^2 - 6 * ‖γ t‖^2

private def axis : V := EuclideanSpace.single 0 1

private theorem axis_unit : ‖axis‖ = 1 := by simp [axis]

theorem literal_resting_newton_and_stationarity :
    (∀ t ∈ Ioo (0 : ℝ) 1,
      innerSL ℝ (derivWithin (fun s => derivWithin (fun _ : ℝ => (0 : V)) (Icc 0 1) s) (Icc 0 1) t) =
        -fderiv ℝ (fun x : V => 6 * ‖x‖^2) 0) ∧
    ∀ η : ℝ → V, HasDerivAt (fun ε : ℝ => literalAction (fun t => ε • η t)) 0 0 :=
  ⟨actual_resting_path_solves_newton,actual_resting_action_stationary⟩

theorem literal_actual_polynomial_action (ε : ℝ) :
    literalAction (fun t : ℝ => (ε * (t*(1-t))) • axis) = -(ε^2 / 30) :=
  actual_polynomial_competitor_action ε axis_unit

theorem literal_counterexample_arbitrarily_C1_close (r : ℝ) (hr : 0 < r) :
    ∃ γ : ℝ → V, ContDiff ℝ ∞ γ ∧ γ 0 = 0 ∧ γ 1 = 0 ∧
      literalAction γ < literalAction (fun _ : ℝ => (0 : V)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ < r ∧ ‖derivWithin γ (Icc 0 1) t‖ < r :=
  actual_resting_solution_not_even_C1_minimum axis_unit hr

#print axioms literal_resting_newton_and_stationarity
#print axioms literal_actual_polynomial_action
#print axioms literal_counterexample_arbitrarily_C1_close

end CannasRawCh19LeastAction
