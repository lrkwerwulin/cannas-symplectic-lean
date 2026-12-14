import CannasHarness.Chapter25ActualTorusAngularPeriods

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.RAW.Chapter25ActualTorusAngularPeriods
open CannasHarness.Chapter25ActualTorusWindingGauge
open CannasHarness.Chapter25ActualTorusGlobalAngularForm
open CannasHarness.Chapter25ActualTorusAngularPeriods

private theorem pos : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos

/-- A genuine one-turn radian vertical orbit; no artificial unit period. -/
theorem radian_actual_vertical (a : CoverTotal) (nodes tags : ℕ → ℝ) (N : ℕ)
    (h0 : nodes 0 = 0) (hN : nodes N = 2*Real.pi) :
    angularTaggedSum (nativeCurveRate (2*Real.pi) pos (fiberAngularForm (2*Real.pi) pos)
      (fun s : ℝ ↦ ((s : AddCircle (2*Real.pi))+(totalClass (2*Real.pi) a).1,
        (totalClass (2*Real.pi) a).2))) nodes tags N = 2*Real.pi :=
  angularForm_actual_vertical_period (2*Real.pi) pos a nodes tags N h0 hN

theorem radian_actual_winding_signed_periods (a : CoverTotal)
    (nodes tags : ℕ → ℝ) (N : ℕ) (h0 : nodes 0 = 0) (hN : nodes N = 2*Real.pi) :
    angularTaggedSum (nativeCurveRate (2*Real.pi) pos
      (inverseWindingGlobalPullback (2*Real.pi) pos 1 (-2))
      (nativeStraightRun (2*Real.pi) a (0,1,0))) nodes tags N = -2*Real.pi ∧
    angularTaggedSum (nativeCurveRate (2*Real.pi) pos
      (inverseWindingGlobalPullback (2*Real.pi) pos 1 (-2))
      (nativeStraightRun (2*Real.pi) a (0,0,1))) nodes tags N = 4*Real.pi := by
  constructor
  · convert inverseWinding_form_period_on_constant_fiber_run (2*Real.pi) pos 1 (-2) 1 0 a
      nodes tags N h0 hN using 1
    all_goals norm_num
  · convert inverseWinding_form_period_on_constant_fiber_run (2*Real.pi) pos 1 (-2) 0 1 a
      nodes tags N h0 hN using 1
    all_goals norm_num
    ring

theorem radian_actual_horizontal_winding (a : CoverTotal) :
    (∀ s, nativeCurveRate (2*Real.pi) pos (inverseWindingGlobalPullback (2*Real.pi) pos 1 (-2))
      (liftedWinding (2*Real.pi) 1 (-2) a 0 1) s = 0) ∧
      liftedWinding (2*Real.pi) 1 (-2) a 0 1 (2*Real.pi) =
        liftedWinding (2*Real.pi) 1 (-2) a 0 1 0 :=
  liftedWinding_horizontal_and_closed (2*Real.pi) pos 1 (-2) a 0 1

#print axioms radian_actual_vertical
#print axioms radian_actual_winding_signed_periods
#print axioms radian_actual_horizontal_winding
end CannasHarness.RAW.Chapter25ActualTorusAngularPeriods
