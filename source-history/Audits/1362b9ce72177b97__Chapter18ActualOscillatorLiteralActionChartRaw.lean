import CannasHarness.Chapter18ActualOscillatorLiteralActionChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.RAW.Chapter18ActualOscillatorLiteralActionChart
open CannasHarness.Chapter18ActualOscillatorFlow
  CannasHarness.Chapter18ActualOscillatorEnergyOrbit
  CannasHarness.Chapter18ActualOscillatorActionAngle
  CannasHarness.Chapter18ActualOscillatorLiteralActionChart

/-- The literal chart of unit physical parameters genuinely replaces its
unit radius by action one-half at the original phase state. -/
theorem literal_unit_center_action_is_half :
    let a : Phase := (0,1)
    oscillatorLiteralActionChart (m := 1) (k := 1) (by norm_num) (by norm_num) a
      (by norm_num [a]) (polarPhase 1 1 a) = (0,1/2) := by
  let a : Phase := (0,1)
  have h : (0:ℝ) < 1 := by norm_num
  have ha : 0 < a.2 := h
  let p := oscillatorPolarWindow h h a ha
  have hl : p.symm (polarPhase 1 1 a) = a :=
    p.left_inv (oscillatorPolarWindow_source_center h h a ha)
  change toLiteralAction 1 1 (p.symm (polarPhase 1 1 a)) = _
  rw [hl]
  unfold toLiteralAction
  rw [actualPolarAction_eq h h]
  norm_num [a, springScale]

#print axioms literal_unit_center_action_is_half
end CannasHarness.RAW.Chapter18ActualOscillatorLiteralActionChart
