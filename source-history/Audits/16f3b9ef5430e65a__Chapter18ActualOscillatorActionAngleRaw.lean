import CannasHarness.Chapter18ActualOscillatorActionAngle

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.RAW.Chapter18ActualOscillatorActionAngle

open CannasHarness.Chapter18ActualOscillatorFlow
  CannasHarness.Chapter18ActualOscillatorEnergyOrbit
  CannasHarness.Chapter18ActualOscillatorActionAngle

/-- The actual theta/radius coordinate vectors at zero angle and unit
radius give +1 after pullback, fixing the orientation of dθ∧dI. -/
theorem literal_positive_unit_radius_action_angle_sign :
    canonicalPair
      ((fderiv ℝ (polarPhase 1 1) ((0,1):Phase)) (1,0))
      ((fderiv ℝ (polarPhase 1 1) ((0,1):Phase)) (0,1)) = 1 := by
  rw [signed_native_pullback_dtheta_dAction (m := 1) (k := 1) (by norm_num) (by norm_num),
    (actualPolarAction_hasFDerivAt (m := 1) (k := 1) (by norm_num) (by norm_num) ((0,1):Phase)).fderiv]
  norm_num [springScale,smul_eq_mul]

#print axioms literal_positive_unit_radius_action_angle_sign
end CannasHarness.RAW.Chapter18ActualOscillatorActionAngle
