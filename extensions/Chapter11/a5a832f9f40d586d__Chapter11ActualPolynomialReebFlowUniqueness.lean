import CannasHarness.Chapter11ActualPolynomialReebFlowAction

/-! A real rotating frame has derivative zero along any full-time
integral curve of the exact normalized Reeb field. Its constant value
and the already verified true height drift give uniqueness. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates

theorem actual_twist_reeb_flow_integral_curves_encode_const_clock
    (f : ℝ → X) (hf : ActualTwistAmbientReebIntegralCurve f) (t : ℝ) :
    HasDerivAt (fun y => actualTwistReebEncode (f y))
      (actualTwistReebComplexClock (f 0) * actualTwistReebEncode (f t)) t := by
  have h := actualTwistReebEncode.hasFDerivAt.comp_hasDerivAt t (hf t)
  refine h.congr_deriv ?_
  rw [actual_twist_reeb_clock_encodes_true_angular_velocity]
  have hRad := actual_twist_reeb_integral_curve_radius_sq_conserved f hf t
  unfold actualTwistReebComplexClock actualTwistReebOmega twistAmbientReebDenominator
  rw [hRad]

theorem actual_twist_reeb_flow_rotating_frame_is_constant
    (f : ℝ → X) (hf : ActualTwistAmbientReebIntegralCurve f) (t : ℝ) :
    Complex.exp ((t : ℂ) * (-actualTwistReebComplexClock (f 0))) *
      actualTwistReebEncode (f t) = actualTwistReebEncode (f 0) := by
  let c := actualTwistReebComplexClock (f 0)
  let g := fun y : ℝ => Complex.exp ((y : ℂ) * (-c)) * actualTwistReebEncode (f y)
  have hD (y : ℝ) : HasDerivAt g 0 y := by
    have h := (actual_twist_real_clock_complex_exp_hasDerivAt (-c) y).mul
      (actual_twist_reeb_flow_integral_curves_encode_const_clock f hf y)
    refine h.congr_deriv ?_
    change (Complex.exp ((y : ℂ) * (-c)) * (-c)) * actualTwistReebEncode (f y) +
      Complex.exp ((y : ℂ) * (-c)) * (c * actualTwistReebEncode (f y)) = 0
    ring
  have h := is_const_of_deriv_eq_zero (fun y => (hD y).differentiableAt)
    (fun y => (hD y).deriv) t 0
  change Complex.exp ((t : ℂ) * (-c)) * actualTwistReebEncode (f t) =
    Complex.exp ((0 : ℂ) * (-c)) * actualTwistReebEncode (f 0) at h
  simpa only [zero_mul,Complex.exp_zero,one_mul] using h

theorem actual_twist_reeb_flow_all_actual_integral_curves_are_formula
    (f : ℝ → X) (hf : ActualTwistAmbientReebIntegralCurve f) (t : ℝ) :
    f t = actualTwistReebFlow t (f 0) := by
  apply actual_twist_reeb_observations_separate_points
  · rw [actual_twist_reeb_flow_horizontal_phase]
    let c := actualTwistReebComplexClock (f 0)
    have hF := actual_twist_reeb_flow_rotating_frame_is_constant f hf t
    change Complex.exp ((t : ℂ) * (-c)) * actualTwistReebEncode (f t) =
      actualTwistReebEncode (f 0) at hF
    rw [← hF]
    change actualTwistReebEncode (f t) =
      Complex.exp ((t : ℂ) * c) *
        (Complex.exp ((t : ℂ) * (-c)) * actualTwistReebEncode (f t))
    rw [← mul_assoc,← Complex.exp_add,show (t : ℂ) * c + (t : ℂ) * (-c) = 0 by ring,
      Complex.exp_zero,one_mul]
  · rw [actual_twist_reeb_flow_vertical_drift,
      actual_twist_reeb_integral_curve_has_true_vertical_drift f hf t]
    unfold actualTwistReebLiftRate
    ring

theorem actual_twist_reeb_flow_unique_complete_integral_curve (p : X) :
    ∃! f : ℝ → X, f 0 = p ∧ ActualTwistAmbientReebIntegralCurve f := by
  refine ⟨fun t => actualTwistReebFlow t p,⟨actual_twist_reeb_flow_zero_time p,
    actual_twist_reeb_flow_each_base_has_complete_integral_curve p⟩,?_⟩
  rintro f ⟨h0,hf⟩
  funext t
  rw [actual_twist_reeb_flow_all_actual_integral_curves_are_formula f hf t,h0]

#print axioms actual_twist_reeb_flow_integral_curves_encode_const_clock
#print axioms actual_twist_reeb_flow_rotating_frame_is_constant
#print axioms actual_twist_reeb_flow_all_actual_integral_curves_are_formula
#print axioms actual_twist_reeb_flow_unique_complete_integral_curve

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
