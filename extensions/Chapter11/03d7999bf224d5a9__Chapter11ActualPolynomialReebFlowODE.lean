import CannasHarness.Chapter11ActualPolynomialReebFlowFormula

/-! The genuine derivative of the formula equals the verified ambient
Reeb field at every real time, without assuming any global flow theorem. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalPositiveCoordinate

theorem actual_twist_real_clock_complex_exp_hasDerivAt (c : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp ((y : ℂ) * c))
      (Complex.exp ((t : ℂ) * c) * c) t := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have hM := h.mul_const c
  change HasDerivAt (fun y : ℝ => (y : ℂ) * c) (1 * c) t at hM
  rw [one_mul] at hM
  exact hM.cexp

theorem actual_twist_reeb_clock_encodes_true_angular_velocity (p : X) :
    actualTwistReebEncode (actualTwistAmbientReeb p) =
      actualTwistReebComplexClock p * actualTwistReebEncode p := by
  apply Complex.ext
  · rw [(actual_twist_reeb_encode_real_imag _).1]
    change -2 * p 1 / twistAmbientReebDenominator p =
      ((actualTwistReebOmega p : ℂ) * Complex.I * actualTwistReebEncode p).re
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,(actual_twist_reeb_encode_real_imag p).2,actualTwistReebOmega]
    ring
  · rw [(actual_twist_reeb_encode_real_imag _).2]
    change 2 * p 0 / twistAmbientReebDenominator p =
      ((actualTwistReebOmega p : ℂ) * Complex.I * actualTwistReebEncode p).im
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,(actual_twist_reeb_encode_real_imag p).1,actualTwistReebOmega]
    ring

theorem actual_twist_reeb_field_height_is_true_lift_rate (p : X) :
    actualTwistAmbientReeb p 2 = actualTwistReebLiftRate p := rfl

theorem actual_twist_reeb_flow_has_actual_Reeb_speed (p : X) (t : ℝ) :
    HasDerivAt (fun y => actualTwistReebFlow y p)
      (actualTwistAmbientReeb (actualTwistReebFlow t p)) t := by
  let q := actualTwistReebFlow t p
  let c := actualTwistReebComplexClock p
  have hHor := (actual_twist_real_clock_complex_exp_hasDerivAt c t).mul_const
    (actualTwistReebEncode p)
  have hHor' : HasDerivAt (fun y => actualTwistReebRotation y p * actualTwistReebEncode p)
      (actualTwistReebEncode (actualTwistAmbientReeb q)) t := by
    refine hHor.congr_deriv ?_
    rw [actual_twist_reeb_clock_encodes_true_angular_velocity,
      show actualTwistReebComplexClock q = c from
        (actual_twist_reeb_flow_time_coefficients_conserved t p).1,
      show actualTwistReebEncode q = _ from actual_twist_reeb_flow_horizontal_phase t p]
    change (actualTwistReebRotation t p * c) * actualTwistReebEncode p = _
    ring
  have hZ : HasDerivAt (fun y => actualTwistReebFlow y p 2)
      (actualTwistReebLiftRate p) t := by
    have hT := (hasDerivAt_id t).mul_const (actualTwistReebLiftRate p)
    have he := hT.const_add (p 2)
    change HasDerivAt (fun y => p 2 + y * actualTwistReebLiftRate p)
      (1 * actualTwistReebLiftRate p) t at he
    rw [one_mul] at he
    exact he
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_pi'.2
  intro i
  suffices hi : HasDerivAt (fun y => actualTwistReebFlow y p i) (actualTwistAmbientReeb q i) t by
    change HasFDerivAt (fun y => actualTwistReebFlow y p i)
      (ContinuousLinearMap.toSpanSingleton ℝ (actualTwistAmbientReeb q i)) t
    exact hi.hasFDerivAt
  fin_cases i
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hHor'
    change HasDerivAt (fun y => actualTwistReebFlow y p 0)
      ((actualTwistReebEncode (actualTwistAmbientReeb q)).re) t at h
    rw [(actual_twist_reeb_encode_real_imag _).1] at h
    exact h
  · have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hHor'
    change HasDerivAt (fun y => actualTwistReebFlow y p 1)
      ((actualTwistReebEncode (actualTwistAmbientReeb q)).im) t at h
    rw [(actual_twist_reeb_encode_real_imag _).2] at h
    exact h
  · change HasDerivAt (fun y => actualTwistReebFlow y p 2) (actualTwistAmbientReeb q 2) t
    rw [actual_twist_reeb_field_height_is_true_lift_rate,
      (actual_twist_reeb_flow_time_coefficients_conserved t p).2]
    exact hZ

theorem actual_twist_reeb_flow_each_base_has_complete_integral_curve (p : X) :
    ActualTwistAmbientReebIntegralCurve (fun t => actualTwistReebFlow t p) :=
  actual_twist_reeb_flow_has_actual_Reeb_speed p

#print axioms actual_twist_real_clock_complex_exp_hasDerivAt
#print axioms actual_twist_reeb_clock_encodes_true_angular_velocity
#print axioms actual_twist_reeb_field_height_is_true_lift_rate
#print axioms actual_twist_reeb_flow_has_actual_Reeb_speed
#print axioms actual_twist_reeb_flow_each_base_has_complete_integral_curve

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
