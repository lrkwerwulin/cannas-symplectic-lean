import CannasHarness.Chapter11ActualPolynomialAmbientReebConservation

/-! Genuine global formula in the identical polynomial contact
3-space. It is nonsingular on the axis and retains the literal real
radius and normalization of the already verified Reeb field. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalPositiveCoordinate

def actualTwistReebEncode : X →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (coord 0) + (coord 1).smulRight Complex.I

theorem actual_twist_reeb_encode_real_imag (p : X) :
    (actualTwistReebEncode p).re = p 0 ∧ (actualTwistReebEncode p).im = p 1 := by
  have h : actualTwistReebEncode p = (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
    change (p 0 : ℂ) + p 1 • Complex.I = _
    rw [Complex.real_smul]
  rw [h]
  constructor <;> simp [Complex.mul_re,Complex.mul_im]

def actualTwistReebAssemble (w : ℂ) (z : ℝ) : X := ![w.re,w.im,z]

theorem actual_twist_reeb_encode_assemble (w : ℂ) (z : ℝ) :
    actualTwistReebEncode (actualTwistReebAssemble w z) = w := by
  apply Complex.ext
  · exact (actual_twist_reeb_encode_real_imag _).1
  · exact (actual_twist_reeb_encode_real_imag _).2

theorem actual_twist_reeb_assemble_encode (p : X) :
    actualTwistReebAssemble (actualTwistReebEncode p) (p 2) = p := by
  funext i
  fin_cases i
  · exact (actual_twist_reeb_encode_real_imag p).1
  · exact (actual_twist_reeb_encode_real_imag p).2
  · rfl

theorem actual_twist_reeb_observations_separate_points {p q : X}
    (hE : actualTwistReebEncode p = actualTwistReebEncode q) (hZ : p 2 = q 2) : p = q := by
  rw [← actual_twist_reeb_assemble_encode p,
    ← actual_twist_reeb_assemble_encode q,hE,hZ]

theorem actual_twist_reeb_encode_norm_sq_is_true_radius (p : X) :
    ‖actualTwistReebEncode p‖ ^ 2 = twistAmbientRadiusSq p := by
  rw [Complex.sq_norm,Complex.normSq_apply,(actual_twist_reeb_encode_real_imag p).1,
    (actual_twist_reeb_encode_real_imag p).2]
  simp only [twistAmbientRadiusSq,pow_two]

def actualTwistReebOmega (p : X) : ℝ := 2 / twistAmbientReebDenominator p

def actualTwistReebLiftRate (p : X) : ℝ :=
  (1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p

def actualTwistReebComplexClock (p : X) : ℂ := (actualTwistReebOmega p : ℂ) * Complex.I

def actualTwistReebRotation (t : ℝ) (p : X) : ℂ :=
  Complex.exp ((t : ℂ) * actualTwistReebComplexClock p)

theorem actual_twist_reeb_rotation_has_true_unit_modulus (t : ℝ) (p : X) :
    ‖actualTwistReebRotation t p‖ = 1 := by
  have h : (t : ℂ) * actualTwistReebComplexClock p =
      ((t * actualTwistReebOmega p : ℝ) : ℂ) * Complex.I := by
    unfold actualTwistReebComplexClock
    rw [Complex.ofReal_mul,mul_assoc]
  rw [actualTwistReebRotation,h,Complex.norm_exp_ofReal_mul_I]

def actualTwistReebFlow (t : ℝ) (p : X) : X :=
  actualTwistReebAssemble (actualTwistReebRotation t p * actualTwistReebEncode p)
    (p 2 + t * actualTwistReebLiftRate p)

theorem actual_twist_reeb_flow_horizontal_phase (t : ℝ) (p : X) :
    actualTwistReebEncode (actualTwistReebFlow t p) =
      actualTwistReebRotation t p * actualTwistReebEncode p :=
  actual_twist_reeb_encode_assemble _ _

theorem actual_twist_reeb_flow_vertical_drift (t : ℝ) (p : X) :
    actualTwistReebFlow t p 2 = p 2 + t * actualTwistReebLiftRate p := rfl

theorem actual_twist_reeb_flow_radius_is_conserved (t : ℝ) (p : X) :
    twistAmbientRadiusSq (actualTwistReebFlow t p) = twistAmbientRadiusSq p := by
  rw [← actual_twist_reeb_encode_norm_sq_is_true_radius,
    actual_twist_reeb_flow_horizontal_phase,norm_mul,
    actual_twist_reeb_rotation_has_true_unit_modulus,one_mul,
    actual_twist_reeb_encode_norm_sq_is_true_radius]

theorem actual_twist_reeb_flow_time_coefficients_conserved (t : ℝ) (p : X) :
    actualTwistReebComplexClock (actualTwistReebFlow t p) = actualTwistReebComplexClock p ∧
      actualTwistReebLiftRate (actualTwistReebFlow t p) = actualTwistReebLiftRate p := by
  unfold actualTwistReebComplexClock actualTwistReebOmega actualTwistReebLiftRate
    twistAmbientReebDenominator
  simp [actual_twist_reeb_flow_radius_is_conserved]

#print axioms actual_twist_reeb_encode_real_imag
#print axioms actual_twist_reeb_encode_assemble
#print axioms actual_twist_reeb_assemble_encode
#print axioms actual_twist_reeb_observations_separate_points
#print axioms actual_twist_reeb_encode_norm_sq_is_true_radius
#print axioms actual_twist_reeb_rotation_has_true_unit_modulus
#print axioms actual_twist_reeb_flow_horizontal_phase
#print axioms actual_twist_reeb_flow_vertical_drift
#print axioms actual_twist_reeb_flow_radius_is_conserved
#print axioms actual_twist_reeb_flow_time_coefficients_conserved

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
