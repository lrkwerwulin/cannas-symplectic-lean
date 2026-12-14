import CannasHarness.Chapter11ActualLiftedLinkEndpointIndex
import CannasHarness.Chapter11ActualPolynomialCharacteristicInitialJet

/-! The actual planar vector from the original polynomial contact
covector is read in the ordered real coordinates, then normalized
on genuine centered Euclidean test circles. It rotates by exactly
the same one-turn phase as the test circle parameter, independently
of the positive radius. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3NativeTangent

def twistSurfaceComplexValue (u : ActualSurfaceCoord) : ℂ := ⟨u 0,u 1⟩

def actualTwistCharacteristicComplexValue (u : ActualSurfaceCoord) : ℂ :=
  twistSurfaceComplexValue (actualTwistDiskCharacteristic u)

def twistCharacteristicComplexMultiplier (s : ℝ) : ℂ := ⟨1-s,-(2*(1-2*s))⟩

theorem actual_twist_characteristic_complex_is_radial_scalar_times_vector (u : ActualSurfaceCoord) :
    actualTwistCharacteristicComplexValue u =
      twistCharacteristicComplexMultiplier (twistDiskRadiusSq u) * twistSurfaceComplexValue u := by
  rw [actualTwistCharacteristicComplexValue,actual_twist_characteristic_has_literal_rotating_radial_components]
  apply Complex.ext
  · rw [Complex.mul_re]
    change (1 - twistDiskRadiusSq u) * u 0 + (1 - 2 * twistDiskRadiusSq u) * (2*u 1) =
      (1 - twistDiskRadiusSq u) * u 0 - (-(2*(1 - 2 * twistDiskRadiusSq u))) * u 1
    ring
  · rw [Complex.mul_im]
    change (1 - twistDiskRadiusSq u) * u 1 - (1 - 2 * twistDiskRadiusSq u) * (2*u 0) =
      (1 - twistDiskRadiusSq u) * u 1 + (-(2*(1 - 2 * twistDiskRadiusSq u))) * u 0
    ring

theorem actual_twist_characteristic_multiplier_everywhere_ne_zero (s : ℝ) :
    twistCharacteristicComplexMultiplier s ≠ 0 := by
  intro hz
  have hr : 1-s = 0 := congrArg Complex.re hz
  have hi : -(2*(1-2*s)) = 0 := congrArg Complex.im hz
  linarith

def actualTwistCenteredTestCircle (r t : ℝ) : ActualSurfaceCoord :=
  r • twistBoundaryReadout (actualRealLinkPhase (2*Real.pi*t))

theorem actual_twist_centered_test_circle_literal_complex_phase (r t : ℝ) :
    twistSurfaceComplexValue (actualTwistCenteredTestCircle r t) =
      (r : ℂ) * actualRealLinkPhase (2*Real.pi*t) := by
  let z := actualRealLinkPhase (2*Real.pi*t)
  apply Complex.ext
  · change r * z.re = ((r : ℂ)*z).re
    simp [Complex.mul_re]
  · change r * z.im = ((r : ℂ)*z).im
    simp [Complex.mul_im]

theorem actual_twist_surface_complex_norm_sq_is_original_radius (u : ActualSurfaceCoord) :
    ‖twistSurfaceComplexValue u‖^2 = twistDiskRadiusSq u := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [twistSurfaceComplexValue,twistDiskRadiusSq,pow_two]

theorem actual_real_link_phase_norm_one (t : ℝ) : ‖actualRealLinkPhase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

theorem actual_real_link_phase_zero : actualRealLinkPhase 0 = 1 := by
  simp [actualRealLinkPhase]

theorem actual_twist_centered_test_circle_true_radius_sq (r t : ℝ) :
    twistDiskRadiusSq (actualTwistCenteredTestCircle r t) = r^2 := by
  rw [← actual_twist_surface_complex_norm_sq_is_original_radius,
    actual_twist_centered_test_circle_literal_complex_phase,norm_mul,actual_real_link_phase_norm_one,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def actualTwistCharacteristicLinkValue (r t : ℝ) : ℂ :=
  actualTwistCharacteristicComplexValue (actualTwistCenteredTestCircle r t)

def twistCharacteristicLinkConstant (r : ℝ) : ℂ :=
  (r : ℂ) * twistCharacteristicComplexMultiplier (r^2)

theorem actual_twist_characteristic_link_factors_on_the_real_test_circle (r t : ℝ) :
    actualTwistCharacteristicLinkValue r t =
      twistCharacteristicLinkConstant r * actualRealLinkPhase (2*Real.pi*t) := by
  rw [actualTwistCharacteristicLinkValue,actual_twist_characteristic_complex_is_radial_scalar_times_vector,
    actual_twist_centered_test_circle_true_radius_sq,actual_twist_centered_test_circle_literal_complex_phase,
    twistCharacteristicLinkConstant]
  ring

theorem actual_twist_characteristic_link_constant_ne_zero {r : ℝ} (hr : 0 < r) :
    twistCharacteristicLinkConstant r ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (actual_twist_characteristic_multiplier_everywhere_ne_zero _)

theorem actual_twist_characteristic_link_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    actualTwistCharacteristicLinkValue r t ≠ 0 := by
  rw [actual_twist_characteristic_link_factors_on_the_real_test_circle]
  exact mul_ne_zero (actual_twist_characteristic_link_constant_ne_zero hr) (actual_real_link_phase_ne_zero _)

def actualTwistCharacteristicLinkUnitDirection (r t : ℝ) : ℂ :=
  actualTwistCharacteristicLinkValue r t / (‖actualTwistCharacteristicLinkValue r t‖ : ℂ)

def actualTwistCharacteristicLinkRelativeDirection (r t : ℝ) : ℂ :=
  actualTwistCharacteristicLinkUnitDirection r t / actualTwistCharacteristicLinkUnitDirection r 0

theorem actual_twist_characteristic_link_direction_has_unit_norm
    {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖actualTwistCharacteristicLinkUnitDirection r t‖ = 1 := by
  rw [actualTwistCharacteristicLinkUnitDirection,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.mpr (actual_twist_characteristic_link_ne_zero hr t))

theorem actual_twist_characteristic_relative_unit_direction_is_one_turn
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    actualTwistCharacteristicLinkRelativeDirection r t = actualRealLinkPhase (2*Real.pi*t) := by
  let C := twistCharacteristicLinkConstant r
  have h0 : actualTwistCharacteristicLinkValue r 0 = C := by
    rw [actual_twist_characteristic_link_factors_on_the_real_test_circle,mul_zero,
      actual_real_link_phase_zero,mul_one]
  have hLen (q : ℝ) : ‖actualTwistCharacteristicLinkValue r q‖ = ‖C‖ := by
    rw [actual_twist_characteristic_link_factors_on_the_real_test_circle,norm_mul,
      actual_real_link_phase_norm_one,mul_one]
  have hC : C ≠ 0 := actual_twist_characteristic_link_constant_ne_zero hr
  have hn : (‖C‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.mpr hC)
  rw [actualTwistCharacteristicLinkRelativeDirection,actualTwistCharacteristicLinkUnitDirection,
    actualTwistCharacteristicLinkUnitDirection,hLen t,hLen 0,
    actual_twist_characteristic_link_factors_on_the_real_test_circle r t,h0]
  change ((C * actualRealLinkPhase (2*Real.pi*t)) / (‖C‖ : ℂ)) /
    (C / (‖C‖ : ℂ)) = actualRealLinkPhase (2*Real.pi*t)
  have hMul : (C * actualRealLinkPhase (2*Real.pi*t)) / (‖C‖ : ℂ) =
      actualRealLinkPhase (2*Real.pi*t) * (C / (‖C‖ : ℂ)) := by
    rw [mul_comm C,mul_div_assoc]
  rw [hMul,mul_div_cancel_right₀ _ (div_ne_zero hC hn)]

#print axioms actual_twist_characteristic_complex_is_radial_scalar_times_vector
#print axioms actual_twist_characteristic_multiplier_everywhere_ne_zero
#print axioms actual_twist_centered_test_circle_literal_complex_phase
#print axioms actual_twist_centered_test_circle_true_radius_sq
#print axioms actual_twist_characteristic_link_factors_on_the_real_test_circle
#print axioms actual_twist_characteristic_link_ne_zero
#print axioms actual_twist_characteristic_link_direction_has_unit_norm
#print axioms actual_twist_characteristic_relative_unit_direction_is_one_turn

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
