import CannasHarness.Chapter11ActualPolynomialCharacteristicNotReeb
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! An actual closed normalized Reeb trajectory of the same ambient
polynomial model, on the separate radius-squared one-half cylinder.
It is not the previously constructed characteristic boundary leaf. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set

def actualTwistClosedReebRadius : ℝ := Real.sqrt (1 / 2)

theorem actual_twist_closed_reeb_radius_sq :
    actualTwistClosedReebRadius ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

theorem actual_twist_closed_reeb_radius_pos : 0 < actualTwistClosedReebRadius :=
  Real.sqrt_pos.2 (by norm_num)

def actualTwistReebCirclePlaneMap : ActualSurfaceCoord →L[ℝ] X :=
  ContinuousLinearMap.pi ![actualTwistClosedReebRadius • twistSurfaceProjection 0,
    actualTwistClosedReebRadius • twistSurfaceProjection 1,0]

def actualTwistClosedReebCircle (z t : ℝ) : X :=
  actualTwistReebCirclePlaneMap (actualTwistBoundaryCurve (2 * t)) + z • actualTwistVerticalVector

theorem actual_twist_reeb_circle_coordinates (z t : ℝ) :
    actualTwistClosedReebCircle z t =
      ![actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*t) 0,
        actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*t) 1,z] := by
  funext i
  fin_cases i
  · change actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*t) 0 + z * 0 = _
    simp
  · change actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*t) 1 + z * 0 = _
    simp
  · change (0 : ℝ) + z * 1 = z
    ring

theorem actual_twist_reeb_circle_lives_on_radius_sq_half (z t : ℝ) :
    twistAmbientRadiusSq (actualTwistClosedReebCircle z t) = 1 / 2 := by
  have hC : twistDiskRadiusSq (actualTwistBoundaryCurve (2*t)) = 1 :=
    actual_twist_boundary_curve_lies_on_circle (2*t)
  rw [actual_twist_reeb_circle_coordinates]
  change (actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*t) 0)^2 +
    (actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*t) 1)^2 = _
  calc
    _ = actualTwistClosedReebRadius ^ 2 * twistDiskRadiusSq (actualTwistBoundaryCurve (2*t)) := by
      unfold twistDiskRadiusSq
      ring
    _ = _ := by rw [hC,mul_one,actual_twist_closed_reeb_radius_sq]

theorem actual_twist_reeb_on_half_radius_sq_literal (p : X)
    (hp : twistAmbientRadiusSq p = 1 / 2) :
    actualTwistAmbientReeb p = ![-4 * p 1,4 * p 0,0] := by
  have hd : twistAmbientReebDenominator p = 1 / 2 := by
    norm_num [twistAmbientReebDenominator,hp]
  unfold actualTwistAmbientReeb
  rw [hp,hd]
  funext i
  fin_cases i
  · change (-2 * p 1) / (1 / 2) = -4 * p 1
    ring
  · change (2 * p 0) / (1 / 2) = 4 * p 0
    ring
  · change ((1 - 2 * (1 / 2)) / (1 / 2) : ℝ) = 0
    norm_num

theorem actual_twist_reeb_circle_solves_original_ambient_equation (z t : ℝ) :
    HasDerivAt (actualTwistClosedReebCircle z)
      (actualTwistAmbientReeb (actualTwistClosedReebCircle z t)) t := by
  have hT : HasDerivAt (fun x : ℝ => 2*x) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  let u := actualTwistBoundaryCurve (2*t)
  have hU := (actual_twist_boundary_curve_solves_true_characteristic (2*t)).scomp t hT
  have hP := actualTwistReebCirclePlaneMap.hasFDerivAt.comp_hasDerivAt t hU
  have h := hP.add_const (z • actualTwistVerticalVector)
  refine h.congr_deriv ?_
  change actualTwistReebCirclePlaneMap ((2 : ℝ) • actualTwistDiskCharacteristic u) = _
  rw [actual_twist_reeb_on_half_radius_sq_literal _
    (actual_twist_reeb_circle_lives_on_radius_sq_half z t),
    actual_twist_reeb_circle_coordinates,
    actual_twist_boundary_characteristic_is_real_rotation u
      (actual_twist_boundary_curve_lies_on_circle (2*t))]
  funext i
  fin_cases i
  · change actualTwistClosedReebRadius * (2 * (-2 * u 1)) =
      -4 * (actualTwistClosedReebRadius * u 1)
    ring
  · change actualTwistClosedReebRadius * (2 * (2 * u 0)) =
      4 * (actualTwistClosedReebRadius * u 0)
    ring
  · rfl

theorem actual_twist_reeb_circle_angular_period (z : ℝ) :
    Function.Periodic (actualTwistClosedReebCircle z) (Real.pi / 2) := by
  intro t
  unfold actualTwistClosedReebCircle
  rw [show 2 * (t + Real.pi / 2) = 2*t + Real.pi by ring,
    actual_twist_boundary_curve_returns_after_pi (2*t)]

theorem actual_twist_reeb_circle_is_regular_closed_orbit (z : ℝ) :
    0 < Real.pi / 2 ∧ Function.Periodic (actualTwistClosedReebCircle z) (Real.pi / 2) ∧
    ∀ t : ℝ, HasDerivAt (actualTwistClosedReebCircle z)
      (actualTwistAmbientReeb (actualTwistClosedReebCircle z t)) t ∧
      actualTwistAmbientReeb (actualTwistClosedReebCircle z t) ≠ 0 :=
  ⟨by positivity,actual_twist_reeb_circle_angular_period z,
    fun t => ⟨actual_twist_reeb_circle_solves_original_ambient_equation z t,
      actual_twist_ambient_reeb_ne_zero _⟩⟩

theorem actual_twist_reeb_circle_periods_are_exact_integer_clock (z T : ℝ) :
    Function.Periodic (actualTwistClosedReebCircle z) T ↔
      ∃ n : ℤ, T = (n : ℝ) * (Real.pi / 2) := by
  constructor
  · intro h
    have he := h 0
    rw [zero_add,actual_twist_reeb_circle_coordinates,actual_twist_reeb_circle_coordinates] at he
    have h0 := congrArg (fun p : X => p 0) he
    have h1 := congrArg (fun p : X => p 1) he
    change actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*T) 0 =
      actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*0) 0 at h0
    change actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*T) 1 =
      actualTwistClosedReebRadius * actualTwistBoundaryCurve (2*0) 1 at h1
    have hn := actual_twist_closed_reeb_radius_pos.ne'
    have hPhase : actualTwistBoundaryPhase (2*T) = actualTwistBoundaryPhase (2*0) := by
      apply Complex.ext
      · exact mul_left_cancel₀ hn h0
      · exact mul_left_cancel₀ hn h1
    simp only [actual_twist_boundary_phase_exact,mul_zero,Complex.ofReal_zero,zero_mul,
      Complex.exp_zero] at hPhase
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.1 hPhase
    have hImag := congrArg Complex.im hn
    norm_num [Complex.mul_im,Complex.mul_re] at hImag
    exact ⟨n,by linarith only [hImag]⟩
  · rintro ⟨n,rfl⟩
    exact (actual_twist_reeb_circle_angular_period z).int_mul n

theorem actual_twist_reeb_circle_is_disjoint_from_disk_characteristic_boundary (z t : ℝ) :
    actualTwistClosedReebCircle z t ∉ actualTwistDiskGraph '' actualTwistBoundary := by
  rintro ⟨u,hu,he⟩
  have h := actual_twist_reeb_circle_lives_on_radius_sq_half z t
  rw [← he,actual_twist_ambient_radius_on_actual_disk_graph] at h
  exact (by norm_num : (1 : ℝ) ≠ 1 / 2) ((show twistDiskRadiusSq u = 1 from hu).symm.trans h)

#print axioms actual_twist_closed_reeb_radius_sq
#print axioms actual_twist_closed_reeb_radius_pos
#print axioms actual_twist_reeb_circle_coordinates
#print axioms actual_twist_reeb_circle_lives_on_radius_sq_half
#print axioms actual_twist_reeb_on_half_radius_sq_literal
#print axioms actual_twist_reeb_circle_solves_original_ambient_equation
#print axioms actual_twist_reeb_circle_angular_period
#print axioms actual_twist_reeb_circle_is_regular_closed_orbit
#print axioms actual_twist_reeb_circle_periods_are_exact_integer_clock
#print axioms actual_twist_reeb_circle_is_disjoint_from_disk_characteristic_boundary

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
