import CannasHarness.Chapter11ActualPolynomialCharacteristicCirclePhase

/-! The isolated characteristic singularity of the original note-10
example has genuine local angle index +1. Small centered circles
are regular comparison loops on which the direction turns once;
they are not trajectories of the characteristic field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3NativeTangent
open Set

theorem actual_real_link_phase_two_pi : actualRealLinkPhase (2*Real.pi) = 1 := by
  simpa only [actualRealLinkPhase,Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I

theorem actual_twist_centered_test_circle_really_closed (r : ℝ) :
    actualTwistCenteredTestCircle r 0 = actualTwistCenteredTestCircle r 1 := by
  unfold actualTwistCenteredTestCircle
  rw [mul_zero,mul_one,actual_real_link_phase_zero,actual_real_link_phase_two_pi]

theorem actual_twist_characteristic_link_lift_has_endpoint_index_one {r : ℝ} (hr : 0 < r) :
    ActualRelativeLinkHasAngleIndex (actualTwistCharacteristicLinkRelativeDirection r) 1 := by
  let θ : ℝ → ℝ := fun t => 2*Real.pi*t
  refine ⟨θ,(continuous_const.mul continuous_id).continuousOn,?_,?_,?_⟩
  · simp [θ]
  · simp [θ]
  · intro t _
    exact (actual_twist_characteristic_relative_unit_direction_is_one_turn hr t).symm

theorem actual_twist_characteristic_link_has_angle_index_iff_one {r : ℝ} (hr : 0 < r) (k : ℤ) :
    ActualRelativeLinkHasAngleIndex (actualTwistCharacteristicLinkRelativeDirection r) k ↔ k = 1 := by
  constructor
  · intro h
    exact actual_relative_link_angle_index_is_unique h (actual_twist_characteristic_link_lift_has_endpoint_index_one hr)
  · rintro rfl
    exact actual_twist_characteristic_link_lift_has_endpoint_index_one hr

theorem actual_twist_characteristic_centered_small_circles_inside_and_crossed
    {r : ℝ} (hr : 0 < r) (hR : r < 1) (t : ℝ) :
    let u := actualTwistCenteredTestCircle r t
    u ∈ interior actualTwistClosedDisk ∧
      0 < twistDiskRadiusDerivative u (actualTwistDiskCharacteristic u) := by
  let u := actualTwistCenteredTestCircle r t
  have hs : twistDiskRadiusSq u = r^2 := actual_twist_centered_test_circle_true_radius_sq r t
  have hL : r^2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ hr.le (zero_le_one' ℝ)).2 hR
  refine ⟨(actual_twist_disk_inside_iff_strict_radius u).2 (hs.trans_lt hL),?_⟩
  rw [actual_twist_characteristic_radial_derivative,hs]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hr.ne')) (sub_pos.mpr hL)

theorem actual_twist_characteristic_isolated_singularity_has_true_local_index_one :
    actualTwistDiskCharacteristic (0 : ActualSurfaceCoord) = 0 ∧
    (∀ u : ActualSurfaceCoord, actualTwistDiskCharacteristic u = 0 → u = 0) ∧
    Matrix.det actualTwistCharacteristicInitialMatrix = 5 ∧
    (∀ r : ℝ, 0 < r → r < 1 →
      actualTwistCenteredTestCircle r 0 = actualTwistCenteredTestCircle r 1 ∧
      (∀ t : ℝ, actualTwistCenteredTestCircle r t ∈ interior actualTwistClosedDisk ∧
        actualTwistCharacteristicLinkValue r t ≠ 0) ∧
      (∀ k : ℤ, ActualRelativeLinkHasAngleIndex (actualTwistCharacteristicLinkRelativeDirection r) k ↔ k = 1)) := by
  refine ⟨(actual_twist_disk_characteristic_zero_only_origin 0).2 rfl,
    fun u => (actual_twist_disk_characteristic_zero_only_origin u).1,
    actual_twist_characteristic_initial_elliptic_focus_invariants.1,?_⟩
  intro r hr hR
  exact ⟨actual_twist_centered_test_circle_really_closed r,
    fun t => ⟨(actual_twist_characteristic_centered_small_circles_inside_and_crossed hr hR t).1,
      actual_twist_characteristic_link_ne_zero hr t⟩,
    actual_twist_characteristic_link_has_angle_index_iff_one hr⟩

#print axioms actual_twist_centered_test_circle_really_closed
#print axioms actual_twist_characteristic_link_lift_has_endpoint_index_one
#print axioms actual_twist_characteristic_link_has_angle_index_iff_one
#print axioms actual_twist_characteristic_centered_small_circles_inside_and_crossed
#print axioms actual_twist_characteristic_isolated_singularity_has_true_local_index_one

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
