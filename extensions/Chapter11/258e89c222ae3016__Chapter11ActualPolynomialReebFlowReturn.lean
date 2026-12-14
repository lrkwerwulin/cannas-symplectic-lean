import CannasHarness.Chapter11ActualPolynomialReebFlowUniqueness

/-! Complete classification of return times in the actual polynomial
ambient flow, at arbitrary initial point, plus the genuine axial case. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates

theorem actual_twist_reeb_flow_axis_is_unit_vertical (p : X) (t : ℝ)
    (hp : twistAmbientRadiusSq p = 0) :
    actualTwistReebFlow t p = p + t • actualTwistVerticalVector := by
  have hz : actualTwistReebEncode p = 0 := by
    apply norm_eq_zero.1
    exact sq_eq_zero_iff.1 ((actual_twist_reeb_encode_norm_sq_is_true_radius p).trans hp)
  have hD : twistAmbientReebDenominator p = 1 := by
    norm_num [twistAmbientReebDenominator,hp]
  have hL : actualTwistReebLiftRate p = 1 := by
    norm_num [actualTwistReebLiftRate,hp,hD]
  have hv : actualTwistReebEncode actualTwistVerticalVector = 0 := by
    apply Complex.ext
    · exact (actual_twist_reeb_encode_real_imag _).1
    · exact (actual_twist_reeb_encode_real_imag _).2
  apply actual_twist_reeb_observations_separate_points
  · rw [actual_twist_reeb_flow_horizontal_phase,map_add,map_smul,hz,hv]
    simp
  · rw [actual_twist_reeb_flow_vertical_drift,hL]
    change p 2 + t * 1 = p 2 + t * 1
    rfl

theorem actual_twist_reeb_flow_half_radius_angular_returns
    (p : X) (hp : twistAmbientRadiusSq p = 1 / 2) (t : ℝ) :
    actualTwistReebRotation t p = 1 ↔ ∃ n : ℤ, t = (n : ℝ) * (Real.pi / 2) := by
  have hD : twistAmbientReebDenominator p = 1 / 2 := by
    norm_num [twistAmbientReebDenominator,hp]
  have hC : actualTwistReebComplexClock p = (4 : ℂ) * Complex.I := by
    norm_num [actualTwistReebComplexClock,actualTwistReebOmega,hD]
  rw [actualTwistReebRotation,hC]
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.1 h
    have hN := congrArg Complex.im hn
    norm_num [Complex.mul_re,Complex.mul_im] at hN
    exact ⟨n,by linarith only [hN]⟩
  · rintro ⟨n,hn⟩
    apply Complex.exp_eq_one_iff.2
    refine ⟨n,?_⟩
    apply Complex.ext
    · norm_num [Complex.mul_re,Complex.mul_im]
    · norm_num [Complex.mul_re,Complex.mul_im]
      linarith only [hn]

theorem actual_twist_reeb_flow_all_nonzero_returns_iff
    (p : X) {t : ℝ} (ht : t ≠ 0) :
    actualTwistReebFlow t p = p ↔
      twistAmbientRadiusSq p = 1 / 2 ∧ ∃ n : ℤ, t = (n : ℝ) * (Real.pi / 2) := by
  constructor
  · intro hReturn
    have hHeight := congrArg (fun q : X => q 2) hReturn
    rw [actual_twist_reeb_flow_vertical_drift] at hHeight
    have hProd : t * actualTwistReebLiftRate p = 0 := by linarith only [hHeight]
    have hLift := (mul_eq_zero.1 hProd).resolve_left ht
    change (1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p = 0 at hLift
    have hZero := (div_eq_zero_iff.1 hLift).resolve_right (actual_twist_reeb_denominator_positive p).ne'
    have hS : twistAmbientRadiusSq p = 1 / 2 := by linarith only [hZero]
    have hHoriz := congrArg (fun q : X => actualTwistReebEncode q) hReturn
    rw [actual_twist_reeb_flow_horizontal_phase] at hHoriz
    have hNE : actualTwistReebEncode p ≠ 0 := by
      intro hz
      have hRad := actual_twist_reeb_encode_norm_sq_is_true_radius p
      rw [hz,hS] at hRad
      norm_num at hRad
    have hPhase : actualTwistReebRotation t p = 1 :=
      mul_right_cancel₀ hNE (hHoriz.trans (one_mul (actualTwistReebEncode p)).symm)
    exact ⟨hS,(actual_twist_reeb_flow_half_radius_angular_returns p hS t).1 hPhase⟩
  · rintro ⟨hS,hT⟩
    have hPhase := (actual_twist_reeb_flow_half_radius_angular_returns p hS t).2 hT
    have hL : actualTwistReebLiftRate p = 0 := by norm_num [actualTwistReebLiftRate,hS]
    apply actual_twist_reeb_observations_separate_points
    · rw [actual_twist_reeb_flow_horizontal_phase,hPhase,one_mul]
    · rw [actual_twist_reeb_flow_vertical_drift,hL,mul_zero,add_zero]

theorem actual_twist_reeb_flow_half_radius_has_least_positive_return
    (p : X) (hp : twistAmbientRadiusSq p = 1 / 2) :
    actualTwistReebFlow (Real.pi / 2) p = p ∧
      ∀ t : ℝ, 0 < t → actualTwistReebFlow t p = p → Real.pi / 2 ≤ t := by
  have hπ : 0 < Real.pi / 2 := by positivity
  refine ⟨(actual_twist_reeb_flow_all_nonzero_returns_iff p hπ.ne').2
    ⟨hp,1,by simp⟩,?_⟩
  intro t ht h
  obtain ⟨n,hn⟩ := ((actual_twist_reeb_flow_all_nonzero_returns_iff p ht.ne').1 h).2
  have hN : 0 < (n : ℝ) := by
    by_contra! he
    have hT := mul_nonpos_of_nonpos_of_nonneg he hπ.le
    rw [← hn] at hT
    exact ht.not_ge hT
  have hInt : 0 < n := by exact_mod_cast hN
  have hn1 : (1 : ℤ) ≤ n := Int.add_one_le_iff.2 hInt
  have hReal : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hM := mul_le_mul_of_nonneg_right hReal hπ.le
  rwa [one_mul,← hn] at hM

theorem actual_twist_reeb_flow_all_integrals_periodic_iff
    (f : ℝ → X) (hf : ActualTwistAmbientReebIntegralCurve f) {T : ℝ} (hT : T ≠ 0) :
    Function.Periodic f T ↔ twistAmbientRadiusSq (f 0) = 1 / 2 ∧
      ∃ n : ℤ, T = (n : ℝ) * (Real.pi / 2) := by
  constructor
  · intro h
    have hh := h 0
    rw [zero_add,actual_twist_reeb_flow_all_actual_integral_curves_are_formula f hf T] at hh
    exact (actual_twist_reeb_flow_all_nonzero_returns_iff (f 0) hT).1 hh
  · intro h
    have hh := (actual_twist_reeb_flow_all_nonzero_returns_iff (f 0) hT).2 h
    intro t
    rw [actual_twist_reeb_flow_all_actual_integral_curves_are_formula f hf (t+T),
      actual_twist_reeb_flow_all_actual_integral_curves_are_formula f hf t,
      ← actual_twist_reeb_flow_actual_group_law t T,hh]

#print axioms actual_twist_reeb_flow_axis_is_unit_vertical
#print axioms actual_twist_reeb_flow_half_radius_angular_returns
#print axioms actual_twist_reeb_flow_all_nonzero_returns_iff
#print axioms actual_twist_reeb_flow_half_radius_has_least_positive_return
#print axioms actual_twist_reeb_flow_all_integrals_periodic_iff

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
