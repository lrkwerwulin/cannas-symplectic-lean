import CannasHarness.Chapter11ActualPolynomialReebFlowReturn

/-! Independent literal checks for the actual signed complete flow
and return theorem in the exact polynomial carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
open scoped ContDiff
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualPolynomialOvertwist

theorem auditActualPolynomialCompleteFlowFormula (p : X) (t : ℝ) :
    let s := twistAmbientRadiusSq p
    let D := 1 - 2*s + 2*s^2
    let w := Complex.exp ((t : ℂ) * (((2 / D : ℝ) : ℂ) * Complex.I)) *
      actualTwistReebEncode p
    actualTwistReebFlow t p = ![w.re,w.im,p 2 + t * ((1 - 2*s) / D)] ∧
      HasDerivAt (fun y => actualTwistReebFlow y p)
        (actualTwistAmbientReeb (actualTwistReebFlow t p)) t :=
  ⟨rfl,actual_twist_reeb_flow_has_actual_Reeb_speed p t⟩

theorem auditActualPolynomialCompleteFlowGroupLawAndSmoothness (p : X) (t u : ℝ) :
    actualTwistReebFlow 0 p = p ∧
    actualTwistReebFlow t (actualTwistReebFlow u p) = actualTwistReebFlow (t+u) p ∧
    ContDiff ℝ ∞ (fun q : ℝ × X => actualTwistReebFlow q.1 q.2) :=
  ⟨actual_twist_reeb_flow_zero_time p,actual_twist_reeb_flow_actual_group_law t u p,
    actual_twist_reeb_flow_joint_smooth⟩

theorem auditActualPolynomialCompleteFlowNativeSmoothInverse (t : ℝ) :
    ContDiff ℝ ∞ (actualTwistReebFlowTimeHomeomorph t : X → X) ∧
    ContDiff ℝ ∞ ((actualTwistReebFlowTimeHomeomorph t).symm : X → X) :=
  actual_twist_reeb_flow_time_map_and_real_inverse_are_smooth t

theorem auditActualPolynomialUniqueRealIntegralCurve (p : X) :
    ∃! f : ℝ → X, f 0 = p ∧ ∀ t : ℝ, HasDerivAt f (actualTwistAmbientReeb (f t)) t :=
  actual_twist_reeb_flow_unique_complete_integral_curve p

theorem auditActualPolynomialArbitraryPointLeastReturn (p : X)
    (hp : twistAmbientRadiusSq p = 1 / 2) :
    actualTwistReebFlow (Real.pi / 2) p = p ∧
    ∀ t : ℝ, 0 < t → actualTwistReebFlow t p = p → Real.pi / 2 ≤ t :=
  actual_twist_reeb_flow_half_radius_has_least_positive_return p hp

theorem auditActualPolynomialAllNonzeroIntegralPeriods (f : ℝ → X) {t : ℝ}
    (hf : ∀ u : ℝ, HasDerivAt f (actualTwistAmbientReeb (f u)) u) (ht : t ≠ 0) :
    Function.Periodic f t ↔ twistAmbientRadiusSq (f 0) = 1 / 2 ∧
      ∃ n : ℤ, t = (n : ℝ) * (Real.pi / 2) :=
  actual_twist_reeb_flow_all_integrals_periodic_iff f hf ht

#print axioms auditActualPolynomialCompleteFlowFormula
#print axioms auditActualPolynomialCompleteFlowGroupLawAndSmoothness
#print axioms auditActualPolynomialCompleteFlowNativeSmoothInverse
#print axioms auditActualPolynomialUniqueRealIntegralCurve
#print axioms auditActualPolynomialArbitraryPointLeastReturn
#print axioms auditActualPolynomialAllNonzeroIntegralPeriods
