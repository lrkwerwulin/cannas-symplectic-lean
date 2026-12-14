import CannasHarness.Chapter11ActualPolynomialReebFlowODE

/-! The real group law and joint smoothness for the exact model flow.
Both time maps of the explicit inverse pair are genuine smooth maps. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalPositiveCoordinate
open scoped ContDiff

theorem actual_twist_reeb_flow_zero_time (p : X) : actualTwistReebFlow 0 p = p := by
  apply actual_twist_reeb_observations_separate_points
  · rw [actual_twist_reeb_flow_horizontal_phase,actualTwistReebRotation]
    simp
  · rw [actual_twist_reeb_flow_vertical_drift]
    ring

theorem actual_twist_reeb_flow_actual_group_law (t u : ℝ) (p : X) :
    actualTwistReebFlow t (actualTwistReebFlow u p) = actualTwistReebFlow (t+u) p := by
  apply actual_twist_reeb_observations_separate_points
  · simp only [actual_twist_reeb_flow_horizontal_phase,actualTwistReebRotation,
      (actual_twist_reeb_flow_time_coefficients_conserved u p).1,Complex.ofReal_add,
      add_mul,Complex.exp_add,mul_assoc]
  · simp only [actual_twist_reeb_flow_vertical_drift,
      (actual_twist_reeb_flow_time_coefficients_conserved u p).2]
    ring

theorem actual_twist_reeb_flow_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × X => actualTwistReebFlow q.1 q.2) := by
  have hx : ContDiff ℝ ∞ (fun p : X => p 0) := (coord 0).contDiff
  have hy : ContDiff ℝ ∞ (fun p : X => p 1) := (coord 1).contDiff
  have hs : ContDiff ℝ ∞ twistAmbientRadiusSq := (hx.pow 2).add (hy.pow 2)
  have ha : ContDiff ℝ ∞ (fun p : X => 1 - 2 * twistAmbientRadiusSq p) :=
    contDiff_const.sub (contDiff_const.mul hs)
  have hd : ContDiff ℝ ∞ twistAmbientReebDenominator :=
    ha.add (contDiff_const.mul (hs.pow 2))
  have hN p := (actual_twist_reeb_denominator_positive p).ne'
  have hO : ContDiff ℝ ∞ actualTwistReebOmega := contDiff_const.div hd hN
  have hL : ContDiff ℝ ∞ actualTwistReebLiftRate := ha.div hd hN
  have hC : ContDiff ℝ ∞ actualTwistReebComplexClock :=
    (Complex.ofRealCLM.contDiff.comp hO).mul contDiff_const
  have ht : ContDiff ℝ ∞ (fun q : ℝ × X => (q.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hArg : ContDiff ℝ ∞ (fun q : ℝ × X => (q.1 : ℂ) * actualTwistReebComplexClock q.2) :=
    ht.mul (hC.comp contDiff_snd)
  have hE : ContDiff ℝ ∞ (fun q : ℝ × X =>
      actualTwistReebRotation q.1 q.2 * actualTwistReebEncode q.2) :=
    hArg.cexp.mul (actualTwistReebEncode.contDiff.comp contDiff_snd)
  have hZ : ContDiff ℝ ∞ (fun q : ℝ × X => actualTwistReebFlow q.1 q.2 2) :=
    ((coord 2).contDiff.comp contDiff_snd).add (contDiff_fst.mul (hL.comp contDiff_snd))
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hE
  · exact Complex.imCLM.contDiff.comp hE
  · exact hZ

theorem actual_twist_reeb_flow_time_map_smooth (t : ℝ) :
    ContDiff ℝ ∞ (actualTwistReebFlow t) :=
  actual_twist_reeb_flow_joint_smooth.comp
    (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ (fun p : X => p)))

def actualTwistReebFlowTimeHomeomorph (t : ℝ) : X ≃ₜ X where
  toFun := actualTwistReebFlow t
  invFun := actualTwistReebFlow (-t)
  left_inv p := by rw [actual_twist_reeb_flow_actual_group_law,neg_add_cancel,
    actual_twist_reeb_flow_zero_time]
  right_inv p := by rw [actual_twist_reeb_flow_actual_group_law,add_neg_cancel,
    actual_twist_reeb_flow_zero_time]
  continuous_toFun := (actual_twist_reeb_flow_time_map_smooth t).continuous
  continuous_invFun := (actual_twist_reeb_flow_time_map_smooth (-t)).continuous

theorem actual_twist_reeb_flow_time_map_and_real_inverse_are_smooth (t : ℝ) :
    ContDiff ℝ ∞ (actualTwistReebFlowTimeHomeomorph t : X → X) ∧
    ContDiff ℝ ∞ ((actualTwistReebFlowTimeHomeomorph t).symm : X → X) :=
  ⟨actual_twist_reeb_flow_time_map_smooth t,actual_twist_reeb_flow_time_map_smooth (-t)⟩

#print axioms actual_twist_reeb_flow_zero_time
#print axioms actual_twist_reeb_flow_actual_group_law
#print axioms actual_twist_reeb_flow_joint_smooth
#print axioms actual_twist_reeb_flow_time_map_smooth
#print axioms actualTwistReebFlowTimeHomeomorph
#print axioms actual_twist_reeb_flow_time_map_and_real_inverse_are_smooth

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
