import CannasHarness.Chapter11ActualPolynomialAmbientReebCircle
import Mathlib.Analysis.Calculus.MeanValue

/-! Every genuine integral curve in this ambient model has constant
radius squared and the literal constant vertical drift of its radius.
Consequently no other radius supports a closed normalized Reeb curve. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalPositiveCoordinate

def actualTwistAmbientRadiusDerivative (p : X) : Cov :=
  (2 * p 0) • coord 0 + (2 * p 1) • coord 1

theorem actual_twist_ambient_radius_has_fderiv (p : X) :
    HasFDerivAt twistAmbientRadiusSq (actualTwistAmbientRadiusDerivative p) p := by
  have hx : HasFDerivAt (fun q : X => q 0) (coord 0) p := (coord 0).hasFDerivAt
  have hy : HasFDerivAt (fun q : X => q 1) (coord 1) p := (coord 1).hasFDerivAt
  have h : HasFDerivAt twistAmbientRadiusSq
      (((2 : ℕ) • p 0 ^ (2 - 1)) • coord 0 + ((2 : ℕ) • p 1 ^ (2 - 1)) • coord 1) p :=
    (hx.pow 2).add (hy.pow 2)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [actualTwistAmbientRadiusDerivative,two_mul]

theorem actual_twist_reeb_has_no_radial_component (p : X) :
    fderiv ℝ twistAmbientRadiusSq p (actualTwistAmbientReeb p) = 0 := by
  rw [(actual_twist_ambient_radius_has_fderiv p).fderiv]
  change (2 * p 0) * (-2 * p 1 / twistAmbientReebDenominator p) +
    (2 * p 1) * (2 * p 0 / twistAmbientReebDenominator p) = 0
  ring

def ActualTwistAmbientReebIntegralCurve (f : ℝ → X) : Prop :=
  ∀ t : ℝ, HasDerivAt f (actualTwistAmbientReeb (f t)) t

theorem actual_twist_reeb_integral_curve_radius_sq_conserved (f : ℝ → X)
    (hf : ActualTwistAmbientReebIntegralCurve f) (t : ℝ) :
    twistAmbientRadiusSq (f t) = twistAmbientRadiusSq (f 0) := by
  have hDer (t : ℝ) : HasDerivAt (twistAmbientRadiusSq ∘ f) 0 t := by
    have h := (actual_twist_ambient_radius_has_fderiv (f t)).comp_hasDerivAt t (hf t)
    refine h.congr_deriv ?_
    rw [← (actual_twist_ambient_radius_has_fderiv (f t)).fderiv,
      actual_twist_reeb_has_no_radial_component]
  exact is_const_of_deriv_eq_zero (fun x => (hDer x).differentiableAt)
    (fun x => (hDer x).deriv) t 0

theorem actual_twist_reeb_integral_curve_has_true_vertical_drift (f : ℝ → X)
    (hf : ActualTwistAmbientReebIntegralCurve f) (t : ℝ) :
    f t 2 = f 0 2 +
      ((1 - 2 * twistAmbientRadiusSq (f 0)) / twistAmbientReebDenominator (f 0)) * t := by
  let c := (1 - 2 * twistAmbientRadiusSq (f 0)) / twistAmbientReebDenominator (f 0)
  have hD (x : ℝ) : HasDerivAt (fun y => f y 2) c x := by
    have h := (coord 2).hasFDerivAt.comp_hasDerivAt x (hf x)
    refine h.congr_deriv ?_
    change (1 - 2 * twistAmbientRadiusSq (f x)) / twistAmbientReebDenominator (f x) = c
    unfold c twistAmbientReebDenominator
    rw [actual_twist_reeb_integral_curve_radius_sq_conserved f hf x]
  have hD' (x : ℝ) : HasDerivAt (fun y => f y 2 - c * y) 0 x := by
    have hC : HasDerivAt (fun y => c*y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hSub := (hD x).sub hC
    change HasDerivAt (fun y => f y 2 - c * y) (c - c) x at hSub
    rw [sub_self] at hSub
    exact hSub
  have h := is_const_of_deriv_eq_zero (fun x => (hD' x).differentiableAt)
    (fun x => (hD' x).deriv) t 0
  change f t 2 - c*t = f 0 2 - c*0 at h
  linear_combination h

theorem actual_twist_ambient_reeb_periodic_curve_requires_half_radius_sq
    (f : ℝ → X) (hf : ActualTwistAmbientReebIntegralCurve f)
    {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic f T) (t : ℝ) :
    twistAmbientRadiusSq (f t) = 1 / 2 := by
  rw [actual_twist_reeb_integral_curve_radius_sq_conserved f hf]
  have h := actual_twist_reeb_integral_curve_has_true_vertical_drift f hf T
  have hReturn := hper 0
  rw [zero_add] at hReturn
  rw [hReturn] at h
  have h0 :
      ((1 - 2 * twistAmbientRadiusSq (f 0)) / twistAmbientReebDenominator (f 0)) * T = 0 := by
    linear_combination -h
  have hz := (mul_eq_zero.1 h0).resolve_right hT
  have hPos := actual_twist_reeb_denominator_positive (f 0)
  have h1 := (div_eq_zero_iff.1 hz).resolve_right hPos.ne'
  linarith only [h1]

#print axioms actual_twist_ambient_radius_has_fderiv
#print axioms actual_twist_reeb_has_no_radial_component
#print axioms actual_twist_reeb_integral_curve_radius_sq_conserved
#print axioms actual_twist_reeb_integral_curve_has_true_vertical_drift
#print axioms actual_twist_ambient_reeb_periodic_curve_requires_half_radius_sq

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
