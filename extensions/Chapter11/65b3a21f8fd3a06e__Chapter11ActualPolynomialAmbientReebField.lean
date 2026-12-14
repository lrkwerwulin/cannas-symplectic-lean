import CannasHarness.Chapter11ActualPolynomialContactTwistModel
import Mathlib.Tactic.LinearCombination

/-! The exact normalized Reeb field of the previously verified polynomial
contact covector, in its original nonpolar real 3-space. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11ActualS3NativeTangent Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open scoped ContDiff

theorem actual_twist_exterior_on_all_true_slots (p v w : X) :
    actualTwistContactExterior p ![v,w] =
      (2 - 4 * twistAmbientRadiusSq p) * (v 0 * w 1 - v 1 * w 0) -
      (4 * p 0) * (v 0 * w 2 - v 2 * w 0) -
      (4 * p 1) * (v 1 * w 2 - v 2 * w 1) := by
  have hA := actual_twist_contact_covector_smooth.differentiable (by simp) p
  unfold actualTwistContactExterior
  rw [actual_coordinate_exterior_on_slots hA]
  change fderiv ℝ actualTwistContactCovector p v w -
    fderiv ℝ actualTwistContactCovector p w v = _
  rw [actual_twist_contact_covector_derivative_in_true_slots,
    actual_twist_contact_covector_derivative_in_true_slots]
  unfold twistAmbientRadiusSq
  ring

def twistAmbientReebDenominator (p : X) : ℝ :=
  1 - 2 * twistAmbientRadiusSq p + 2 * twistAmbientRadiusSq p ^ 2

theorem actual_twist_reeb_denominator_eq_half_true_top (p : X) :
    twistAmbientReebDenominator p =
      actualWedgeOneTwo3 (actualTwistContactCovector p) (actualTwistContactExterior p)
        coordinateBasis3 / 2 := by
  rw [actual_twist_contact_top_coefficient]
  unfold twistAmbientReebDenominator
  ring

theorem actual_twist_reeb_denominator_positive (p : X) : 0 < twistAmbientReebDenominator p := by
  rw [actual_twist_reeb_denominator_eq_half_true_top,actual_twist_contact_top_coefficient]
  positivity

def actualTwistAmbientReeb (p : X) : X :=
  ![-2 * p 1 / twistAmbientReebDenominator p,
    2 * p 0 / twistAmbientReebDenominator p,
    (1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p]

def ActualTwistReebAt (p v : X) : Prop :=
  actualTwistContactCovector p v = 1 ∧ ∀ w : X, actualTwistContactExterior p ![v,w] = 0

theorem actual_twist_ambient_reeb_solves_exact_contact_equations (p : X) :
    ActualTwistReebAt p (actualTwistAmbientReeb p) := by
  have hd := (actual_twist_reeb_denominator_positive p).ne'
  have h0 : actualTwistAmbientReeb p 0 = -2 * p 1 / twistAmbientReebDenominator p := rfl
  have h1 : actualTwistAmbientReeb p 1 = 2 * p 0 / twistAmbientReebDenominator p := rfl
  have h2 : actualTwistAmbientReeb p 2 =
      (1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p := rfl
  constructor
  · rw [actual_twist_contact_covector_has_literal_value,h0,h1,h2]
    field_simp [hd]
    unfold twistAmbientReebDenominator twistAmbientRadiusSq
    ring
  · intro w
    rw [actual_twist_exterior_on_all_true_slots,h0,h1,h2]
    field_simp [hd]
    ring

theorem actual_twist_repeated_reeb_equations_force_explicit_vector (p v : X)
    (hv : ActualTwistReebAt p v) : v = actualTwistAmbientReeb p := by
  let s := p 0 ^ 2 + p 1 ^ 2
  let a := 1 - 2 * s
  let b := 1 - s
  have hD : twistAmbientReebDenominator p = a ^ 2 + 2 * b * s := by
    dsimp [twistAmbientReebDenominator,twistAmbientRadiusSq,a,b,s]
    ring
  have hv0 := hv.2 (coordinateBasis3 0)
  have hv1 := hv.2 (coordinateBasis3 1)
  have hv2 := hv.2 (coordinateBasis3 2)
  have hu := hv.1
  rw [actual_twist_contact_covector_has_literal_value] at hu
  change a * v 2 + b * (p 0 * v 1 - p 1 * v 0) = 1 at hu
  rw [actual_twist_exterior_on_all_true_slots] at hv0 hv1 hv2
  norm_num [coordinate_basis3_apply,← Fin.val_eq_val] at hv0 hv1 hv2
  have hE0 : -2 * a * v 1 + 4 * p 0 * v 2 = 0 := by
    dsimp [a,s,twistAmbientRadiusSq] at hv0 ⊢
    linear_combination hv0
  have hE1 : 2 * a * v 0 + 4 * p 1 * v 2 = 0 := by
    dsimp [a,s,twistAmbientRadiusSq] at hv1 ⊢
    linear_combination hv1
  have hE2 : -4 * p 0 * v 0 - 4 * p 1 * v 1 = 0 := by
    linear_combination hv2
  have hpos := (actual_twist_reeb_denominator_positive p).ne'
  funext i
  fin_cases i
  · change v 0 = -2 * p 1 / twistAmbientReebDenominator p
    apply (eq_div_iff hpos).2
    rw [hD]
    dsimp only [s]
    linear_combination (-2 * p 1) * hu - (b * p 0 / 2) * hE2 + (a / 2) * hE1
  · change v 1 = 2 * p 0 / twistAmbientReebDenominator p
    apply (eq_div_iff hpos).2
    rw [hD]
    dsimp only [s]
    linear_combination (2 * p 0) * hu - (b * p 1 / 2) * hE2 - (a / 2) * hE0
  · change v 2 = (1 - 2 * twistAmbientRadiusSq p) / twistAmbientReebDenominator p
    apply (eq_div_iff hpos).2
    change v 2 * twistAmbientReebDenominator p = a
    rw [hD]
    dsimp only [s]
    linear_combination a * hu + (b * p 1 / 2) * hE1 + (b * p 0 / 2) * hE0

theorem actual_twist_ambient_reeb_iff_equations (p v : X) :
    ActualTwistReebAt p v ↔ v = actualTwistAmbientReeb p :=
  ⟨actual_twist_repeated_reeb_equations_force_explicit_vector p v,
    fun h => h ▸ actual_twist_ambient_reeb_solves_exact_contact_equations p⟩

theorem actual_twist_ambient_reeb_ne_zero (p : X) : actualTwistAmbientReeb p ≠ 0 := by
  intro hz
  have h := (actual_twist_ambient_reeb_solves_exact_contact_equations p).1
  rw [hz,map_zero] at h
  exact zero_ne_one h

theorem actual_twist_ambient_reeb_smooth : ContDiff ℝ ∞ actualTwistAmbientReeb := by
  have hx : ContDiff ℝ ∞ (fun p : X => p 0) := (coord 0).contDiff
  have hy : ContDiff ℝ ∞ (fun p : X => p 1) := (coord 1).contDiff
  have hs : ContDiff ℝ ∞ twistAmbientRadiusSq := (hx.pow 2).add (hy.pow 2)
  have ha : ContDiff ℝ ∞ (fun p : X => 1 - 2 * twistAmbientRadiusSq p) :=
    contDiff_const.sub (contDiff_const.mul hs)
  have hd : ContDiff ℝ ∞ twistAmbientReebDenominator :=
    ha.add (contDiff_const.mul (hs.pow 2))
  have hn p := (actual_twist_reeb_denominator_positive p).ne'
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact (contDiff_const.mul hy).div hd hn
  · exact (contDiff_const.mul hx).div hd hn
  · exact ha.div hd hn

#print axioms actual_twist_exterior_on_all_true_slots
#print axioms actual_twist_reeb_denominator_eq_half_true_top
#print axioms actual_twist_reeb_denominator_positive
#print axioms actual_twist_ambient_reeb_solves_exact_contact_equations
#print axioms actual_twist_repeated_reeb_equations_force_explicit_vector
#print axioms actual_twist_ambient_reeb_iff_equations
#print axioms actual_twist_ambient_reeb_ne_zero
#print axioms actual_twist_ambient_reeb_smooth

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
