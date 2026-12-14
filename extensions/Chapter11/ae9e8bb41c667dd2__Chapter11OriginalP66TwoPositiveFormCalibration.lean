import CannasHarness.Chapter11OriginalP66OneFormCoefficientAlgebra
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Positivity

/-! Two positive contact forms for the same genuine polynomial
field and standard volume. Only the second is the primitive of
the contracted volume; its normalization, unlike the first, is Reeb. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11OriginalPositiveCoordinate
open CannasHarness.Smooth.Ch11OriginalVolumeContraction

def diagnosticVelocity (p : X3) : X3 := ![0, 2*p 0, 1-(p 0)^2]
def coordinateReebZ : X3 := ![0,0,1]

def diagnosticAlpha : X3 → One3 := yzOneForm id (fun _ => 1)
def primitiveY (x : ℝ) : ℝ := x-x^3/3
def primitiveZ (x : ℝ) : ℝ := 1-x^2
def diagnosticBeta : X3 → One3 := yzOneForm primitiveY primitiveZ

def diagnosticNormalized (A : X3 → One3) (p : X3) : X3 :=
  (evalActualOne3 (A p) (diagnosticVelocity p))⁻¹ • diagnosticVelocity p

def ActualCoordinateReebFor (A : X3 → One3) (U : X3 → X3) : Prop :=
  ∀ p, evalActualOne3 (A p) (U p) = 1 ∧ ∀ w : X3, actualExteriorOne3 A p ![U p,w] = 0

theorem actual_diagnostic_alpha_smooth : ContDiff ℝ ∞ diagnosticAlpha :=
  actual_yz_one3_smooth _ _ contDiff_id contDiff_const

theorem actual_diagnostic_beta_smooth : ContDiff ℝ ∞ diagnosticBeta := by
  exact actual_yz_one3_smooth _ _
    (contDiff_id.sub ((contDiff_id.pow 3).div_const 3)) (contDiff_const.sub (contDiff_id.pow 2))

theorem actual_diagnostic_alpha_exterior_evaluation (p : X3) (u : Fin 2 → X3) :
    actualExteriorOne3 diagnosticAlpha p u = u 0 0 * u 1 1 - u 1 0 * u 0 1 := by
  simpa only [diagnosticAlpha,one_mul,zero_mul,add_zero] using
    actual_yz_exterior3_signed_formula id (fun _ => 1) p (hasDerivAt_id (p 0))
      (hasDerivAt_const (p 0) (1 : ℝ)) u

theorem actual_diagnostic_primitive_slopes (x : ℝ) :
    HasDerivAt primitiveY (1-x^2) x ∧ HasDerivAt primitiveZ (-(2*x)) x := by
  have h3 : HasDerivAt (fun t : ℝ => t^3) (3*x^2) x := by
    simpa using hasDerivAt_pow 3 x
  have h2 : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  constructor
  · have h := HasDerivAt.sub (hasDerivAt_id x) (h3.div_const 3)
    have hK : (1:ℝ)-(3*x^2)/3 = 1-x^2 := by ring
    rw [← hK]
    exact h
  · change HasDerivAt ((fun _ : ℝ => (1:ℝ)) - fun t => t^2) (-(2*x)) x
    simpa only [zero_sub] using HasDerivAt.sub (hasDerivAt_const x (1:ℝ)) h2

theorem actual_diagnostic_beta_exterior_evaluation (p : X3) (u : Fin 2 → X3) :
    actualExteriorOne3 diagnosticBeta p u =
      (1-(p 0)^2) * (u 0 0 * u 1 1 - u 1 0 * u 0 1) +
      (-(2*p 0)) * (u 0 0 * u 1 2 - u 1 0 * u 0 2) :=
  actual_yz_exterior3_signed_formula _ _ p
    (actual_diagnostic_primitive_slopes (p 0)).1 (actual_diagnostic_primitive_slopes (p 0)).2 u

theorem actual_diagnostic_standard_volume_left_evaluation (w : X3) (u : Fin 2 → X3) :
    actualStandard3Volume.curryLeft w u =
      w 0 * (u 0 1*u 1 2-u 1 1*u 0 2) -
      w 1 * (u 0 0*u 1 2-u 1 0*u 0 2) +
      w 2 * (u 0 0*u 1 1-u 1 0*u 0 1) := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,actual_standard3_volume_eq_det,Matrix.det_fin_three]
  change w 0*u 0 1*u 1 2-w 0*u 0 2*u 1 1-w 1*u 0 0*u 1 2+w 1*u 0 2*u 1 0+
    w 2*u 0 0*u 1 1-w 2*u 0 1*u 1 0 = _
  ring

theorem actual_diagnostic_alpha_exterior_is_standard_z_insertion (p : X3) :
    actualExteriorOne3 diagnosticAlpha p = actualStandard3Volume.curryLeft coordinateReebZ := by
  ext u
  rw [actual_diagnostic_alpha_exterior_evaluation,actual_diagnostic_standard_volume_left_evaluation]
  change _ = (0:ℝ)*_ - (0:ℝ)*_ + 1*_
  ring

theorem actual_diagnostic_beta_exterior_is_actual_volume_contraction (p : X3) :
    actualExteriorOne3 diagnosticBeta p = actualStandard3Volume.curryLeft (diagnosticVelocity p) := by
  ext u
  rw [actual_diagnostic_beta_exterior_evaluation,actual_diagnostic_standard_volume_left_evaluation]
  change _ = (0:ℝ)*_ - (2*p 0)*_ + (1-(p 0)^2)*_
  ring

theorem actual_diagnostic_alpha_positive_speed (p : X3) :
    evalActualOne3 (diagnosticAlpha p) (diagnosticVelocity p) = 1+(p 0)^2 := by
  change evalActualOne3 (yzOneForm id (fun _ => 1) p) (diagnosticVelocity p) = _
  rw [actual_yz_one3_value]
  change p 0 * (2*p 0)+1*(1-(p 0)^2)=_
  ring

theorem actual_diagnostic_beta_positive_speed (p : X3) :
    evalActualOne3 (diagnosticBeta p) (diagnosticVelocity p) = 1+(p 0)^4/3 := by
  change evalActualOne3 (yzOneForm primitiveY primitiveZ p) (diagnosticVelocity p) = _
  rw [actual_yz_one3_value]
  change (p 0-(p 0)^3/3)*(2*p 0)+(1-(p 0)^2)*(1-(p 0)^2)=_
  ring

theorem actual_diagnostic_contact_top_form_coefficients (p : X3) :
    actualWedgeOneTwo3 (yzCovector id (fun _ => 1) p) (actualExteriorOne3 diagnosticAlpha p) =
      actualStandard3Volume ∧
    actualWedgeOneTwo3 (yzCovector primitiveY primitiveZ p) (actualExteriorOne3 diagnosticBeta p) =
      (1+(p 0)^4/3) • actualStandard3Volume := by
  rw [actual_diagnostic_alpha_exterior_is_standard_z_insertion,
    actual_diagnostic_beta_exterior_is_actual_volume_contraction,
    actual_wedge_with_true_left_contraction_volume3,
    actual_wedge_with_true_left_contraction_volume3]
  constructor
  · change (p 0*0+1*1) • actualStandard3Volume = _
    simp
  · change evalActualOne3 (diagnosticBeta p) (diagnosticVelocity p) • actualStandard3Volume = _
    rw [actual_diagnostic_beta_positive_speed]

theorem actual_diagnostic_both_contact_top_forms_nonvanishing (p : X3) :
    actualWedgeOneTwo3 (yzCovector id (fun _ => 1) p) (actualExteriorOne3 diagnosticAlpha p) ≠ 0 ∧
    actualWedgeOneTwo3 (yzCovector primitiveY primitiveZ p) (actualExteriorOne3 diagnosticBeta p) ≠ 0 := by
  obtain ⟨hA,hB⟩ := actual_diagnostic_contact_top_form_coefficients p
  rw [hA,hB]
  have hΩ : actualStandard3Volume ≠ 0 := by
    intro h
    have h₀ := actual_standard3_volume_on_coordinate_basis
    rw [h] at h₀
    exact zero_ne_one h₀
  exact ⟨hΩ,smul_ne_zero (by positivity) hΩ⟩

theorem actual_diagnostic_beta_normalized_is_reeb :
    ActualCoordinateReebFor diagnosticBeta (diagnosticNormalized diagnosticBeta) := by
  intro p
  let s : ℝ := (evalActualOne3 (diagnosticBeta p) (diagnosticVelocity p))⁻¹
  constructor
  · change yzCovector primitiveY primitiveZ p (s • diagnosticVelocity p) = 1
    rw [map_smul,smul_eq_mul]
    change (evalActualOne3 (diagnosticBeta p) (diagnosticVelocity p))⁻¹ *
      (evalActualOne3 (diagnosticBeta p) (diagnosticVelocity p)) = 1
    rw [actual_diagnostic_beta_positive_speed]
    exact inv_mul_cancel₀ (by positivity)
  · intro w
    rw [actual_diagnostic_beta_exterior_evaluation]
    change (1-(p 0)^2)*((s*0)*w 1-w 0*(s*(2*p 0))) +
      (-(2*p 0))*((s*0)*w 2-w 0*(s*(1-(p 0)^2))) = 0
    ring

def diagnosticWitnessX : X3 := ![1,0,0]

theorem actual_diagnostic_alpha_normalized_signed_failure :
    actualExteriorOne3 diagnosticAlpha diagnosticWitnessX
      ![diagnosticNormalized diagnosticAlpha diagnosticWitnessX,diagnosticWitnessX] = -1 := by
  have h : evalActualOne3 (diagnosticAlpha diagnosticWitnessX) (diagnosticVelocity diagnosticWitnessX) = 2 := by
    rw [actual_diagnostic_alpha_positive_speed]
    change 1+(1:ℝ)^2=2
    norm_num
  rw [actual_diagnostic_alpha_exterior_evaluation]
  change (evalActualOne3 (diagnosticAlpha diagnosticWitnessX) (diagnosticVelocity diagnosticWitnessX))⁻¹*0*0 -
    1*((evalActualOne3 (diagnosticAlpha diagnosticWitnessX) (diagnosticVelocity diagnosticWitnessX))⁻¹*(2*1)) = -1
  rw [h]
  norm_num

theorem actual_diagnostic_alpha_normalized_is_not_reeb :
    ¬ ActualCoordinateReebFor diagnosticAlpha (diagnosticNormalized diagnosticAlpha) := by
  intro h
  have h₀ := (h diagnosticWitnessX).2 diagnosticWitnessX
  rw [actual_diagnostic_alpha_normalized_signed_failure] at h₀
  norm_num at h₀

#print axioms actual_diagnostic_alpha_smooth
#print axioms actual_diagnostic_beta_smooth
#print axioms actual_diagnostic_beta_exterior_is_actual_volume_contraction
#print axioms actual_diagnostic_contact_top_form_coefficients
#print axioms actual_diagnostic_both_contact_top_forms_nonvanishing
#print axioms actual_diagnostic_beta_normalized_is_reeb
#print axioms actual_diagnostic_alpha_normalized_is_not_reeb
end CannasHarness.Smooth.Ch11OriginalPositiveCoordinate
