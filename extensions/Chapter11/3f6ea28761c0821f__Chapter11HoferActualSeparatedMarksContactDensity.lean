import CannasHarness.Chapter11HoferActualSeparatedMarksGaugeMargin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! True normalized source-circle speed and contact-action density
under the explicit compact gauge margin and the actual base
derivative/covector bounds. Neither the modulus nor a Hofer energy
bound is supplied by the fraction itself. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000

noncomputable section
namespace CannasHarness.Smooth.Ch11HoferActualSeparatedMarks

def actualHoferBoundaryFractionComplexDerivative (ρ : ℝ) (u η z : ℂ) : ℂ :=
  η * ((1 - (ρ : ℂ)^2) / (actualHoferMobiusDenominator ρ u z)^2)

theorem actual_hofer_fraction_has_literal_complex_derivative
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {u η z : ℂ}
    (hu : u ∈ actualHoferSourceCircle) (hz : z ∈ actualHoferSourceCircle) :
    HasDerivAt (actualHoferBoundaryFraction ρ u η)
      (actualHoferBoundaryFractionComplexDerivative ρ u η z) z := by
  have hNum : HasDerivAt (fun a : ℂ => a - (ρ : ℂ)*u) 1 z :=
    (hasDerivAt_id z).sub_const _
  have hDen : HasDerivAt (actualHoferMobiusDenominator ρ u)
      (-((ρ : ℂ)*star u)) z := by
    have hMul := (hasDerivAt_id z).const_mul ((ρ : ℂ)*star u)
    have h := (hasDerivAt_const z (1 : ℂ)).sub hMul
    change HasDerivAt (actualHoferMobiusDenominator ρ u)
      (0 - (ρ : ℂ)*star u*1) z at h
    rwa [mul_one,zero_sub] at h
  have h := (hNum.fun_div hDen (actual_hofer_fraction_denominator_ne_zero h0 h1 hu hz)).const_mul η
  refine h.congr_deriv ?_
  have hN : 1 * actualHoferMobiusDenominator ρ u z -
      (z-(ρ : ℂ)*u)*(-((ρ : ℂ)*star u)) = 1-(ρ : ℂ)^2 := by
    calc
      _ = 1 - (ρ : ℂ)^2*(u*star u) := by unfold actualHoferMobiusDenominator; ring
      _ = _ := by rw [actual_hofer_unit_mul_star u hu,mul_one]
  change η * ((1 * actualHoferMobiusDenominator ρ u z -
    (z-(ρ : ℂ)*u)*(-((ρ : ℂ)*star u))) / (actualHoferMobiusDenominator ρ u z)^2) = _
  rw [hN]
  rfl

theorem actual_hofer_fraction_true_derivative_uniform_in_margin
    {ρ c : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hc : 0 < c) (hM : c ≤ 1-ρ)
    {u η z : ℂ} (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (hz : z ∈ actualHoferSourceCircle) :
    ‖actualHoferBoundaryFractionComplexDerivative ρ u η z‖ ≤ 2/c := by
  have hd := actual_hofer_fraction_true_denominator_margin h0 hu hz
  have hD : (1-ρ)^2 ≤ ‖actualHoferMobiusDenominator ρ u z‖^2 :=
    (sq_le_sq₀ (sub_nonneg.mpr h1.le) (norm_nonneg _)).2 hd
  have hN : 0 ≤ 1 - ρ^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1.le) (by linarith only [h0] : 0 ≤ 1+ρ)]
  have hRe : ‖1 - (ρ : ℂ)^2‖ = 1-ρ^2 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN]
  rw [actualHoferBoundaryFractionComplexDerivative,norm_mul,show ‖η‖=1 from hη,one_mul,
    norm_div,norm_pow,hRe]
  calc
    _ ≤ (1-ρ^2)/(1-ρ)^2 :=
      div_le_div_of_nonneg_left hN (by positivity) hD
    _ = (1+ρ)/(1-ρ) := by
      have hn := (sub_pos.2 h1).ne'
      exact (div_eq_div_iff (pow_ne_zero _ hn) hn).2 (by ring)
    _ ≤ 2/(1-ρ) :=
      div_le_div_of_nonneg_right (by linarith only [h1]) (sub_nonneg.mpr h1.le)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hc hM

def actualHoferBoundaryAngle (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

theorem actual_hofer_boundary_angle_on_true_circle (t : ℝ) :
    actualHoferBoundaryAngle t ∈ actualHoferSourceCircle :=
  Complex.norm_exp_ofReal_mul_I t

theorem actual_hofer_boundary_angle_actual_derivative (t : ℝ) :
    HasDerivAt actualHoferBoundaryAngle (actualHoferBoundaryAngle t * Complex.I) t := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have he := h.mul_const Complex.I
  change HasDerivAt (fun y : ℝ => (y : ℂ)*Complex.I) (1*Complex.I) t at he
  rw [one_mul] at he
  exact he.cexp

def actualHoferReparametrizedBoundaryPoint (ρ : ℝ) (u η : ℂ) (t : ℝ) : ℂ :=
  actualHoferBoundaryFraction ρ u η (actualHoferBoundaryAngle t)

def actualHoferReparametrizedBoundaryVelocity (ρ : ℝ) (u η : ℂ) (t : ℝ) : ℂ :=
  actualHoferBoundaryFractionComplexDerivative ρ u η (actualHoferBoundaryAngle t) *
    (actualHoferBoundaryAngle t * Complex.I)

theorem actual_hofer_reparametrized_boundary_velocity_is_actual
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {u η : ℂ}
    (hu : u ∈ actualHoferSourceCircle) (t : ℝ) :
    HasDerivAt (actualHoferReparametrizedBoundaryPoint ρ u η)
      (actualHoferReparametrizedBoundaryVelocity ρ u η t) t := by
  have hF := (actual_hofer_fraction_has_literal_complex_derivative h0 h1
    (η := η) hu (actual_hofer_boundary_angle_on_true_circle t)).hasFDerivAt.restrictScalars ℝ
  have h := hF.comp_hasDerivAt t (actual_hofer_boundary_angle_actual_derivative t)
  refine h.congr_deriv ?_
  change (actualHoferBoundaryAngle t * Complex.I) *
    actualHoferBoundaryFractionComplexDerivative ρ u η (actualHoferBoundaryAngle t) =
      actualHoferReparametrizedBoundaryVelocity ρ u η t
  exact mul_comm _ _

theorem actual_hofer_reparametrized_boundary_velocity_uniform_bound
    {ρ c : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hc : 0 < c) (hM : c ≤ 1-ρ)
    {u η : ℂ} (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle) (t : ℝ) :
    ‖actualHoferReparametrizedBoundaryVelocity ρ u η t‖ ≤ 2/c := by
  change ‖actualHoferBoundaryFractionComplexDerivative ρ u η (actualHoferBoundaryAngle t) *
    (actualHoferBoundaryAngle t * Complex.I)‖ ≤ _
  rw [norm_mul,norm_mul,show ‖actualHoferBoundaryAngle t‖=1 from
    actual_hofer_boundary_angle_on_true_circle t,Complex.norm_I,mul_one,mul_one]
  exact actual_hofer_fraction_true_derivative_uniform_in_margin h0 h1 hc hM hu hη
    (actual_hofer_boundary_angle_on_true_circle t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualHoferReparametrizedContactDensity (f : ℂ → E) (α : E → E →L[ℝ] ℝ)
    (ρ : ℝ) (u η : ℂ) (t : ℝ) : ℝ :=
  α (f (actualHoferReparametrizedBoundaryPoint ρ u η t))
    (deriv (f ∘ actualHoferReparametrizedBoundaryPoint ρ u η) t)

theorem actual_hofer_true_contact_density_uniform_after_normalizing
    {ρ κ r δ G A : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hκ : 0 < κ) (hr : 0 < r)
    {u η : ℂ} (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (marks : Fin 3 → ℂ) (hM : ∀ i, marks i ∈ actualHoferSourceCircle)
    (hSep : ∀ ⦃i j : Fin 3⦄, i ≠ j → κ ≤ ‖marks i - marks j‖)
    (f : ℂ → E) (Df : ℂ → ℂ →L[ℝ] E) (α : E → E →L[ℝ] ℝ)
    (hMod : ∀ v ∈ actualHoferSourceCircle, ∀ w ∈ actualHoferSourceCircle,
      ‖v-w‖ < r → dist (f v) (f w) < δ)
    (hTarget : ∀ ⦃i j : Fin 3⦄, i ≠ j → δ ≤
      dist (f (actualHoferBoundaryFraction ρ u η (marks i)))
        (f (actualHoferBoundaryFraction ρ u η (marks j))))
    (hD : ∀ z ∈ actualHoferSourceCircle, HasFDerivAt f (Df z) z)
    (hG : ∀ z ∈ actualHoferSourceCircle, ‖Df z‖ ≤ G)
    (hA : ∀ z ∈ actualHoferSourceCircle, ‖α (f z)‖ ≤ A) (t : ℝ) :
    |actualHoferReparametrizedContactDensity f α ρ u η t| ≤
      2*A*G / actualHoferGaugeMargin κ r := by
  let c := actualHoferGaugeMargin κ r
  have hc : 0 < c := actual_hofer_gauge_margin_positive hκ hr
  have hMargin : c ≤ 1-ρ :=
    actual_hofer_separated_target_marks_force_mobius_compact_margin h0 h1 hκ hu hη
      marks hM hSep f hMod hTarget
  let w := actualHoferReparametrizedBoundaryPoint ρ u η t
  let v := actualHoferReparametrizedBoundaryVelocity ρ u η t
  have hw : w ∈ actualHoferSourceCircle :=
    actual_hofer_boundary_fraction_maps_true_circle h0 h1 hu hη
      (actual_hofer_boundary_angle_on_true_circle t)
  have hSpeed := (hD w hw).comp_hasDerivAt t
    (actual_hofer_reparametrized_boundary_velocity_is_actual h0 h1 hu t)
  change HasDerivAt (f ∘ actualHoferReparametrizedBoundaryPoint ρ u η) (Df w v) t at hSpeed
  have hv : ‖v‖ ≤ 2/c :=
    actual_hofer_reparametrized_boundary_velocity_uniform_bound h0 h1 hc hMargin hu hη t
  have ha0 : 0 ≤ A := (norm_nonneg (α (f w))).trans (hA w hw)
  change |α (f w) (deriv (f ∘ actualHoferReparametrizedBoundaryPoint ρ u η) t)| ≤ 2*A*G/c
  rw [hSpeed.deriv,← Real.norm_eq_abs]
  calc
    _ ≤ ‖α (f w)‖ * ‖Df w v‖ := (α (f w)).le_opNorm _
    _ ≤ A * (G*(2/c)) := by
      exact mul_le_mul (hA w hw) ((Df w).le_opNorm_of_le hv |>.trans
        (mul_le_mul_of_nonneg_right (hG w hw) (by positivity))) (norm_nonneg _) ha0
    _ = _ := by ring

#print axioms actual_hofer_fraction_has_literal_complex_derivative
#print axioms actual_hofer_fraction_true_derivative_uniform_in_margin
#print axioms actual_hofer_reparametrized_boundary_velocity_is_actual
#print axioms actual_hofer_reparametrized_boundary_velocity_uniform_bound
#print axioms actual_hofer_true_contact_density_uniform_after_normalizing

end CannasHarness.Smooth.Ch11HoferActualSeparatedMarks
