import CannasHarness.Chapter22ActualRoundMomentImage
import Mathlib.Analysis.Complex.Circle

/-! On the original complex Euclidean space, the maximizer/endpoint is
the only critical point, also the only fixed point of the actual scalar
circle action. The old regularity on the unit sphere is not recounted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch22RoundImage
open Ch26HW20Hopf
local notation "V" n => RoundC n

theorem roundMoment_derivative (n : ℕ) (c : ℝ) (z u : V n) :
    fderiv ℝ (roundMoment n c) z u = -(inner ℂ z u).re := by
  have h : HasFDerivAt (roundMoment n c) ((-(1/2) : ℝ) • bookSquareNormD z) z :=
    ((bookSquareNorm_hasFDerivAt z).const_mul (-(1/2))).add_const c
  rw [h.fderiv,smul_apply,smul_eq_mul,bookSquareNormD_apply]
  ring

theorem roundMoment_derivative_on_radius (n : ℕ) (c : ℝ) (z : V n) :
    fderiv ℝ (roundMoment n c) z z = -(‖z‖^2) := by
  rw [roundMoment_derivative]
  have hr : (inner ℂ z z).re = ‖z‖^2 := by
    simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) z)
  rw [hr]

theorem roundMoment_critical_iff (n : ℕ) (c : ℝ) (z : V n) :
    fderiv ℝ (roundMoment n c) z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hz := (roundMoment_derivative_on_radius n c z)
    rw [h,zero_apply] at hz
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  · rintro rfl
    ext u
    rw [roundMoment_derivative,inner_zero_left,Complex.zero_re,neg_zero,
      zero_apply]

theorem roundMoment_surjective_derivative_iff (n : ℕ) (c : ℝ) (z : V n) :
    Function.Surjective (fderiv ℝ (roundMoment n c) z) ↔ z ≠ 0 := by
  constructor
  · rintro hs rfl
    obtain ⟨u,hu⟩ := hs 1
    rw [(roundMoment_critical_iff n c 0).mpr rfl,zero_apply] at hu
    exact zero_ne_one hu
  · intro hz r
    have hden : -(‖z‖^2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
    refine ⟨(r / (-(‖z‖^2))) • z,?_⟩
    rw [map_smul,roundMoment_derivative_on_radius,smul_eq_mul,div_mul_cancel₀ r hden]

theorem roundMoment_critical_values (n : ℕ) (c : ℝ) :
    (roundMoment n c) '' {z | fderiv ℝ (roundMoment n c) z = 0} = {c} := by
  ext η
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ((roundMoment_critical_iff n c z).mp hz) ▸ roundMoment_at_zero n c
  · intro h
    change η = c at h
    subst η
    exact ⟨0,(roundMoment_critical_iff n c 0).mpr rfl,roundMoment_at_zero n c⟩

theorem roundMoment_regular_value_iff (n : ℕ) (c η : ℝ) :
    (∀ z : V n, roundMoment n c z = η →
      Function.Surjective (fderiv ℝ (roundMoment n c) z)) ↔ η ≠ c := by
  constructor
  · intro h he
    subst η
    exact (roundMoment_surjective_derivative_iff n c 0).mp
      (h 0 (roundMoment_at_zero n c)) rfl
  · intro h z hη
    apply (roundMoment_surjective_derivative_iff n c z).2
    rintro rfl
    exact h (hη.symm.trans (roundMoment_at_zero n c))

theorem attained_regular_value_iff (n : ℕ) (c η : ℝ) :
    (η ∈ Set.range (roundMoment n c) ∧ ∀ z : V n, roundMoment n c z = η →
      Function.Surjective (fderiv ℝ (roundMoment n c) z)) ↔ η < c := by
  rw [roundMoment_range,Set.mem_Iic,roundMoment_regular_value_iff,lt_iff_le_and_ne]

theorem roundMoment_invariant (n : ℕ) (c : ℝ) (g : Circle) (z : V n) :
    roundMoment n c (g • z) = roundMoment n c z := by
  simp only [roundMoment,bookSquareNorm,Circle.norm_smul]

theorem scalarCircleFixed_iff (n : ℕ) (z : V n) :
    (∀ g : Circle, g • z = z) ↔ z = 0 := by
  constructor
  · intro h
    let g : Circle := ⟨(-1 : ℂ),by
      change (-1:ℂ) ∈ sphere (0:ℂ) 1
      rw [mem_sphere_zero_iff_norm,norm_neg,norm_one]⟩
    have hh : -z = z := by simpa only [Circle.smul_def, show (g : ℂ) = -1 from rfl,
      neg_one_smul] using h g
    have htwo : (2 : ℂ) • z = 0 := by
      rw [two_smul]
      exact (congrArg (fun w : V n => w + z) hh.symm).trans (neg_add_cancel z)
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  · rintro rfl g
    exact smul_zero g

theorem critical_iff_scalarCircleFixed (n : ℕ) (c : ℝ) (z : V n) :
    fderiv ℝ (roundMoment n c) z = 0 ↔ ∀ g : Circle, g • z = z :=
  (roundMoment_critical_iff n c z).trans (scalarCircleFixed_iff n z).symm

#print axioms roundMoment_derivative
#print axioms roundMoment_derivative_on_radius
#print axioms roundMoment_critical_iff
#print axioms roundMoment_surjective_derivative_iff
#print axioms roundMoment_critical_values
#print axioms roundMoment_regular_value_iff
#print axioms attained_regular_value_iff
#print axioms roundMoment_invariant
#print axioms scalarCircleFixed_iff
#print axioms critical_iff_scalarCircleFixed
end CannasHarness.Smooth.Ch22RoundImage
