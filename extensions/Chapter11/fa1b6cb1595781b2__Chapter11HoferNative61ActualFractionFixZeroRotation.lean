import CannasHarness.Chapter11HoferNative61ActualFractionBoundaryExtension

/-! A genuine complex-linear fraction fixing the origin and preserving
the unit circle is literally a unit rotation. The real and imaginary
cross terms of its denominator are tested at the actual four marks
1, -1, i, -i separately. No Schwarz lemma or reversed convention. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Complex Function
namespace CannasHarness.Smooth.Ch11HoferNativeBubble

theorem native_hofer_61_actual_four_cardinal_moduli_force_denominator_constant
    {c e : ℂ} (hE : e≠0)
    (hR : Complex.normSq (c+e)=Complex.normSq (-c+e))
    (hI : Complex.normSq (c*Complex.I+e)=Complex.normSq (-(c*Complex.I)+e)) :
    c=0 := by
  have h₁ : c.re*e.re+c.im*e.im=0 := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im] at hR
    nlinarith only [hR]
  have h₂ : c.im*e.re-c.re*e.im=0 := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub,add_zero] at hI
    nlinarith only [hI]
  have hZero : c*star e=0 := by
    apply Complex.ext
    · simpa only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.zero_re,mul_neg,sub_neg_eq_add] using h₁
    · simpa only [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
        Complex.zero_im,mul_neg,neg_add_eq_sub] using h₂
  have hE' : star e≠0 := fun h=>hE (by simpa only [star_star,star_zero] using congrArg star h)
  exact (mul_eq_zero.mp hZero).resolve_right hE'

theorem native_hofer_61_actual_fraction_fixing_zero_is_unit_rotation
    {a b c e : ℂ}
    (hP : ∀ z∈nativeHofer61ComplexClosedDisk,c*z+e≠0)
    (h0 : nativeHofer61ComplexFraction a b c e 0=0)
    (hS : MapsTo (nativeHofer61ComplexFraction a b c e) nativeHofer61ComplexBoundary nativeHofer61ComplexBoundary) :
    b=0 ∧ c=0 ∧ ‖a/e‖=1 ∧ ∀ z : ℂ,nativeHofer61ComplexFraction a b c e z=(a/e)*z := by
  have h0K : (0:ℂ)∈nativeHofer61ComplexClosedDisk := by change ‖(0:ℂ)‖≤1; simp
  have hE : e≠0 := by simpa only [mul_zero,zero_add] using hP 0 h0K
  have hb : b=0 := by
    change (a*(0:ℂ)+b)/(c*(0:ℂ)+e)=0 at h0
    rw [mul_zero,zero_add,mul_zero,zero_add] at h0
    exact (div_eq_zero_iff.mp h0).resolve_right hE
  subst b
  have hDen (z : ℂ) (hz : ‖z‖=1) : Complex.normSq (c*z+e)=‖a‖^2 := by
    have hD : c*z+e≠0 := hP z (show z∈nativeHofer61ComplexClosedDisk from hz.le)
    have hF := hS (show z∈nativeHofer61ComplexBoundary from hz)
    change ‖(a*z+0)/(c*z+e)‖=1 at hF
    rw [add_zero,norm_div,norm_mul,hz,mul_one] at hF
    have hEq : ‖a‖=‖c*z+e‖ := by
      have H := (div_eq_iff (norm_pos_iff.mpr hD).ne').mp hF
      simpa only [one_mul] using H
    rw [←Complex.sq_norm,←hEq]
  have hR₁ : Complex.normSq (c+e)=‖a‖^2 := by simpa only [mul_one] using hDen 1 norm_one
  have hR₂ : Complex.normSq (-c+e)=‖a‖^2 := by
    simpa only [mul_neg,mul_one] using hDen (-1) (by simpa only [norm_neg] using (norm_one : ‖(1:ℂ)‖=1))
  have hI₁ := hDen Complex.I Complex.norm_I
  have hI₂ : Complex.normSq (-(c*Complex.I)+e)=‖a‖^2 := by
    simpa only [mul_neg] using hDen (-Complex.I) (by simpa only [norm_neg] using Complex.norm_I)
  have hc := native_hofer_61_actual_four_cardinal_moduli_force_denominator_constant hE
    (hR₁.trans hR₂.symm) (hI₁.trans hI₂.symm)
  subst c
  have hUnit : ‖a/e‖=1 := by
    have h := hS (show (1:ℂ)∈nativeHofer61ComplexBoundary from norm_one)
    simpa only [nativeHofer61ComplexBoundary,Set.mem_setOf_eq,nativeHofer61ComplexFraction,
      mul_one,add_zero,zero_add] using h
  refine ⟨rfl,rfl,hUnit,?_⟩
  intro z
  simp only [nativeHofer61ComplexFraction,add_zero,zero_mul,zero_add,div_eq_mul_inv]
  ring

#print axioms native_hofer_61_actual_four_cardinal_moduli_force_denominator_constant
#print axioms native_hofer_61_actual_fraction_fixing_zero_is_unit_rotation
end CannasHarness.Smooth.Ch11HoferNativeBubble
