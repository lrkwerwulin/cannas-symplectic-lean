import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic

/-! Polar coordinates on the author's actual punctured complex two-space.
Multiplication by the actual complex scalar 2ⁿ becomes integer
translation of log radius and leaves genuine unit direction unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 165000
set_option synthInstance.maxHeartbeats 23000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualHopf

abbrev HopfComplexTwo := EuclideanSpace ℂ (Fin 2)
abbrev HopfPuncture := {z : HopfComplexTwo // z ≠ 0}
abbrev HopfUnitSphere := Metric.sphere (0 : HopfComplexTwo) 1

theorem hopfNorm_pos (z : HopfPuncture) : 0 < ‖z.1‖ := norm_pos_iff.mpr z.2

theorem hopfUnitSphere_norm (v : HopfUnitSphere) : ‖(v : HopfComplexTwo)‖ = 1 := by
  have h := v.2
  change dist (v : HopfComplexTwo) 0 = 1 at h
  rwa [dist_zero_right] at h

private theorem hopfNorm_of_nonneg_real_scalar (a : ℝ) (ha : 0 ≤ a) (z : HopfComplexTwo) :
    ‖(a : ℂ) • z‖ = a * ‖z‖ := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

theorem hopfLogTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

def hopfLogRadius (z : HopfPuncture) : ℝ := Real.log ‖z.1‖ / Real.log 2

def hopfUnitDirection (z : HopfPuncture) : HopfUnitSphere :=
  ⟨((‖z.1‖⁻¹ : ℝ) : ℂ) • z.1,by
    change dist (((‖z.1‖⁻¹ : ℝ) : ℂ) • z.1) 0 = 1
    rw [dist_zero_right,hopfNorm_of_nonneg_real_scalar _ (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hopfNorm_pos z).ne']⟩

theorem hopfLogRadius_continuous : Continuous hopfLogRadius := by
  have hn : Continuous (fun z : HopfPuncture => ‖z.1‖) :=
    continuous_norm.comp continuous_subtype_val
  exact (hn.log (fun z => (hopfNorm_pos z).ne')).div_const (Real.log 2)

theorem hopfUnitDirection_continuous : Continuous hopfUnitDirection := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp ((continuous_norm.comp continuous_subtype_val).inv₀
    (fun z : HopfPuncture => (hopfNorm_pos z).ne'))).smul continuous_subtype_val

def hopfFromLogRadius (p : ℝ × HopfUnitSphere) : HopfPuncture :=
  ⟨((Real.exp (p.1 * Real.log 2) : ℝ) : ℂ) • p.2.1,by
    apply norm_pos_iff.mp
    rw [hopfNorm_of_nonneg_real_scalar _ (Real.exp_pos _).le,hopfUnitSphere_norm,mul_one]
    exact Real.exp_pos _⟩

theorem hopfFromLogRadius_norm (p : ℝ × HopfUnitSphere) :
    ‖(hopfFromLogRadius p).1‖ = Real.exp (p.1 * Real.log 2) := by
  change ‖((Real.exp (p.1 * Real.log 2) : ℝ) : ℂ) • p.2.1‖ = _
  rw [hopfNorm_of_nonneg_real_scalar _ (Real.exp_pos _).le,hopfUnitSphere_norm,mul_one]

theorem hopfFromLogRadius_continuous : Continuous hopfFromLogRadius := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_fst.mul continuous_const))).smul
    (continuous_subtype_val.comp continuous_snd)

def hopfPolarHomeomorph : HopfPuncture ≃ₜ (ℝ × HopfUnitSphere) where
  toFun z := (hopfLogRadius z,hopfUnitDirection z)
  invFun := hopfFromLogRadius
  left_inv z := by
    apply Subtype.ext
    change ((Real.exp (Real.log ‖z.1‖ / Real.log 2 * Real.log 2) : ℝ) : ℂ) •
      (((‖z.1‖⁻¹ : ℝ) : ℂ) • z.1) = z.1
    rw [div_mul_cancel₀ _ hopfLogTwo_pos.ne',Real.exp_log (hopfNorm_pos z),
      smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (hopfNorm_pos z).ne',Complex.ofReal_one,one_smul]
  right_inv p := by
    apply Prod.ext
    · change Real.log ‖(hopfFromLogRadius p).1‖ / Real.log 2 = p.1
      rw [hopfFromLogRadius_norm,Real.log_exp,mul_div_cancel_right₀ _ hopfLogTwo_pos.ne']
    · apply Subtype.ext
      change ((‖(hopfFromLogRadius p).1‖⁻¹ : ℝ) : ℂ) •
        (((Real.exp (p.1 * Real.log 2) : ℝ) : ℂ) • p.2.1) = p.2.1
      rw [hopfFromLogRadius_norm,smul_smul,← Complex.ofReal_mul,
        inv_mul_cancel₀ (Real.exp_pos _).ne',Complex.ofReal_one,one_smul]
  continuous_toFun := hopfLogRadius_continuous.prodMk hopfUnitDirection_continuous
  continuous_invFun := hopfFromLogRadius_continuous

private theorem hopfTwo_zpow_pos (n : ℤ) : 0 < (2 : ℝ)^n := zpow_pos (by norm_num) n

def hopfDilation (n : ℤ) (z : HopfPuncture) : HopfPuncture :=
  ⟨(((2 : ℝ)^n : ℝ) : ℂ) • z.1,by
    apply norm_pos_iff.mp
    rw [hopfNorm_of_nonneg_real_scalar _ (hopfTwo_zpow_pos n).le]
    exact mul_pos (hopfTwo_zpow_pos n) (hopfNorm_pos z)⟩

theorem hopfDilation_original_complex_scalar (n : ℤ) (z : HopfPuncture) :
    (hopfDilation n z).1 = (2 : ℂ)^n • z.1 := by
  change (((2:ℝ)^n : ℝ) : ℂ) • z.1 = _
  rw [Complex.ofReal_zpow]
  norm_num

theorem hopfDilation_zero (z : HopfPuncture) : hopfDilation 0 z = z := by
  apply Subtype.ext
  rw [hopfDilation_original_complex_scalar,zpow_zero,one_smul]

theorem hopfDilation_add (m n : ℤ) (z : HopfPuncture) :
    hopfDilation (m+n) z = hopfDilation m (hopfDilation n z) := by
  apply Subtype.ext
  rw [hopfDilation_original_complex_scalar,hopfDilation_original_complex_scalar,
    hopfDilation_original_complex_scalar,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0),mul_smul]

theorem hopfDilation_norm (n : ℤ) (z : HopfPuncture) : ‖(hopfDilation n z).1‖ = (2 : ℝ)^n * ‖z.1‖ :=
  hopfNorm_of_nonneg_real_scalar _ (hopfTwo_zpow_pos n).le _

theorem hopfDilation_logRadius (n : ℤ) (z : HopfPuncture) :
    hopfLogRadius (hopfDilation n z) = hopfLogRadius z + (n:ℝ) := by
  unfold hopfLogRadius
  rw [hopfDilation_norm,Real.log_mul (hopfTwo_zpow_pos n).ne' (hopfNorm_pos z).ne',
    Real.log_zpow,add_div,mul_div_cancel_right₀ _ hopfLogTwo_pos.ne',add_comm]

theorem hopfDilation_direction (n : ℤ) (z : HopfPuncture) :
    hopfUnitDirection (hopfDilation n z) = hopfUnitDirection z := by
  apply Subtype.ext
  have h := hopfDilation_norm n z
  change ((‖(hopfDilation n z).1‖⁻¹ : ℝ) : ℂ) • ((((2:ℝ)^n : ℝ) : ℂ) • z.1) =
    ((‖z.1‖⁻¹ : ℝ) : ℂ) • z.1
  rw [h,smul_smul,← Complex.ofReal_mul]
  have hc : (((2:ℝ)^n * ‖z.1‖)⁻¹ * (2:ℝ)^n) = ‖z.1‖⁻¹ := by
    field_simp [(hopfTwo_zpow_pos n).ne',(hopfNorm_pos z).ne']
  rw [hc]

theorem hopfPolarHomeomorph_original_dilation (n : ℤ) (z : HopfPuncture) :
    hopfPolarHomeomorph (hopfDilation n z) =
      (hopfLogRadius z + (n:ℝ),hopfUnitDirection z) :=
  Prod.ext (hopfDilation_logRadius n z) (hopfDilation_direction n z)

#print axioms hopfPolarHomeomorph
#print axioms hopfDilation_original_complex_scalar
#print axioms hopfDilation_add
#print axioms hopfDilation_norm
#print axioms hopfDilation_logRadius
#print axioms hopfDilation_direction
#print axioms hopfPolarHomeomorph_original_dilation

end CannasHarness.Ch17ActualHopf
