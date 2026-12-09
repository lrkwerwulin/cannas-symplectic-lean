import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Homework 12 item 6, PDF105:b011–b012: actual Lebesgue integral
of the affine density. This file does not claim a global manifold integral. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace CannasHarness.Smooth.Ch16CP1ChartIntegral

private def radialPrimitive (r : ℝ) : ℝ := (-1/2 : ℝ) * (r^2 + 1)⁻¹

private def radialDensity (r : ℝ) : ℝ := r * ((r^2 + 1)^2)⁻¹

private theorem radialPrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt radialPrimitive (radialDensity r) r := by
  have h : HasDerivAt (fun x : ℝ => x^2+1) (2*r) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
  have h₀ : r^2 + 1 ≠ 0 := by positivity
  have heq : ((-1/2 : ℝ) * (-(2*r) / (r^2+1)^2)) = radialDensity r := by
    unfold radialDensity
    rw [div_eq_mul_inv]
    ring
  rw [← heq]
  exact (h.inv h₀).const_mul (-1/2 : ℝ)

private theorem radialPrimitive_tendsto : Tendsto radialPrimitive atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^2 + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h' : Tendsto (fun x : ℝ => (x^2 + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h
  change Tendsto (fun x : ℝ => (-1/2 : ℝ) * (x^2 + 1)⁻¹) atTop (𝓝 0)
  simpa only [mul_zero] using h'.const_mul (-1/2 : ℝ)

theorem integral_radialDensity :
    (∫ r in Ioi (0 : ℝ), radialDensity r) = 1/2 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => radialPrimitive_hasDerivAt x)
    (fun x hx => mul_nonneg (le_of_lt hx) (by positivity)) radialPrimitive_tendsto]
  norm_num [radialPrimitive]

/-- Actual planar integral of the affine Fubini--Study density. -/
theorem integral_affineDensity_plane :
    (∫ p : ℝ × ℝ, (((p.1^2 + p.2^2 + 1)^2)⁻¹)) = Real.pi := by
  calc
    _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, radialDensity p.1 := by
      rw [← integral_comp_polarCoord_symm, polarCoord_target]
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p _
      dsimp only
      rw [smul_eq_mul]
      unfold radialDensity
      have h : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1^2 := by
        change (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 = p.1^2
        linear_combination p.1^2 * Real.cos_sq_add_sin_sq p.2
      rw [h]
    _ = (∫ r in Ioi (0 : ℝ), radialDensity r) * (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
      rw [← setIntegral_prod_mul, Measure.volume_eq_prod]
      simp only [mul_one]
    _ = Real.pi := by
      rw [integral_radialDensity]
      simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_real_Ioo_of_le (a := -Real.pi) (b := Real.pi) (by linarith [Real.pi_nonneg]),
        sub_neg_eq_add, smul_eq_mul, mul_one]
      ring

#print axioms integral_radialDensity
#print axioms integral_affineDensity_plane

end CannasHarness.Smooth.Ch16CP1ChartIntegral
