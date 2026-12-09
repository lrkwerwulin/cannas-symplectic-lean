import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

set_option autoImplicit false
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27SegmentTaylor

/-- Second-order Taylor along the real unit segment when the linear term is
zero, using the actual interval integral and two native derivative witnesses. -/
theorem unitSegment_quadratic_remainder
    (g p H : ℝ → ℝ)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (p t) t)
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt p (H t) t)
    (hp0 : p 0 = 0)
    (pi : IntervalIntegrable p volume 0 1)
    (hi : IntervalIntegrable H volume 0 1) :
    (∫ t in (0 : ℝ)..1, (1 - t) * H t) = g 1 - g 0 := by
  have hu (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have hne : (0 : ℝ) ≤ 1 := by norm_num
  have huv : ContinuousOn (fun t : ℝ ↦ 1 - t) (uIcc 0 1) :=
    (continuous_const.sub continuous_id).continuousOn
  have hv : ContinuousOn p (uIcc 0 1) := by
    rw [uIcc_of_le hne]
    exact fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ ↦ 1 - t) (u' := fun _ : ℝ ↦ -1) (v := p) (v' := H)
    huv hv (fun t _ ↦ hu t)
    (fun t ht ↦ hp t (Ioo_subset_Icc_self (by simpa only [min_eq_left hne, max_eq_right hne] using ht)))
    intervalIntegrable_const hi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (f' := p) (fun t ht ↦ hg t (by simpa only [uIcc_of_le hne] using ht)) pi
  simpa only [sub_self, zero_mul, sub_zero, hp0, neg_mul, one_mul,
    intervalIntegral.integral_neg, sub_neg_eq_add, zero_add, hftc] using hparts

end CannasHarness.Smooth.Ch27SegmentTaylor
