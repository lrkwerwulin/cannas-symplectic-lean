import CannasHarness.CodexAIGCChapter27AveragedNormalForm

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch27AverageLipschitz
open Ch27SymmetricDualForms Ch27AveragedNormalForm

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "SF" => (symmetricForms V : Type _)

omit [NormedSpace ℝ E] in
theorem segment_norm_contract (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (x y : E × V) : ‖(x.1, t • x.2) - (y.1, t • y.2)‖ ≤ ‖x - y‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_mk, ← smul_sub, norm_smul, Real.norm_of_nonneg ht₀]
  exact max_le (norm_fst_le (x - y))
    ((mul_le_mul_of_nonneg_right ht₁ (norm_nonneg _)).trans
      (by simpa only [one_mul, Prod.snd_sub] using norm_snd_le (x - y)))

omit [NormedSpace ℝ E] in
theorem normalAverage_norm_sub_le
    (H : E × V → SF) (u : E) (r L : ℝ) (hL : 0 ≤ L)
    (hH : ∀ x ∈ Metric.ball (u, 0) r, ∀ y ∈ Metric.ball (u, 0) r,
      ‖H x - H y‖ ≤ L * ‖x - y‖)
    (x y : E × V) (hx : x ∈ Metric.ball (u, 0) r) (hy : y ∈ Metric.ball (u, 0) r)
    (hix : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • H (x.1, t • x.2)) volume 0 1)
    (hiy : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • H (y.1, t • y.2)) volume 0 1) :
    ‖normalAverage H x.1 x.2 - normalAverage H y.1 y.2‖ ≤ L * ‖x - y‖ := by
  unfold normalAverage
  rw [← intervalIntegral.integral_sub hix hiy]
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(1 - t) • H (x.1, t • x.2) - (1 - t) • H (y.1, t • y.2)‖ ≤
        L * ‖x - y‖ := by
    intro t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have mx : (x.1, t • x.2) ∈ Metric.ball (u, 0) r := by
      apply mem_ball_iff_norm.mpr
      have hh := segment_norm_contract t ht.1.le ht.2 x (u, (0 : V))
      exact (by simpa only [smul_zero] using hh.trans_lt (mem_ball_iff_norm.mp hx))
    have my : (y.1, t • y.2) ∈ Metric.ball (u, 0) r := by
      apply mem_ball_iff_norm.mpr
      have hh := segment_norm_contract t ht.1.le ht.2 y (u, (0 : V))
      exact (by simpa only [smul_zero] using hh.trans_lt (mem_ball_iff_norm.mp hy))
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    calc
      _ ≤ ‖H (x.1, t • x.2) - H (y.1, t • y.2)‖ := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (show 1 - t ≤ 1 by linarith [ht.1.le])
            (norm_nonneg (H (x.1, t • x.2) - H (y.1, t • y.2))))
      _ ≤ L * ‖(x.1, t • x.2) - (y.1, t • y.2)‖ := hH _ mx _ my
      _ ≤ _ := mul_le_mul_of_nonneg_left (segment_norm_contract t ht.1.le ht.2 x y) hL
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  simpa only [sub_zero, abs_one, mul_one] using hh

end CannasHarness.Smooth.Ch27AverageLipschitz
