import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Variation.Ch19EndpointCollarCutoff

/-- An actual C-infinity cutoff, identically zero on an epsilon collar
of both endpoints and identically one away from the two 2epsilon collars.
No endpoint jets are assumed equal between the two paths to be rounded. -/
def collarCutoff (c d ε t : ℝ) : ℝ :=
  Real.smoothTransition ((t - c - ε) / ε) * Real.smoothTransition ((d - ε - t) / ε)

theorem collarCutoff_smooth (c d ε : ℝ) : ContDiff ℝ ∞ (collarCutoff c d ε) :=
  (Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const ε)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε))

theorem collarCutoff_bounds (c d ε t : ℝ) :
    0 ≤ collarCutoff c d ε t ∧ collarCutoff c d ε t ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem collarCutoff_zero_left (c d ε t : ℝ) (hε : 0 < ε) (ht : t ≤ c + ε) :
    collarCutoff c d ε t = 0 := by
  have hz : Real.smoothTransition ((t - c - ε) / ε) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  rw [collarCutoff, hz, zero_mul]

theorem collarCutoff_zero_right (c d ε t : ℝ) (hε : 0 < ε) (ht : d - ε ≤ t) :
    collarCutoff c d ε t = 0 := by
  have hz : Real.smoothTransition ((d - ε - t) / ε) = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  rw [collarCutoff, hz, mul_zero]

theorem collarCutoff_one_middle (c d ε t : ℝ) (hε : 0 < ε)
    (hl : c + 2 * ε ≤ t) (hr : t ≤ d - 2 * ε) : collarCutoff c d ε t = 1 := by
  have h0 : 1 ≤ (t - c - ε) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have h1 : 1 ≤ (d - ε - t) / ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [collarCutoff, Real.smoothTransition.one_of_one_le h0, Real.smoothTransition.one_of_one_le h1, one_mul]

theorem collarCutoff_eventually_zero_left (c d ε t : ℝ) (hε : 0 < ε) (ht : t ≤ c) :
    collarCutoff c d ε =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
  filter_upwards [gt_mem_nhds (show t < c + ε by linarith)] with x hx
  exact collarCutoff_zero_left c d ε x hε hx.le

theorem collarCutoff_eventually_zero_right (c d ε t : ℝ) (hε : 0 < ε) (ht : d ≤ t) :
    collarCutoff c d ε =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
  filter_upwards [lt_mem_nhds (show d - ε < t by linarith)] with x hx
  exact collarCutoff_zero_right c d ε x hε hx.le

theorem collarCutoff_eventually_one_middle (c d ε t : ℝ) (hε : 0 < ε)
    (hl : c + 2 * ε < t) (hr : t < d - 2 * ε) :
    collarCutoff c d ε =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
  filter_upwards [Ioo_mem_nhds hl hr] with x hx
  exact collarCutoff_one_middle c d ε x hε hx.1.le hx.2.le

theorem collarCutoff_deriv_zero_middle (c d ε t : ℝ) (hε : 0 < ε)
    (hl : c + 2 * ε < t) (hr : t < d - 2 * ε) : deriv (collarCutoff c d ε) t = 0 :=
  ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (collarCutoff_eventually_one_middle c d ε t hε hl hr)).deriv

/-- Actual smoothTransition derivative is globally bounded, by compactness
on [0,1] and its genuine constant exterior, not a supplied estimate. -/
theorem exists_transition_derivative_bound : ∃ B : ℝ, 0 < B ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_right _ _)
  · have hd : deriv Real.smoothTransition t = 0 := by
      by_cases h0 : t < 0
      · apply ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [gt_mem_nhds h0] with x hx
        exact Real.smoothTransition.zero_of_nonpos hx.le
      · have h1 : 1 < t := by simp only [mem_Icc, not_and_or, not_le] at ht; rcases ht with h|h; exact (h0 h).elim; exact h
        apply ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [lt_mem_nhds h1] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
    rw [hd, norm_zero]
    exact (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _)

theorem collarCutoff_hasDerivAt (c d ε t : ℝ) :
    HasDerivAt (collarCutoff c d ε)
      ((deriv Real.smoothTransition ((t - c - ε) / ε) / ε) * Real.smoothTransition ((d - ε - t) / ε) +
       Real.smoothTransition ((t - c - ε) / ε) * (-deriv Real.smoothTransition ((d - ε - t) / ε) / ε)) t := by
  have hs : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp)
  have hlinl : HasDerivAt (fun x : ℝ => (x - c - ε) / ε) (1 / ε) t :=
    (((hasDerivAt_id t).sub_const c).sub_const ε).div_const ε
  have hlinr : HasDerivAt (fun x : ℝ => (d - ε - x) / ε) (-1 / ε) t :=
    ((hasDerivAt_id t).const_sub (d - ε)).div_const ε
  have hl := (hs ((t - c - ε) / ε)).hasDerivAt.comp t hlinl
  have hr := (hs ((d - ε - t) / ε)).hasDerivAt.comp t hlinr
  convert! hl.mul hr using 1; simp only [Function.comp_apply]; ring

/-- Uniform scaled derivative control of the ACTUAL cutoff. B itself
will be obtained by the preceding native compactness proof. -/
theorem collarCutoff_deriv_bound (B : ℝ) (hB : 0 ≤ B)
    (hbd : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ B)
    (c d ε t : ℝ) (hε : 0 < ε) : ‖deriv (collarCutoff c d ε) t‖ ≤ 2 * B / ε := by
  rw [(collarCutoff_hasDerivAt c d ε t).deriv]
  have hl : ‖deriv Real.smoothTransition ((t - c - ε) / ε) / ε‖ ≤ B / ε := by
    rw [norm_div, Real.norm_eq_abs ε, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hbd _) hε.le
  have hr : ‖-deriv Real.smoothTransition ((d - ε - t) / ε) / ε‖ ≤ B / ε := by
    rw [norm_div, norm_neg, Real.norm_eq_abs ε, abs_of_pos hε]
    exact div_le_div_of_nonneg_right (hbd _) hε.le
  have hsl : ‖Real.smoothTransition ((t - c - ε) / ε)‖ ≤ 1 :=
    by rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hsr : ‖Real.smoothTransition ((d - ε - t) / ε)‖ ≤ 1 :=
    by rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  calc
    _ ≤ ‖deriv Real.smoothTransition ((t - c - ε) / ε) / ε * Real.smoothTransition ((d - ε - t) / ε)‖ +
        ‖Real.smoothTransition ((t - c - ε) / ε) * (-deriv Real.smoothTransition ((d - ε - t) / ε) / ε)‖ := norm_add_le _ _
    _ ≤ B / ε * 1 + 1 * (B / ε) := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hl hsr (norm_nonneg _) (div_nonneg hB hε.le))
        (mul_le_mul hsl hr (norm_nonneg _) zero_le_one)
    _ = 2 * B / ε := by ring

#print axioms collarCutoff_smooth
#print axioms collarCutoff_bounds
#print axioms collarCutoff_deriv_zero_middle
#print axioms exists_transition_derivative_bound
#print axioms collarCutoff_hasDerivAt
#print axioms collarCutoff_deriv_bound
end CannasHarness.Variation.Ch19EndpointCollarCutoff
