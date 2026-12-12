import CannasHarness.Chapter19NativeEndpointRounding
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19RoundingActionConvergence
open Ch19EndpointCollarCutoff Ch19NativeEndpointRounding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original coordinate action, with the TRUE derivative within the
original closed time interval, not a freely chosen velocity. -/
def lagrangianAlong (F : E × E → ℝ) (γ : ℝ → E) (c d t : ℝ) : ℝ :=
  F (γ t, derivWithin γ (Icc c d) t)

def nativeAction (F : E × E → ℝ) (γ : ℝ → E) (c d : ℝ) : ℝ :=
  ∫ t in c..d, lagrangianAlong F γ c d t

theorem lagrangianAlong_continuousOn (F : E × E → ℝ) (hF : Continuous F)
    (γ : ℝ → E) (c d : ℝ) (hcd : c < d) (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) :
    ContinuousOn (lagrangianAlong F γ c d) (Icc c d) :=
  hF.comp_continuousOn (hγ.continuousOn.prodMk (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) (by simp)))

/-- True equality with the competitor on an OPEN middle neighborhood,
so their actual within velocities there agree too. -/
theorem rounded_eventually_competitor_middle (γ η : ℝ → E) (c d ε t : ℝ) (hε : 0 < ε)
    (hl : c + 2 * ε < t) (hr : t < d - 2 * ε) : rounded γ η c d ε =ᶠ[𝓝 t] η := by
  filter_upwards [collarCutoff_eventually_one_middle c d ε t hε hl hr] with x hx
  simp only [rounded, hx, one_smul]
  abel

theorem rounded_lagrangian_middle (F : E × E → ℝ) (γ η : ℝ → E) (c d ε t : ℝ)
    (hε : 0 < ε) (hl : c + 2 * ε < t) (hr : t < d - 2 * ε) :
    lagrangianAlong F (rounded γ η c d ε) c d t = lagrangianAlong F η c d t := by
  have heq := rounded_eventually_competitor_middle γ η c d ε t hε hl hr
  rw [lagrangianAlong, lagrangianAlong, heq.eq_of_nhds, heq.derivWithin_eq_of_nhds]

variable [FiniteDimensional ℝ E]

/-- For the ACTUAL rounded family and any continuous Lagrangian, all
Lagrangian values are uniformly bounded in epsilon. The bound is derived
from actual compact phase-space control, NOT assumed as analytic data. -/
theorem exists_uniform_rounded_lagrangian_bound
    (F : E × E → ℝ) (hF : Continuous F) (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d))
    (heqc : η c = γ c) (heqd : η d = γ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc c d,
      ‖lagrangianAlong F (rounded γ η c d ε) c d t‖ ≤ M ∧ ‖lagrangianAlong F η c d t‖ ≤ M := by
  obtain ⟨R, hR, hb⟩ := exists_uniform_rounded_phase_bound γ η c d hcd hγ hη heqc heqd
  obtain ⟨C, hC, hbc⟩ := exists_common_C1_bound γ η c d hcd hγ hη
  let Q := max R C
  have hK : IsCompact (Metric.closedBall (0 : E) Q ×ˢ Metric.closedBall (0 : E) Q) :=
    (isCompact_closedBall (0 : E) Q).prod (isCompact_closedBall (0 : E) Q)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro ε hε t ht
  constructor
  · apply (hM _ ?_).trans (le_max_right _ _)
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hb ε hε t ht).1.trans (le_max_left _ _),
      by rw [Metric.mem_closedBall, dist_zero_right]; exact (hb ε hε t ht).2.trans (le_max_left _ _)⟩
  · apply (hM _ ?_).trans (le_max_right _ _)
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (hbc t ht).2.1.trans (le_max_right _ _),
      by rw [Metric.mem_closedBall, dist_zero_right]; exact (hbc t ht).2.2.2.trans (le_max_right _ _)⟩

/-- Explicit vanishing-loss estimate for the REAL action of the rounded
competitor: only the two shrinking endpoint collars contribute. No lossless
pasting, equal endpoint jets, or action-convergence premise is supplied. -/
theorem exists_actual_rounding_action_rate
    (F : E × E → ℝ) (hF : Continuous F) (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d))
    (heqc : η c = γ c) (heqd : η d = γ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → 4 * ε ≤ d - c →
      ‖nativeAction F (rounded γ η c d ε) c d - nativeAction F η c d‖ ≤ 8 * M * ε := by
  obtain ⟨M, hM, hbound⟩ := exists_uniform_rounded_lagrangian_bound F hF γ η c d hcd hγ hη heqc heqd
  refine ⟨M, hM, ?_⟩
  intro ε hε hsmall
  let l := c + 2 * ε
  let r := d - 2 * ε
  have hcl : c ≤ l := by dsimp [l]; linarith
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  have hrd : r ≤ d := by dsimp [r]; linarith
  have hround := rounded_smoothOn_outer γ η c d c d ε hε hγ hη
  let f := fun t => lagrangianAlong F (rounded γ η c d ε) c d t - lagrangianAlong F η c d t
  have hfc : ContinuousOn f (Icc c d) :=
    (lagrangianAlong_continuousOn F hF _ c d hcd hround).sub (lagrangianAlong_continuousOn F hF η c d hcd hη)
  have hsubint (x y : ℝ) (hxy : x ≤ y) (hcx : c ≤ x) (hyd : y ≤ d) : IntervalIntegrable f volume x y := by
    apply ContinuousOn.intervalIntegrable (hfc.mono ?_)
    rw [uIcc_of_le hxy]
    exact Icc_subset_Icc hcx hyd
  have hi0 := hsubint c l hcl le_rfl (hlr.trans hrd)
  have hi1 := hsubint l r hlr hcl hrd
  have hi2 := hsubint r d hrd (hcl.trans hlr) le_rfl
  have hmiddle : (∫ t in l..r, f t) = 0 := by
    calc
      _ = ∫ _t in l..r, (0 : ℝ) := intervalIntegral.integral_congr_Ioo_of_le hlr (by
        intro t ht
        change lagrangianAlong F (rounded γ η c d ε) c d t - lagrangianAlong F η c d t = 0
        rw [rounded_lagrangian_middle F γ η c d ε t hε ht.1 ht.2, sub_self])
      _ = 0 := by simp
  have hb0 : ∀ t ∈ Icc c d, ‖f t‖ ≤ 2 * M := by
    intro t ht
    exact (norm_sub_le _ _).trans (by linarith [(hbound ε hε t ht).1, (hbound ε hε t ht).2])
  have hn0 : ‖∫ t in c..l, f t‖ ≤ 4 * M * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M) (a := c) (b := l) (f := f) (by
      intro t ht
      rw [uIoc_of_le hcl] at ht
      exact hb0 t ⟨ht.1.le, ht.2.trans (hlr.trans hrd)⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hcl)] at h
    dsimp [l] at h ⊢
    nlinarith
  have hn2 : ‖∫ t in r..d, f t‖ ≤ 4 * M * ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * M) (a := r) (b := d) (f := f) (by
      intro t ht
      rw [uIoc_of_le hrd] at ht
      exact hb0 t ⟨(hcl.trans hlr).trans ht.1.le, ht.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hrd)] at h
    dsimp [r] at h ⊢
    nlinarith
  have hsum : (∫ t in c..d, f t) = (∫ t in c..l, f t) + (∫ t in l..r, f t) + (∫ t in r..d, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
      intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi1) hi2]
  have hdiff : nativeAction F (rounded γ η c d ε) c d - nativeAction F η c d = ∫ t in c..d, f t := by
    dsimp [nativeAction, f]
    have hgint : IntervalIntegrable (lagrangianAlong F (rounded γ η c d ε) c d) volume c d := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hcd.le]
      exact lagrangianAlong_continuousOn F hF _ c d hcd hround
    have heint : IntervalIntegrable (lagrangianAlong F η c d) volume c d := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hcd.le]
      exact lagrangianAlong_continuousOn F hF η c d hcd hη
    exact (intervalIntegral.integral_sub hgint heint).symm
  rw [hdiff, hsum, hmiddle, add_zero]
  exact (norm_add_le _ _).trans (by linarith)

/-- GENUINE action convergence of the explicitly constructed C-infinity
rounding, as its endpoint collars shrink to zero through positive widths. -/
theorem actual_rounding_action_tendsto
    (F : E × E → ℝ) (hF : Continuous F) (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d))
    (heqc : η c = γ c) (heqd : η d = γ d) :
    Tendsto (fun ε : ℝ => nativeAction F (rounded γ η c d ε) c d) (𝓝[>] 0) (𝓝 (nativeAction F η c d)) := by
  obtain ⟨M, hM, hrate⟩ := exists_actual_rounding_action_rate F hF γ η c d hcd hγ hη heqc heqd
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hrad : 0 < min ((d - c) / 4) (δ / (8 * M)) := by positivity
  filter_upwards [hpos, (eventually_lt_nhds hrad).filter_mono nhdsWithin_le_nhds] with ε hε hεrad
  have hsmall : 4 * ε ≤ d - c := by have h := lt_of_lt_of_le hεrad (min_le_left _ _); linarith
  have hδ' : 8 * M * ε < δ := by
    have h := (lt_div_iff₀ (show 0 < 8 * M by positivity)).mp (lt_of_lt_of_le hεrad (min_le_right _ _))
    nlinarith
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  exact (hrate ε hε hsmall).trans_lt hδ'

#print axioms lagrangianAlong_continuousOn
#print axioms rounded_lagrangian_middle
#print axioms exists_uniform_rounded_lagrangian_bound
#print axioms exists_actual_rounding_action_rate
#print axioms actual_rounding_action_tendsto
end CannasHarness.Variation.Ch19RoundingActionConvergence
