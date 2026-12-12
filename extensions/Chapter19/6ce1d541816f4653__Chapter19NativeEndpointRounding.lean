import CannasHarness.Chapter19EndpointCollarCutoff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Variation.Ch19NativeEndpointRounding
open Ch19EndpointCollarCutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- ACTUAL rounded competitor, not a presumed lossless concatenation.
Outside the endpoint collars it is eta; near each endpoint it is gamma. -/
def rounded (γ η : ℝ → E) (c d ε t : ℝ) : E :=
  γ t + collarCutoff c d ε t • (η t - γ t)

theorem rounded_eq_reference_left (γ η : ℝ → E) (c d ε t : ℝ) (hε : 0 < ε) (ht : t ≤ c + ε) :
    rounded γ η c d ε t = γ t := by
  rw [rounded, collarCutoff_zero_left c d ε t hε ht, zero_smul, add_zero]

theorem rounded_eq_reference_right (γ η : ℝ → E) (c d ε t : ℝ) (hε : 0 < ε) (ht : d - ε ≤ t) :
    rounded γ η c d ε t = γ t := by
  rw [rounded, collarCutoff_zero_right c d ε t hε ht, zero_smul, add_zero]

theorem rounded_eq_competitor_middle (γ η : ℝ → E) (c d ε t : ℝ) (hε : 0 < ε)
    (hl : c + 2 * ε ≤ t) (hr : t ≤ d - 2 * ε) : rounded γ η c d ε t = η t := by
  rw [rounded, collarCutoff_one_middle c d ε t hε hl hr, one_smul]
  abel

theorem rounded_eventually_reference_left (γ η : ℝ → E) (c d ε t : ℝ) (hε : 0 < ε) (ht : t ≤ c) :
    rounded γ η c d ε =ᶠ[𝓝 t] γ := by
  filter_upwards [collarCutoff_eventually_zero_left c d ε t hε ht] with x hx
  simp only [rounded, hx, zero_smul, add_zero]

theorem rounded_eventually_reference_right (γ η : ℝ → E) (c d ε t : ℝ) (hε : 0 < ε) (ht : d ≤ t) :
    rounded γ η c d ε =ᶠ[𝓝 t] γ := by
  filter_upwards [collarCutoff_eventually_zero_right c d ε t hε ht] with x hx
  simp only [rounded, hx, zero_smul, add_zero]

/-- Smoothness on the full ORIGINAL outer interval. Eta is only assumed
smooth on its OWN closed subinterval, and its exterior values may be
arbitrary. No endpoint derivative agreement or extension is input. -/
theorem rounded_smoothOn_outer (γ η : ℝ → E) (a b c d ε : ℝ) (hε : 0 < ε)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) :
    ContDiffOn ℝ ∞ (rounded γ η c d ε) (Icc a b) := by
  intro t ht
  by_cases hm : t ∈ Ioo c d
  · have hηat : ContDiffAt ℝ ∞ η t := (hη t (Ioo_subset_Icc_self hm)).contDiffAt
      (Icc_mem_nhds hm.1 hm.2)
    exact (hγ t ht).add (((collarCutoff_smooth c d ε).contDiffAt.contDiffWithinAt).smul
      (hηat.contDiffWithinAt.sub (hγ t ht)))
  · have heq : rounded γ η c d ε =ᶠ[𝓝 t] γ := by
      by_cases hl : t ≤ c
      · exact rounded_eventually_reference_left γ η c d ε t hε hl
      · have hr : d ≤ t := by simp only [mem_Ioo, not_and_or, not_lt] at hm; rcases hm with h|h; exact (hl h).elim; exact h
        exact rounded_eventually_reference_right γ η c d ε t hε hr
    exact (hγ t ht).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds) heq.eq_of_nhds

/-- Actual derivative of the constructed rounded curve WITHIN the
original closed subinterval, including its true one-sided endpoint jets. -/
theorem rounded_derivWithin (γ η : ℝ → E) (c d ε t : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) (ht : t ∈ Icc c d) :
    derivWithin (rounded γ η c d ε) (Icc c d) t =
      derivWithin γ (Icc c d) t +
        (collarCutoff c d ε t • (derivWithin η (Icc c d) t - derivWithin γ (Icc c d) t) +
          deriv (collarCutoff c d ε) t • (η t - γ t)) := by
  have hg := ((hγ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have he := ((hη.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hr := ((collarCutoff_smooth c d ε).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := Icc c d)
  exact (hg.add (hr.smul (he.sub hg))).derivWithin (uniqueDiffOn_Icc hcd t ht)

/-- Compactness yields actual common state-and-velocity bounds for two
smooth closed-interval paths; this is not an analytic bound premise. -/
theorem exists_common_C1_bound (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc c d,
      ‖γ t‖ ≤ C ∧ ‖η t‖ ≤ C ∧ ‖derivWithin γ (Icc c d) t‖ ≤ C ∧ ‖derivWithin η (Icc c d) t‖ ≤ C := by
  have hgc := hγ.continuousOn.prodMk (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) (by simp))
  have hec := hη.continuousOn.prodMk (hη.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) (by simp))
  obtain ⟨Cγ, hCγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  obtain ⟨Cη, hCη⟩ := isCompact_Icc.exists_bound_of_continuousOn hec
  refine ⟨max 1 (max Cγ Cη), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro t ht
  have hg := hCγ t ht
  have he := hCη t ht
  rw [Prod.norm_def] at hg he
  have hgC : Cγ ≤ max 1 (max Cγ Cη) := (le_max_left _ _).trans (le_max_right _ _)
  have heC : Cη ≤ max 1 (max Cγ Cη) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(max_le_iff.mp hg).1.trans hgC, (max_le_iff.mp he).1.trans heC,
    (max_le_iff.mp hg).2.trans hgC, (max_le_iff.mp he).2.trans heC⟩

/-- From genuine endpoint equality alone, the path difference is O of
distance to that endpoint. No derivative matching is needed. -/
theorem endpoint_difference_bound (γ η : ℝ → E) (c d C p t : ℝ)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d))
    (hgd : ∀ x ∈ Icc c d, ‖derivWithin γ (Icc c d) x‖ ≤ C)
    (hed : ∀ x ∈ Icc c d, ‖derivWithin η (Icc c d) x‖ ≤ C)
    (hp : p ∈ Icc c d) (ht : t ∈ Icc c d) (heq : η p = γ p) :
    ‖η t - γ t‖ ≤ 2 * C * ‖t - p‖ := by
  have hg := (convex_Icc c d).norm_image_sub_le_of_norm_derivWithin_le
    (hγ.differentiableOn (by simp)) hgd hp ht
  have he := (convex_Icc c d).norm_image_sub_le_of_norm_derivWithin_le
    (hη.differentiableOn (by simp)) hed hp ht
  have hid : η t - γ t = (η t - η p) - (γ t - γ p) := by rw [heq]; abel
  rw [hid]
  exact (norm_sub_le _ _).trans (by nlinarith)

/-- Native estimate explaining why rounding costs vanish: the apparent
1/epsilon in the cutoff derivative multiplies a genuine O(epsilon)
endpoint difference. Endpoint velocities may be COMPLETELY DIFFERENT. -/
theorem rounded_velocity_bound (γ η : ℝ → E) (c d ε C B t : ℝ)
    (hcd : c < d) (hε : 0 < ε) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbd : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d))
    (hgd : ∀ x ∈ Icc c d, ‖derivWithin γ (Icc c d) x‖ ≤ C)
    (hed : ∀ x ∈ Icc c d, ‖derivWithin η (Icc c d) x‖ ≤ C)
    (heqc : η c = γ c) (heqd : η d = γ d) (ht : t ∈ Icc c d) :
    ‖derivWithin (rounded γ η c d ε) (Icc c d) t‖ ≤ 3 * C + 8 * B * C := by
  have hρ : ‖collarCutoff c d ε t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (collarCutoff_bounds c d ε t).1]
    exact (collarCutoff_bounds c d ε t).2
  have hΔd : ‖derivWithin η (Icc c d) t - derivWithin γ (Icc c d) t‖ ≤ 2 * C :=
    (norm_sub_le _ _).trans (by linarith [hgd t ht, hed t ht])
  have hcross : ‖deriv (collarCutoff c d ε) t • (η t - γ t)‖ ≤ 8 * B * C := by
    have hnear (hsmall : ‖η t - γ t‖ ≤ 4 * C * ε) :
        ‖deriv (collarCutoff c d ε) t • (η t - γ t)‖ ≤ 8 * B * C := by
      rw [norm_smul]
      calc
        _ ≤ (2 * B / ε) * (4 * C * ε) := mul_le_mul
          (collarCutoff_deriv_bound B hB hbd c d ε t hε) hsmall (norm_nonneg _) (div_nonneg (mul_nonneg (by norm_num) hB) hε.le)
        _ = 8 * B * C := by field_simp; ring
    by_cases hl : t ≤ c + 2 * ε
    · apply hnear
      have h := endpoint_difference_bound γ η c d C c t hγ hη hgd hed (left_mem_Icc.mpr hcd.le) ht heqc
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at h
      nlinarith
    · by_cases hr : d - 2 * ε ≤ t
      · apply hnear
        have h := endpoint_difference_bound γ η c d C d t hγ hη hgd hed (right_mem_Icc.mpr hcd.le) ht heqd
        rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2)] at h
        nlinarith
      · rw [collarCutoff_deriv_zero_middle c d ε t hε (lt_of_not_ge hl) (lt_of_not_ge hr), zero_smul, norm_zero]
        positivity
  rw [rounded_derivWithin γ η c d ε t hcd hγ hη ht]
  calc
    _ ≤ ‖derivWithin γ (Icc c d) t‖ +
      (‖collarCutoff c d ε t • (derivWithin η (Icc c d) t - derivWithin γ (Icc c d) t)‖ +
      ‖deriv (collarCutoff c d ε) t • (η t - γ t)‖) := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ C + (1 * (2 * C) + 8 * B * C) := by
      rw [norm_smul]
      exact add_le_add (hgd t ht) (add_le_add (mul_le_mul hρ hΔd (norm_nonneg _) zero_le_one) hcross)
    _ = 3 * C + 8 * B * C := by ring

/-- Uniform compact phase-space bounds for the ACTUAL entire rounded
family, derived from smoothness and endpoint values only. -/
theorem exists_uniform_rounded_phase_bound (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d))
    (heqc : η c = γ c) (heqd : η d = γ d) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc c d,
      ‖rounded γ η c d ε t‖ ≤ R ∧ ‖derivWithin (rounded γ η c d ε) (Icc c d) t‖ ≤ R := by
  obtain ⟨C, hC, hb⟩ := exists_common_C1_bound γ η c d hcd hγ hη
  obtain ⟨B, hB, hbd⟩ := exists_transition_derivative_bound
  refine ⟨1 + 3 * C + 8 * B * C, by positivity, ?_⟩
  intro ε hε t ht
  have h0 : ‖rounded γ η c d ε t‖ ≤ 3 * C := by
    have hr : ‖collarCutoff c d ε t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (collarCutoff_bounds c d ε t).1]
      exact (collarCutoff_bounds c d ε t).2
    have hΔ : ‖η t - γ t‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [(hb t ht).1, (hb t ht).2.1])
    calc
      _ ≤ ‖γ t‖ + ‖collarCutoff c d ε t • (η t - γ t)‖ := norm_add_le _ _
      _ ≤ C + 1 * (2 * C) := by rw [norm_smul]; exact add_le_add (hb t ht).1 (mul_le_mul hr hΔ (norm_nonneg _) zero_le_one)
      _ = 3 * C := by ring
  have hv := rounded_velocity_bound γ η c d ε C B t hcd hε hC.le hB.le hbd hγ hη
    (fun x hx => (hb x hx).2.2.1) (fun x hx => (hb x hx).2.2.2) heqc heqd ht
  constructor <;> nlinarith [mul_nonneg hB.le hC.le]

#print axioms rounded_smoothOn_outer
#print axioms rounded_derivWithin
#print axioms exists_common_C1_bound
#print axioms endpoint_difference_bound
#print axioms rounded_velocity_bound
#print axioms exists_uniform_rounded_phase_bound
end CannasHarness.Variation.Ch19NativeEndpointRounding
