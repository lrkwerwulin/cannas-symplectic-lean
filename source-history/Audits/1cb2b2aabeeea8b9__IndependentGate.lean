import CannasHarness.Chapter19RoundingActionConvergence
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
open CannasHarness.Variation
open Ch19EndpointCollarCutoff Ch19NativeEndpointRounding Ch19RoundingActionConvergence
namespace IndependentGate

theorem raw_cutoff_Cinfinity (c d ε : ℝ) : ContDiff ℝ ∞ (collarCutoff c d ε) := collarCutoff_smooth c d ε

theorem raw_actual_cutoff_collars (c d ε : ℝ) (hε : 0 < ε) :
    (∀ t ≤ c + ε, collarCutoff c d ε t = 0) ∧
    (∀ t, d - ε ≤ t → collarCutoff c d ε t = 0) :=
  ⟨fun t ht => collarCutoff_zero_left c d ε t hε ht, fun t ht => collarCutoff_zero_right c d ε t hε ht⟩

theorem raw_actual_cutoff_middle (c d ε t : ℝ) (hε : 0 < ε)
    (hl : c + 2 * ε ≤ t) (hr : t ≤ d - 2 * ε) : collarCutoff c d ε t = 1 :=
  collarCutoff_one_middle c d ε t hε hl hr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_true_endpoint_jets (γ η : ℝ → E) (c d ε : ℝ) (hε : 0 < ε) :
    (rounded γ η c d ε =ᶠ[𝓝 c] γ) ∧ (rounded γ η c d ε =ᶠ[𝓝 d] γ) :=
  ⟨rounded_eventually_reference_left γ η c d ε c hε le_rfl,
   rounded_eventually_reference_right γ η c d ε d hε le_rfl⟩

theorem raw_smooth_outer_without_eta_exterior (γ η : ℝ → E) (a b c d ε : ℝ) (hε : 0 < ε)
    (hγ : ContDiffOn ℝ ∞ γ (Icc a b)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) :
    ContDiffOn ℝ ∞ (rounded γ η c d ε) (Icc a b) := rounded_smoothOn_outer γ η a b c d ε hε hγ hη

theorem raw_outer_endpoints (γ η : ℝ → E) (a b c d ε : ℝ) (hac : a ≤ c) (hdb : d ≤ b) (hε : 0 < ε) :
    rounded γ η c d ε a = γ a ∧ rounded γ η c d ε b = γ b :=
  ⟨rounded_eq_reference_left γ η c d ε a hε (by linarith),
   rounded_eq_reference_right γ η c d ε b hε (by linarith)⟩

theorem raw_actual_closed_velocity (γ η : ℝ → E) (c d ε t : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) (ht : t ∈ Icc c d) :
    derivWithin (rounded γ η c d ε) (Icc c d) t = derivWithin γ (Icc c d) t +
      (collarCutoff c d ε t • (derivWithin η (Icc c d) t - derivWithin γ (Icc c d) t) +
        deriv (collarCutoff c d ε) t • (η t - γ t)) :=
  rounded_derivWithin γ η c d ε t hcd hγ hη ht

theorem raw_derived_uniform_phase (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) (hc : η c = γ c) (hd : η d = γ d) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc c d,
      ‖rounded γ η c d ε t‖ ≤ R ∧ ‖derivWithin (rounded γ η c d ε) (Icc c d) t‖ ≤ R :=
  exists_uniform_rounded_phase_bound γ η c d hcd hγ hη hc hd

variable [FiniteDimensional ℝ E]

theorem raw_derived_action_rate (F : E × E → ℝ) (hF : Continuous F) (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) (hc : η c = γ c) (hd : η d = γ d) :
    ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → 4 * ε ≤ d - c →
      ‖nativeAction F (rounded γ η c d ε) c d - nativeAction F η c d‖ ≤ 8 * M * ε :=
  exists_actual_rounding_action_rate F hF γ η c d hcd hγ hη hc hd

theorem raw_true_action_limit (F : E × E → ℝ) (hF : Continuous F) (γ η : ℝ → E) (c d : ℝ) (hcd : c < d)
    (hγ : ContDiffOn ℝ ∞ γ (Icc c d)) (hη : ContDiffOn ℝ ∞ η (Icc c d)) (hc : η c = γ c) (hd : η d = γ d) :
    Tendsto (fun ε : ℝ => nativeAction F (rounded γ η c d ε) c d) (𝓝[>] 0) (𝓝 (nativeAction F η c d)) :=
  actual_rounding_action_tendsto F hF γ η c d hcd hγ hη hc hd

/-- No hidden equal-endpoint-velocity hypothesis: the reference is zero,
while eta(t)=t(1-t) has endpoint velocities 1 and -1. -/
theorem raw_mismatched_endpoint_velocities :
    derivWithin (fun t : ℝ => t * (1 - t)) (Icc (0 : ℝ) 1) 0 = 1 ∧
    derivWithin (fun t : ℝ => t * (1 - t)) (Icc (0 : ℝ) 1) 1 = -1 := by
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * t) t := by
    convert! (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1) using 1; simp only [id_eq]; ring
  constructor
  · have hv := (h 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by norm_num))
    norm_num at hv
    exact hv
  · have hv := (h 1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (by norm_num))
    norm_num at hv
    exact hv

theorem raw_mismatched_velocities_still_action_converges :
    Tendsto (fun ε : ℝ => nativeAction (fun p : ℝ × ℝ => p.2 ^ 2)
      (rounded (fun _ : ℝ => (0 : ℝ)) (fun t : ℝ => t * (1 - t)) 0 1 ε) 0 1)
      (𝓝[>] 0) (𝓝 (nativeAction (fun p : ℝ × ℝ => p.2 ^ 2) (fun t : ℝ => t * (1 - t)) 0 1)) := by
  apply actual_rounding_action_tendsto _ (continuous_snd.pow 2) _ _ 0 1 zero_lt_one
  · exact contDiff_const.contDiffOn
  · exact (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  · norm_num
  · norm_num

#print axioms raw_cutoff_Cinfinity
#print axioms raw_actual_cutoff_collars
#print axioms raw_actual_cutoff_middle
#print axioms raw_true_endpoint_jets
#print axioms raw_smooth_outer_without_eta_exterior
#print axioms raw_outer_endpoints
#print axioms raw_actual_closed_velocity
#print axioms raw_derived_uniform_phase
#print axioms raw_derived_action_rate
#print axioms raw_true_action_limit
#print axioms raw_mismatched_endpoint_velocities
#print axioms raw_mismatched_velocities_still_action_converges
end IndependentGate
