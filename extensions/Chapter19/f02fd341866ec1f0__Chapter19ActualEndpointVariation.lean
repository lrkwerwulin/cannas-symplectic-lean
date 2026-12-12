import CannasHarness.CodexAIGCUnnumbered19FirstVariation
import Mathlib.Topology.MetricSpace.Thickening
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CannasHarness.Variation.Ch19ActualEndpointVariation
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

@[simp] theorem endpointVariation_zero (γ c : ℝ → A) : endpointVariation γ c 0 = γ := by
  funext t
  simp [endpointVariation]

/-- The actual within-interval velocity of the printed affine variation,
including the original endpoints. This is a proved derivative identity. -/
theorem endpointVariation_derivWithin (γ c : ℝ → A) (a b ε t : ℝ) (hab : a < b)
    (hg : ContDiffOn ℝ ∞ γ (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b)) (ht : t ∈ Icc a b) :
    derivWithin (endpointVariation γ c ε) (Icc a b) t =
      derivWithin γ (Icc a b) t + ε • derivWithin c (Icc a b) t := by
  have hgd := ((hg.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hcd := ((hc.differentiableOn (by simp)) t ht).hasDerivWithinAt
  exact (hgd.add (hcd.const_smul ε)).derivWithin (uniqueDiffOn_Icc hab t ht)

/-- A genuine uniform SMALL CLOSED parameter interval of actual admissible
variations is constructed from compact time and the original open region.
No chart-safe variation or common-radius premise is supplied. -/
theorem exists_actual_variation_radius (U : Set A) (γ c : ℝ → A) (a b : ℝ)
    (hU : IsOpen U) (hg : IsAdmissible U γ a b (γ a) (γ b)) (hc : IsEndpointVariationField c a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, |ε| ≤ r → IsAdmissible U (endpointVariation γ c ε) a b (γ a) (γ b) := by
  have hK : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hg.1.continuousOn
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU (by
    rintro _ ⟨t, ht, rfl⟩; exact hg.2.1 ht)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.1.continuousOn
  let B := max 1 C
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let r := δ / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, ?_⟩
  intro ε hε
  refine ⟨hg.1.add (hc.1.const_smul ε), ?_, ?_, ?_⟩
  · intro t ht
    apply hthick
    apply mem_thickening_iff.mpr
    refine ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    change ‖γ t + ε • c t - γ t‖ < δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    calc
      |ε| * ‖c t‖ ≤ r * B := mul_le_mul hε ((hC t ht).trans (le_max_right _ _)) (norm_nonneg _) hr.le
      _ = δ / 2 := by dsimp [r]; field_simp
      _ < δ := by linarith
  · simp [endpointVariation, hc.2.1]
  · simp [endpointVariation, hc.2.2]

/-- Exact original coordinate-region admissibility statement, proved. -/
theorem endpointVariationAdmissibility (U : Set A) (γ c : ℝ → A) (a b : ℝ) :
    endpointVariationAdmissibilityStatement U γ c a b := by
  intro _hab hU hg hc
  obtain ⟨r, hr, hb⟩ := exists_actual_variation_radius U γ c a b hU hg hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε
  apply hb ε
  exact (by simpa [Real.dist_eq] using hε : |ε| < r).le

/-- Original minimization provides an actual local minimum of the literal
parameter-action function. Derivative existence is proved downstream. -/
theorem minimizing_actual_parameter_local_min (U : Set A) (F : A × A → ℝ) (γ c : ℝ → A) (a b : ℝ)
    (hU : IsOpen U) (hg : IsMinimizing U F γ a b) (hc : IsEndpointVariationField c a b) :
    IsLocalMin (fun ε : ℝ => action F (endpointVariation γ c ε) a b) 0 := by
  obtain ⟨r, hr, hb⟩ := exists_actual_variation_radius U γ c a b hU hg.1 hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε
  have h := hg.2 (endpointVariation γ c ε) (hb ε ((by simpa [Real.dist_eq] using hε : |ε| < r).le))
  simpa only [endpointVariation_zero] using h

#print axioms endpointVariation_derivWithin
#print axioms exists_actual_variation_radius
#print axioms endpointVariationAdmissibility
#print axioms minimizing_actual_parameter_local_min
end CannasHarness.Variation.Ch19ActualEndpointVariation
