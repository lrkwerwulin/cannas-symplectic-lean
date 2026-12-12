import CannasHarness.Chapter19ActualEndpointVariation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Variation.Ch19CompactParameterLeibniz

/-- Native parameter differentiation under the ACTUAL interval integral.
The domination and all measurable/integrable bounds are DERIVED from
joint continuity on an actual compact rectangle, not assumed. -/
theorem hasDerivAt_actual_integral (F D : ℝ → ℝ → ℝ) (a b r : ℝ) (hab : a ≤ b) (hr : 0 < r)
    (hF : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc a b))
    (hD : ContinuousOn (Function.uncurry D) (Icc (-r) r ×ˢ Icc a b))
    (hd : ∀ t ∈ Icc a b, ∀ ε ∈ Ioo (-r) r, HasDerivAt (fun x => F x t) (D ε t) ε) :
    HasDerivAt (fun ε => ∫ t in a..b, F ε t) (∫ t in a..b, D 0 t) 0 := by
  have hFc (ε : ℝ) (hε : ε ∈ Icc (-r) r) : ContinuousOn (F ε) (Icc a b) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hε, ht⟩)
  have hDc (ε : ℝ) (hε : ε ∈ Icc (-r) r) : ContinuousOn (D ε) (Icc a b) :=
    hD.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hε, ht⟩)
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hs : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hr
  have hm : ∀ᶠ ε : ℝ in 𝓝 0, AEStronglyMeasurable (F ε) (volume.restrict (uIoc a b)) := by
    filter_upwards [hs] with ε hε
    exact ((hFc ε (Ioo_subset_Icc_self hε)).intervalIntegrable_of_Icc hab).aestronglyMeasurable_restrict_uIoc
  have hb : ∀ᵐ t : ℝ, t ∈ uIoc a b → ∀ ε ∈ Ioo (-r) r, ‖D ε t‖ ≤ C := by
    apply Filter.Eventually.of_forall
    intro t ht ε hε
    rw [uIoc_of_le hab] at ht
    exact hC (ε, t) ⟨Ioo_subset_Icc_self hε, Ioc_subset_Icc_self ht⟩
  have hdiff : ∀ᵐ t : ℝ, t ∈ uIoc a b → ∀ ε ∈ Ioo (-r) r, HasDerivAt (fun x => F x t) (D ε t) ε := by
    apply Filter.Eventually.of_forall
    intro t ht ε hε
    rw [uIoc_of_le hab] at ht
    exact hd t (Ioc_subset_Icc_self ht) ε hε
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hm
    ((hFc 0 h0).intervalIntegrable_of_Icc hab)
    ((hDc 0 h0).intervalIntegrable_of_Icc hab).aestronglyMeasurable_restrict_uIoc hb
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => C) volume a b) hdiff).2

#print axioms hasDerivAt_actual_integral
end CannasHarness.Variation.Ch19CompactParameterLeibniz
