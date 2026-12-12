import CannasHarness.Chapter19ActualHW14MetricSpeed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Original HW14 (1): exact intrinsic arc-length invariance for an actual
smooth monotone reparameterization of independent compact intervals. Both
orientations are addressed using the absolute derivative, including a
possibly vanishing derivative of the clock. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

private theorem clock_substitution {a b c d : ℝ} {τ f : ℝ → ℝ} (hcd : c < d)
    (hτ : ContDiffOn ℝ 1 τ (Icc c d)) (hmap : MapsTo τ (Icc c d) (Icc a b))
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in c..d, f (τ t) * derivWithin τ (Icc c d) t) = ∫ x in τ c..τ d, f x := by
  let q := fun t => derivWithin τ (Icc c d) t
  have hd := hτ.differentiableOn (by decide)
  have hq : ContinuousOn q (Icc c d) :=
    hτ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl
  have hd' t (ht : t ∈ Ioo c d) : HasDerivWithinAt τ (q t) (Ioi t) t :=
    (((hd t (mem_Icc_of_Ioo ht)).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  apply intervalIntegral.integral_comp_mul_deriv'' (f' := q)
  · simpa only [uIcc_of_le hcd.le] using hτ.continuousOn
  · simpa only [min_eq_left hcd.le,max_eq_right hcd.le] using hd'
  · simpa only [uIcc_of_le hcd.le] using hq
  · rw [uIcc_of_le hcd.le]
    exact hf.mono (image_subset_iff.mpr hmap)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)

theorem homework14_arclength_increasing (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b))
    (hτ : ContDiffOn ℝ 1 τ (Icc c d)) (hmono : MonotoneOn τ (Icc c d))
    (hca : τ c = a) (hdb : τ d = b) :
    bookArcLength G (γ ∘ τ) c d = bookArcLength G γ a b := by
  have hmap : MapsTo τ (Icc c d) (Icc a b) := by
    intro t ht
    rw [← hca,← hdb]
    exact ⟨hmono (left_mem_Icc.mpr hcd.le) ht ht.1,
      hmono ht (right_mem_Icc.mpr hcd.le) ht.2⟩
  have hsub := clock_substitution hcd hτ hmap (bookSpeed_continuousOn G γ hab hγ)
  rw [hca,hdb] at hsub
  unfold bookArcLength
  rw [← hsub]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hcd.le]
  intro t ht
  rw [bookSpeed_comp_clock G hcd ht hmap (hγ.mdifferentiableOn (by simp))
    (hτ.differentiableOn (by decide)),abs_of_nonneg hmono.derivWithin_nonneg,mul_comm]

theorem homework14_arclength_decreasing (G : SmoothRiemannianMetric E M)
    {γ : ℝ → M} {τ : ℝ → ℝ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hγ : ContMDiffOn IR IE ∞ γ (Icc a b))
    (hτ : ContDiffOn ℝ 1 τ (Icc c d)) (hanti : AntitoneOn τ (Icc c d))
    (hcb : τ c = b) (hda : τ d = a) :
    bookArcLength G (γ ∘ τ) c d = bookArcLength G γ a b := by
  have hmap : MapsTo τ (Icc c d) (Icc a b) := by
    intro t ht
    rw [← hda,← hcb]
    exact ⟨hanti ht (right_mem_Icc.mpr hcd.le) ht.2,
      hanti (left_mem_Icc.mpr hcd.le) ht ht.1⟩
  have hsub := clock_substitution hcd hτ hmap (bookSpeed_continuousOn G γ hab hγ)
  rw [hcb,hda] at hsub
  unfold bookArcLength
  rw [intervalIntegral.integral_symm b a,← hsub,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hcd.le]
  intro t ht
  rw [bookSpeed_comp_clock G hcd ht hmap (hγ.mdifferentiableOn (by simp))
    (hτ.differentiableOn (by decide)), abs_of_nonpos hanti.derivWithin_nonpos,
    neg_mul,mul_comm (derivWithin τ (Icc c d) t)]

#print axioms homework14_arclength_increasing
#print axioms homework14_arclength_decreasing

end CannasHarness.Smooth.Ch19HW14
