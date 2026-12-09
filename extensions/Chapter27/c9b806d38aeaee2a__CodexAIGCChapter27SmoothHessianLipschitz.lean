import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27SmoothHessianLipschitz
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth function of order three has a locally Lipschitz genuine second
Fréchet derivative. The ball can be confined to any prescribed neighborhood. -/
theorem exists_ball_lipschitz_fderiv_fderiv {f : E → F} {p : E}
    (hf : ContDiffAt ℝ 3 f p) {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball p r ⊆ s ∧
      ∃ L : NNReal, LipschitzOnWith L (fderiv ℝ (fderiv ℝ f)) (Metric.ball p r) := by
  have h₂ : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ f)) p :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hev : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    (h₂.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) p :=
    (h₂.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hd : ∀ᶠ x in 𝓝[univ] p,
      HasFDerivWithinAt (fderiv ℝ (fderiv ℝ f))
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) univ x := by
    rw [nhdsWithin_univ]
    exact hev.mono fun _ h ↦ h.hasFDerivAt.hasFDerivWithinAt
  obtain ⟨L, t, htn, hLip⟩ :=
    (convex_univ : Convex ℝ (univ : Set E)).exists_nhdsWithin_lipschitzOnWith_of_hasFDerivWithinAt
      (x := p) (f := fderiv ℝ (fderiv ℝ f))
      (f' := fderiv ℝ (fderiv ℝ (fderiv ℝ f))) hd hcont.continuousWithinAt
  rw [nhdsWithin_univ] at htn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs htn)
  exact ⟨r, hr, hball.trans inter_subset_left, L, hLip.mono (hball.trans inter_subset_right)⟩

end CannasHarness.Smooth.Ch27SmoothHessianLipschitz
