import Mathlib.Analysis.Calculus.ContDiff.Comp

set_option autoImplicit false
open Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27CriticalSlicePullback
open ContinuousLinearMap
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual ambient critical points on a flattened zero slice remain
critical for the pulled-back function. -/
theorem eventually_critical_comp_zero_slice (f : X → ℝ) (g : E × V → X) (u : E)
    (hg : ContDiffAt ℝ 2 g (u,0)) (hf : ContDiffAt ℝ 2 f (g (u,0)))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ f (g (b,0)) = 0) :
    ∀ᶠ b in 𝓝 u, fderiv ℝ (f ∘ g) (b,0) = 0 := by
  let j := inl ℝ E V
  have hj : Tendsto j (𝓝 u) (𝓝 (u,0)) := j.continuous.continuousAt
  have hg₁ := hg.differentiableAt (by norm_num)
  have hgs : ∀ᶠ x in 𝓝 (u,0), DifferentiableAt ℝ g x :=
    (hg.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hfs : ∀ᶠ x in 𝓝 (u,0), DifferentiableAt ℝ f (g x) :=
    hg₁.continuousAt.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦
      h.differentiableAt (by norm_num))
  filter_upwards [hj.eventually hgs, hj.eventually hfs, hc] with b hgb hfb hcb
  rw [fderiv_comp (b,0) hfb hgb, hcb, zero_comp]

end CannasHarness.Smooth.Ch27CriticalSlicePullback
