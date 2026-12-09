import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27CriticalSliceConstancy
open ContinuousLinearMap
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The restriction to the actual horizontal slice is constant near its center
when the ambient function is C¹ and the entire local slice is critical. -/
theorem eventually_eq_center_of_critical_slice
    (f : E × V → ℝ) (u : E) (hf : ContDiffAt ℝ 1 f (u,0))
    (hc : ∀ᶠ b : E in 𝓝 u, fderiv ℝ f (b,0) = 0) :
    ∀ᶠ b : E in 𝓝 u, f (b,0) = f (u,0) := by
  have h := ((inl ℝ E V).continuous.continuousAt (x := u) :
    Tendsto (inl ℝ E V) (𝓝 u) (𝓝 (u,0)))
  have hdiff₁ : ∀ᶠ x : E × V in 𝓝 (u,0), DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun _ hx ↦ hx.differentiableAt (by norm_num)
  have hdiff : ∀ᶠ b : E in 𝓝 u, DifferentiableAt ℝ f (b,0) := h.eventually hdiff₁
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hdiff hc)
  have hd (b : E) (hb : b ∈ Metric.ball u r) : HasFDerivAt (fun x ↦ f (x,0)) (0 : E →L[ℝ] ℝ) b := by
    have hh := ((hB hb).1.hasFDerivAt.comp b (inl ℝ E V).hasFDerivAt)
    have hk : fderiv ℝ f (b,0) = 0 := (hB hb).2
    simpa only [Function.comp_def, inl_apply, hk, zero_comp] using hh
  have hf' : DifferentiableOn ℝ (fun b ↦ f (b,0)) (Metric.ball u r) :=
    fun b hb ↦ (hd b hb).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds u hr] with b hb
  exact (convex_ball u r).is_const_of_fderivWithin_eq_zero hf'
    (fun x hx ↦ (hd x hx).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hx))
    hb (Metric.mem_ball_self hr)

end CannasHarness.Smooth.Ch27CriticalSliceConstancy
