import CannasHarness.CodexAIGCChapter27AnchoredC3Chart
import CannasHarness.CodexAIGCChapter27CriticalSliceConstancy

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27CenteredHeight
open Ch27SymmetricDualForms Ch27CoordinateNormalHessian Ch27AnchoredQuadraticChart
open Ch27AnchoredFiniteChart Ch27AnchoredSmoothData Ch27AnchoredC3Chart Ch27CriticalSliceConstancy

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- A genuine anchored chart with offset equal to the value at the fixed center,
not a base-dependent height. -/
theorem exists_anchored_center_height_chart
    (f : E × V → ℝ) (u : E) {S : Set (E × V)} (hS : S ∈ 𝓝 (u,0))
    (hf : ContDiffAt ℝ 3 f (u,0)) (hc : CriticalZeroSlice f u)
    (hn : NormalNondegenerate (normalHessian f (u,0) : Form V)) :
    ∃ e : AnchoredChart f (halfQuadratic (normalHessian f (u,0) : Form V)) u S,
      ∀ y ∈ e.toChart.target, f (e.toChart.symm y) - f (u,0) =
        halfQuadratic (normalHessian f (u,0) : Form V) y.2 := by
  have hconst := eventually_eq_center_of_critical_slice f u (hf.of_le (by norm_num)) hc
  let T : Set (E × V) := {x | f (x.1,0) = f (u,0)}
  have hT : T ∈ 𝓝 (u,(0 : V)) :=
    (continuous_fst.continuousAt : Tendsto (Prod.fst : E × V → E) (𝓝 (u,(0 : V))) (𝓝 u)).eventually hconst
  obtain ⟨e⟩ := exists_anchored_chart_of_C3 f u (inter_mem hS hT) hf hc hn
  let e' : AnchoredChart f (halfQuadratic (normalHessian f (u,0) : Form V)) u S :=
    ⟨e.toChart, e.center_source, e.center_target, e.source_subset.trans inter_subset_left,
      e.zero_fixed, e.base_preserved, e.quadratic⟩
  refine ⟨e', ?_⟩
  intro y hy
  have hp : f ((e.toChart.symm y).1,0) = f (u,0) :=
    (e.source_subset (e.toChart.symm.mapsTo hy)).2
  rw [e.base_preserved y hy] at hp
  simpa only [e', hp] using e.quadratic y hy

end CannasHarness.Smooth.Ch27CenteredHeight
