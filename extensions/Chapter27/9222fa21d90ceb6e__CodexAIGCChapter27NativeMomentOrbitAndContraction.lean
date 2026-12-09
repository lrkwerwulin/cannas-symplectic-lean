import CannasHarness.CodexAIGCChapter27MomentComponentChartFlow
import CannasHarness.CodexAIGCChapter27MomentComponentChartFundamental

set_option autoImplicit false
open Set ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeMomentOrbitAndContraction

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentChartHessian Ch27MomentComponentChartFlow
open Ch27MomentComponentChartFundamental

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual real orbit of the torus action in the preferred chart
has the user-level coordinate velocity used by the scalar-fiber proof. -/
theorem preferredOrbit_hasDerivAt_zero (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (X : TorusVector n) (q : M),
      HasDerivAt (fun t : ℝ ↦ chartAt E q (ψ.action (periodOneTorusOneParameter X t) q))
        (fundamentalInChart ψ X q (chartAt E q q)) 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ X q
  let e := chartAt E q
  have hq : q ∈ e.source := mem_chart_source E q
  have h := actualTorusActionInChart_hasDerivAt_zero n ψ X q (e q) (e.map_source hq)
  have heq :
      (fun t : ℝ ↦ actualTorusActionInChart n ψ X q (t,e q)) =
      (fun t : ℝ ↦ e (ψ.action (periodOneTorusOneParameter X t) q)) := by
    funext t
    change e (ψ.action (periodOneTorusOneParameter X t) (e.symm (e q))) =
      e (ψ.action (periodOneTorusOneParameter X t) q)
    rw [e.left_inv hq]
  rw [heq] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- The verified pointwise contraction along the actual open chart
target gives equality of germs of the continuous linear maps. -/
theorem coordinateContraction_germ (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (X : TorusVector n) (q : M),
      let e := chartAt E q
      fderiv ℝ ((fun x : M ↦ μ x X) ∘ e.symm) =ᶠ[𝓝 (e q)]
        fun y ↦ chartSymplecticLower w q y (fundamentalInChart ψ X q y) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X q
  let e := chartAt E q
  have hq : q ∈ e.source := mem_chart_source E q
  filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with y hy
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (componentInChart μ X q) y v =
    chartSymplecticLower w q y (fundamentalInChart ψ X q y) v
  rw [chartSymplecticLower_apply]
  exact componentInChart_fderiv_eq_contraction ψ w μ hm X q y hy v

end CannasHarness.Smooth.Ch27NativeMomentOrbitAndContraction
