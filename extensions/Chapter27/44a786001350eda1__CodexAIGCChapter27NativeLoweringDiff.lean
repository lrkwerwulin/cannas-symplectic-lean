import CannasHarness.CodexAIGCChapter27MomentComponentChartFundamental

set_option autoImplicit false
noncomputable section
open Set Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27NativeLoweringDiff

open Ch27MomentComponentChartHessian Ch27MomentComponentChartFundamental

private def chartLoweringOperator (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) :=
  let ev : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ) ev).comp
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual continuous-linear lowering by a symplectic form is smooth
on the preferred coordinate target. This is the same lowering map as in
the existing contraction, not a new choice of coordinates or norm. -/
theorem chartSymplecticLower_contDiffOn (w : SymplecticForm E M) (p : M) :
    ContDiffOn ℝ ∞ (chartSymplecticLower w p) (chartAt E p).target := by
  intro y hy
  let e := chartAt E p
  have hy' : y ∈ e.target := hy
  have hW : ContDiffAt ℝ ∞ (Form.inChart w.form p) y :=
    (w.isSymplectic.1 p y hy).contDiffAt (e.open_target.mem_nhds hy')
  let L := chartLoweringOperator E
  have hL : ContDiff ℝ ∞ (fun W : E [⋀^Fin 2]→L[ℝ] ℝ ↦ L W) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 2]→L[ℝ] ℝ)
      (F := E →L[ℝ] (E →L[ℝ] ℝ)) (by exact L)
  change ContDiffWithinAt ℝ ∞ (fun z ↦ L (Form.inChart w.form p z)) e.target y
  exact (hL.contDiffAt.comp y hW).contDiffWithinAt

/-- The derivative required by the contraction-germ Hessian criterion
is the native Fréchet derivative of the actual chart lowering family. -/
theorem chartSymplecticLower_hasFDerivAt_chart_center (w : SymplecticForm E M) (p : M) :
    let x := chartAt E p p
    HasFDerivAt (chartSymplecticLower w p) (fderiv ℝ (chartSymplecticLower w p) x) x := by
  let e := chartAt E p
  have hx : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have h := (chartSymplecticLower_contDiffOn w p (x := e p) hx).contDiffAt
    (e.open_target.mem_nhds hx)
  exact (h.differentiableAt (by simp)).hasFDerivAt

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

/-- At the center of the preferred chart the derivative of the actual
fundamental field realizes its native linearization for the criterion. -/
theorem fundamentalInChart_hasFDerivAt_chart_center (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ)
    (X : D) (p : M) :
    let x := chartAt E p p
    HasFDerivAt (fundamentalInChart ψ X p) (fderiv ℝ (fundamentalInChart ψ X p) x) x := by
  let e := chartAt E p
  have hx : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have h := (fundamentalInChart_contDiffOn ψ w μ hm X p (x := e p) hx).contDiffAt
    (e.open_target.mem_nhds hx)
  exact (h.differentiableAt (by simp)).hasFDerivAt

end CannasHarness.Smooth.Ch27NativeLoweringDiff
