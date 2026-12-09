import CannasHarness.CodexAIGCChapter30NativeIFTWeightedMovingConnection
import CannasHarness.CodexAIGCChapter30NativeStokesOverlap

/-! The new genuine weighted chart is positively compatible with any
old chart in the actual positive atlas, not just with the old chart
at its own fixed point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {a : NativeCircleAction E M} {p : M} {n : ℕ}
  {b₀ : Basis (Fin n × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

/-- Genuine determinant positivity on the overlap with every old
atlas chart, following by actual transition composition and a
neighborhood equality, not only a pointwise derivative comparison. -/
theorem positive_from_atlas
    (hAtlas : PositiveAtlas (b₀.reindex finProdFinEquiv) M)
    (q x : M) (hx : x ∈ C.chart.source) (hxq : x ∈ (chartAt E q).source) :
    0 < (fderiv ℝ (nativeWeightedChartTransition b₀ q C.chart) (chartAt E q x)).det := by
  let J := 𝓘(ℝ,E)
  let e := chartAt E p
  let u := chartAt E q
  let y := u x
  let A := chartTransition (E := E) q p
  let D := nativeWeightedChartTransition b₀ p C.chart
  let Dq := nativeWeightedChartTransition b₀ q C.chart
  have hxp : x ∈ e.source := C.old_source hx
  have hy : y ∈ A.source := by
    rw [chartTransition_source]
    refine ⟨u.map_source hxq,?_⟩
    change u.symm (u x) ∈ e.source
    rwa [u.left_inv hxq]
  have hAy : A y = e x := by
    change e (u.symm (u x)) = e x
    rw [u.left_inv hxq]
  have hu : ContMDiffAt J J ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := J) p) (e.map_source hxp)
  have hc := (C.smooth x hx).contMDiffAt (C.chart.open_source.mem_nhds hx)
  have hP : ContMDiffAt J 𝓘(ℝ,Model n) ∞ C.chart (e.symm (e x)) := by
    rwa [e.left_inv hxp]
  have hd : ContDiffAt ℝ ∞ D (e x) := by
    exact ((nativeWeightedReference b₀).contDiff.contMDiff.contMDiffAt.comp (e x) (hP.comp _ hu)).contDiffAt
  have ha := (chartTransition_contDiffAt q p y hy).differentiableAt (by simp)
  have hda : DifferentiableAt ℝ D (A y) := by
    rw [hAy]
    exact hd.differentiableAt (by simp)
  have hmatch : D ∘ A =ᶠ[𝓝 y] Dq := by
    filter_upwards [A.open_source.mem_nhds hy] with z hz
    have hh : u.symm z ∈ e.source :=
      ((chartTransition_source (E := E) q p) ▸ hz).2
    change nativeWeightedReference b₀
      (C.chart (e.symm (e (u.symm z)))) =
      nativeWeightedReference b₀ (C.chart (u.symm z))
    rw [e.left_inv hh]
  have heq := fderiv_comp y hda ha
  rw [hmatch.fderiv_eq,hAy] at heq
  change 0 < LinearMap.det (fderiv ℝ Dq y).toLinearMap
  rw [heq]
  change 0 < LinearMap.det ((fderiv ℝ D (e x)).toLinearMap.comp ((fderiv ℝ A y).toLinearMap))
  rw [LinearMap.det_comp]
  exact mul_pos (C.positive_transition x hx) (hAtlas q p y hy)

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart
