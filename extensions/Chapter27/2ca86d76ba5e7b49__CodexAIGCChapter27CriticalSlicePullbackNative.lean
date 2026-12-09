import CannasHarness.CodexAIGCChapter27ManifoldCriticalModel
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27CriticalSlicePullbackNative

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]

/-- At any point of a fixed preferred chart, the intrinsic critical
equation implies the actual Fréchet derivative of the coordinate height
vanishes there. The chart need not be based at the point being tested. -/
theorem fderiv_coordinate_height_eq_zero_of_critical
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 h)
    (p : M) {y : E} (hy : y ∈ (chartAt E p).target)
    (hz : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h ((chartAt E p).symm y) = 0) :
    fderiv ℝ (h ∘ (chartAt E p).symm) y = 0 := by
  let e := chartAt E p
  have hdiff : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm e.target :=
    contMDiffOn_chart_symm
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y :=
    (hdiff.contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by norm_num)
  have hh' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h (e.symm y) :=
    (hh.contMDiffAt).mdifferentiableAt (by norm_num)
  rw [← mfderiv_eq_fderiv, mfderiv_comp y hh' hd, hz, ContinuousLinearMap.zero_comp]
  rfl

end CannasHarness.Smooth.Ch27CriticalSlicePullbackNative
