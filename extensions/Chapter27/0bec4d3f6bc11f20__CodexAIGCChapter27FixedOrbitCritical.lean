import CannasHarness.CodexAIGCChapter27CriticalSlicePullbackNative
import Mathlib.Analysis.Calculus.Deriv.Basic

set_option autoImplicit false
open Set ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27FixedOrbitCritical

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]

/-- At a point fixed along the actual parametrized flow, the
generator is zero. Its Hamiltonian contraction therefore forces the
intrinsic differential to vanish, not just the coordinate derivative. -/
theorem mfderiv_eq_zero_of_fixed_orbit
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 h)
    (φ : ℝ → M → M) (p : M) (hp : ∀ t : ℝ, φ t p = p)
    (v : E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hv : HasDerivAt (fun t : ℝ ↦ chartAt E p (φ t p)) v 0)
    (hcontract : fderiv ℝ (h ∘ (chartAt E p).symm) (chartAt E p p) = B v) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p = 0 := by
  let e := chartAt E p
  have heq : (fun t : ℝ ↦ e (φ t p)) = (fun _ : ℝ ↦ e p) :=
    funext fun t ↦ congrArg e (hp t)
  have hv0 : v = 0 := hv.unique (heq.symm ▸ hasDerivAt_const (0 : ℝ) (e p))
  have hz : fderiv ℝ (h ∘ e.symm) (e p) = 0 := by
    change fderiv ℝ (h ∘ e.symm) (e p) = B v at hcontract
    rw [hcontract, hv0, map_zero]
  have hpS : p ∈ e.source := mem_chart_source E p
  have he' : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e e.source := contMDiffOn_chart
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e p :=
    (he'.contMDiffAt (e.open_source.mem_nhds hpS)).mdifferentiableAt (by norm_num)
  have hes : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (h ∘ e.symm) (e p) := by
    have hs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 1 e.symm e.target := contMDiffOn_chart_symm
    have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e p) :=
      (hs.contMDiffAt (e.open_target.mem_nhds (e.mapsTo hpS))).mdifferentiableAt (by norm_num)
    have hh' : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h (e.symm (e p)) :=
      hh.contMDiffAt.mdifferentiableAt (by norm_num)
    exact hh'.comp (e p) hd
  have hg : ((h ∘ e.symm) ∘ e) =ᶠ[𝓝 p] h := by
    filter_upwards [e.open_source.mem_nhds hpS] with q hq
    exact congrArg h (e.left_inv hq)
  rw [← hg.mfderiv_eq, mfderiv_comp p hes he, mfderiv_eq_fderiv, hz]
  rfl

end CannasHarness.Smooth.Ch27FixedOrbitCritical
