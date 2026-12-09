import CannasHarness.CodexAIGCChapter27ContractionLocalHeight

set_option autoImplicit false
open ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27KernelContractionHeight

open Ch27ContractionLocalHeight Ch27CriticalHeight

variable {E V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- With a genuine kernel-product chart, no separate equality of
critical-slice and generator-kernel dimensions is required. -/
theorem localHeightModelAt_of_kernel_chart_contraction
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h) (p : M)
    (A : E →L[ℝ] E)
    (κ : OpenPartialHomeomorph M (A.ker × V)) (hp : p ∈ κ.source) {u : A.ker}
    (hu : κ p = (u, 0))
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A.ker × V) 3 κ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,A.ker × V) 𝓘(ℝ,E) 3 κ.symm κ.target)
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0)
    (omega : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (homega : ∀ x y, omega x y = -omega y x) (hnd : ∀ x, (∀ y, omega x y = 0) → x = 0)
    (hs : ∀ x y, omega (A x) y + omega x (A y) = 0)
    {v : E → E} {Ω : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Q : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ}
    (hv : HasFDerivAt v A ((chartAt E p) p))
    (hΩ : HasFDerivAt Ω Q ((chartAt E p) p))
    (hzero : v ((chartAt E p) p) = 0)
    (hvalue : Ω ((chartAt E p) p) = omega)
    (hm : let e := chartAt E p
          fderiv ℝ (h ∘ e.symm) =ᶠ[𝓝 (e p)] fun x ↦ Ω x (v x)) :
    LocalHeightModelAt h p := by
  exact localHeightModelAt_of_critical_chart_contraction hh p κ hp hu hκ hκs hcrit
    A omega hA homega hnd hs rfl hv hΩ hzero hvalue hm

end CannasHarness.Smooth.Ch27KernelContractionHeight
