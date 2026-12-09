import CannasHarness.CodexAIGCChapter27AmbientKernelFiber
import CannasHarness.CodexAIGCChapter27FixedKernelCriticalChart

set_option autoImplicit false
open Set ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27FixedFlowFiber

open Ch27AmbientKernelFiber Ch27FixedKernelCriticalChart

variable {E M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- A compact connected manifold has connected attained fibers of its
scalar Hamiltonian under the displayed actual orbit and contraction data,
provided critical-point charts flatten the fixed set of the real flow.
No separate critical-slice condition or chosen normal complement is needed. -/
theorem isConnected_attainedFiber_of_fixed_flow_charts
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h)
    (φ : ℝ → M → M) (A : M → E →L[ℝ] E)
    (omega : M → E →L[ℝ] E →L[ℝ] ℝ)
    (v : M → E → E) (B : M → E → E →L[ℝ] E →L[ℝ] ℝ)
    (Q : M → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ p x y, inner ℝ (A p x) y = -inner ℝ x (A p y))
    (hw : ∀ p x y, omega p x y = -omega p y x)
    (hnd : ∀ p x, (∀ y, omega p x y = 0) → x = 0)
    (hwA : ∀ p x y, omega p (A p x) y + omega p x (A p y) = 0)
    (hcrit : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p = 0 →
      let e := chartAt E p
      HasFDerivAt (v p) (A p) (e p) ∧
      HasFDerivAt (B p) (Q p) (e p) ∧ v p (e p) = 0 ∧ B p (e p) = omega p ∧
      (fderiv ℝ (h ∘ e.symm) =ᶠ[𝓝 (e p)] fun x ↦ B p x (v p x)))
    (hvel : ∀ q : M, HasDerivAt (fun t : ℝ ↦ chartAt E q (φ t q)) (v q (chartAt E q q)) 0)
    (hcontract : ∀ q : M, let e := chartAt E q
      fderiv ℝ (h ∘ e.symm) (e q) = B q (e q) (v q (e q)))
    (hchart : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p = 0 →
      ∃ τ : OpenPartialHomeomorph M E, p ∈ τ.source ∧ τ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ.symm τ.target ∧
        (∀ q ∈ τ.source, τ q ∈ (A p).ker → ∀ t : ℝ, φ t q = q))
    {s : ℝ} (hs : s ∈ range h) : IsConnected (h ⁻¹' {s}) := by
  refine isConnected_attainedFiber_of_ambient_kernel_contractions hh A
    omega v B Q hA hw hnd hwA hcrit ?_ hs
  intro p hp
  exact exists_ambient_critical_chart_of_fixed_kernel hh φ p (A p)
    (fun q ↦ v q (chartAt E q q)) (fun q ↦ B q (chartAt E q q))
    hvel hcontract (hchart p hp)

end CannasHarness.Smooth.Ch27FixedFlowFiber
