import CannasHarness.CodexAIGCChapter27KernelContractionHeight
import CannasHarness.CodexAIGCChapter27CriticalOnlyHeight

set_option autoImplicit false
open Set ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27KernelContractionFiber

open Ch27KernelContractionHeight Ch27CriticalHeight

variable {E M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- Actual attained-fiber connectedness from chartwise Hamiltonian inputs.
Only critical points require contraction charts, and the normal coordinate
type and the generator may change with the point. -/
theorem isConnected_attainedFiber_of_kernel_contractions
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h)
    (A : M → E →L[ℝ] E) (N : M → Submodule ℝ E)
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
    (hchart : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p = 0 →
      ∃ (κ : OpenPartialHomeomorph M ((A p).ker × N p)) (u : (A p).ker),
        p ∈ κ.source ∧ κ p = (u, 0) ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,(A p).ker × N p) 3 κ κ.source ∧
        ContMDiffOn 𝓘(ℝ,(A p).ker × N p) 𝓘(ℝ,E) 3 κ.symm κ.target ∧
        (∀ q ∈ κ.source, (κ q).2 = 0 → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0))
    {s : ℝ} (hs : s ∈ range h) : IsConnected (h ⁻¹' {s}) := by
  refine isConnected_fiber_of_criticalPointModels 𝓘(ℝ,E) (hh.of_le (by norm_num)) ?_ hs
  intro p hp
  obtain ⟨κ,u,hpκ,hu,hκ,hκs,hzero⟩ := hchart p hp
  obtain ⟨hv,hB,hvzero,hBw,hcontract⟩ := hcrit p hp
  exact localHeightModelAt_of_kernel_chart_contraction hh p (A p) κ hpκ hu hκ hκs hzero
    (omega p) (hA p) (hw p) (hnd p) (hwA p) hv hB hvzero hBw hcontract

end CannasHarness.Smooth.Ch27KernelContractionFiber
