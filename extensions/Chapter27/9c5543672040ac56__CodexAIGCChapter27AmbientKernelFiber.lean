import CannasHarness.CodexAIGCChapter27KernelContractionFiber
import CannasHarness.CodexAIGCChapter27AmbientKernelProduct
import CannasHarness.CodexAIGCChapter27SkewNormalComplement

set_option autoImplicit false
open Set ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27AmbientKernelFiber

open Ch27KernelContractionFiber Ch27AmbientKernelProduct

variable {E M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- The global scalar criterion using ambient coordinates for the critical
locus. The normal directions are chosen intrinsically as the range of
the skew linearization; no product chart or complement is assumed. -/
theorem isConnected_attainedFiber_of_ambient_kernel_contractions
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h)
    (A : M → E →L[ℝ] E)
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
      ∃ τ : OpenPartialHomeomorph M E, p ∈ τ.source ∧ τ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ.symm τ.target ∧
        (∀ q ∈ τ.source, τ q ∈ (A p).ker → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0))
    {s : ℝ} (hs : s ∈ range h) : IsConnected (h ⁻¹' {s}) := by
  refine isConnected_attainedFiber_of_kernel_contractions hh A
    (fun p ↦ (A p).range) omega v B Q hA hw hnd hwA hcrit ?_ hs
  intro p hp
  obtain ⟨τ,hpτ,h0,hτ,hτs,hzero⟩ := hchart p hp
  have hKN : IsCompl (A p).ker (A p).range :=
    (Ch27SkewNormalComplement.isCompl_range_ker_of_inner_skew (A p).toLinearMap (hA p)).symm
  obtain ⟨κ,hpκ,hκ0,hκ,hκs,hcritκ⟩ :=
    exists_criticalKernelProductChart_of_ambient p τ hpτ h0 hτ hτs
      (A p).ker (A p).range hKN hzero
  exact ⟨κ,0,hpκ,hκ0,hκ,hκs,hcritκ⟩

end CannasHarness.Smooth.Ch27AmbientKernelFiber
