import CannasHarness.CodexAIGCChapter27FixedFlowFiber

set_option autoImplicit false
open Set ChartedSpace Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27FixedFlowContractionGerms

open Ch27FixedFlowFiber Ch27CriticalSlicePullbackNative

variable {E M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- A single family of actual coordinate contraction germs supplies both the
pointwise equations and the critical-point contraction laws. Nondegeneracy
forces zero velocity at the critical points, so this is not an input. -/
theorem isConnected_attainedFiber_of_fixed_flow_contraction_germs
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h)
    (φ : ℝ → M → M) (A : M → E →L[ℝ] E)
    (v : M → E → E) (B : M → E → E →L[ℝ] E →L[ℝ] ℝ)
    (Q : M → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ p x y, inner ℝ (A p x) y = -inner ℝ x (A p y))
    (hw : ∀ p x y, B p (chartAt E p p) x y = -B p (chartAt E p p) y x)
    (hnd : ∀ p x, (∀ y, B p (chartAt E p p) x y = 0) → x = 0)
    (hwA : ∀ p x y, B p (chartAt E p p) (A p x) y + B p (chartAt E p p) x (A p y) = 0)
    (hcrit : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p = 0 →
      let e := chartAt E p
      HasFDerivAt (v p) (A p) (e p) ∧
      HasFDerivAt (B p) (Q p) (e p))
    (hvel : ∀ q : M, HasDerivAt (fun t : ℝ ↦ chartAt E q (φ t q)) (v q (chartAt E q q)) 0)
    (hcontract : ∀ q : M, let e := chartAt E q
      fderiv ℝ (h ∘ e.symm) =ᶠ[𝓝 (e q)] fun x ↦ B q x (v q x))
    (hchart : ∀ p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h p = 0 →
      ∃ τ : OpenPartialHomeomorph M E, p ∈ τ.source ∧ τ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ.symm τ.target ∧
        (∀ q ∈ τ.source, τ q ∈ (A p).ker → ∀ t : ℝ, φ t q = q))
    {s : ℝ} (hs : s ∈ range h) : IsConnected (h ⁻¹' {s}) := by
  letI : IsManifold 𝓘(ℝ,E) 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hh1 : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 h := hh.of_le (by norm_num)
  refine isConnected_attainedFiber_of_fixed_flow_charts hh φ A
    (fun p ↦ B p (chartAt E p p)) v B Q hA hw hnd hwA ?_ hvel ?_ hchart hs
  · intro p hp
    obtain ⟨hv,hB⟩ := hcrit p hp
    let e := chartAt E p
    have hpS : p ∈ e.source := mem_chart_source E p
    have hpc : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h (e.symm (e p)) = 0 := by
      rw [e.left_inv hpS]
      exact hp
    have hd : fderiv ℝ (h ∘ e.symm) (e p) = 0 :=
      fderiv_coordinate_height_eq_zero_of_critical hh1 p (e.mapsTo hpS) hpc
    have hval : B p (e p) (v p (e p)) = 0 :=
      (hcontract p).eq_of_nhds.symm.trans hd
    have hz : v p (e p) = 0 :=
      hnd p (v p (e p)) fun y ↦ congrArg (fun T : E →L[ℝ] ℝ ↦ T y) hval
    exact ⟨hv,hB,hz,rfl,hcontract p⟩
  · intro q
    exact (hcontract q).eq_of_nhds

end CannasHarness.Smooth.Ch27FixedFlowContractionGerms
