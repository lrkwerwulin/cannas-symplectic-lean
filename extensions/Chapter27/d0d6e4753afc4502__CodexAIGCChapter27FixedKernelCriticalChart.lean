import CannasHarness.CodexAIGCChapter27FixedOrbitCritical

set_option autoImplicit false
open Set ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27FixedKernelCriticalChart

open Ch27FixedOrbitCritical

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- Convert a genuine smooth ambient chart flattening a real-flow fixed
locus onto the kernel into the exact chart premise of the attained-fiber
criterion. Criticality is derived from contraction, not assumed on the slice. -/
theorem exists_ambient_critical_chart_of_fixed_kernel
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h)
    (φ : ℝ → M → M) (p : M) (A : E →L[ℝ] E)
    (v : M → E) (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hvel : ∀ q : M, HasDerivAt (fun t : ℝ ↦ chartAt E q (φ t q)) (v q) 0)
    (hcontract : ∀ q : M, fderiv ℝ (h ∘ (chartAt E q).symm) (chartAt E q q) = B q (v q))
    (hchart : ∃ τ : OpenPartialHomeomorph M E, p ∈ τ.source ∧ τ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ.symm τ.target ∧
        (∀ q ∈ τ.source, τ q ∈ A.ker → ∀ t : ℝ, φ t q = q)) :
    ∃ τ : OpenPartialHomeomorph M E, p ∈ τ.source ∧ τ p = 0 ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ τ.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 τ.symm τ.target ∧
        (∀ q ∈ τ.source, τ q ∈ A.ker → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0) := by
  obtain ⟨τ,hpτ,h0,hτ,hτs,hfix⟩ := hchart
  letI : IsManifold 𝓘(ℝ,E) 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  refine ⟨τ,hpτ,h0,hτ,hτs,?_⟩
  intro q hq hK
  exact mfderiv_eq_zero_of_fixed_orbit (hh.of_le (by norm_num)) φ q
    (hfix q hq hK) (v q) (B q) (hvel q) (hcontract q)

end CannasHarness.Smooth.Ch27FixedKernelCriticalChart
