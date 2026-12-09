import CannasHarness.CodexAIGCChapter27CriticalHamiltonianSignedData
import CannasHarness.CodexAIGCChapter27SmoothCriticalChartLocal

set_option autoImplicit false
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27HamiltonianLocalHeight
open Ch27CriticalHamiltonianSignedData Ch27SmoothCriticalChartLocal Ch27CriticalHeight

variable {E F V M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- On the actual preferred chart, a Hamiltonian Hessian and a
smoothly flattened critical locus suffice to produce the established
local-height model. No separate signed coordinate or rank premise. -/
theorem localHeightModelAt_of_hamiltonian_critical_chart
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h) (p : M)
    (κ : OpenPartialHomeomorph M (F × V)) (hp : p ∈ κ.source) {u : F}
    (hu : κ p = (u, 0))
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F × V) 3 κ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,F × V) 𝓘(ℝ,E) 3 κ.symm κ.target)
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0)
    (A : E →ₗ[ℝ] E) (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (hdim : Module.finrank ℝ A.ker = Module.finrank ℝ F)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1)
    (hB : let e := chartAt E p
          ∀ x y, fderiv ℝ (fderiv ℝ (h ∘ e.symm)) (e p) x y = ε * Ω (A x) y) :
    LocalHeightModelAt h p := by
  let e := chartAt E p
  let B := fderiv ℝ (fderiv ℝ (h ∘ e.symm)) (e p)
  obtain ⟨hk,hc,i,j,S,hi,hj,hS⟩ :=
    continuous_signed_data_of_hamiltonian_hessian A Ω B hA hΩ hnd hs ε he hB
  have hdim' : Module.finrank ℝ B.ker = Module.finrank ℝ F := hk.symm ▸ hdim
  exact localHeightModelAt_of_smooth_critical_chart hh p κ hp hu hκ hκs hcrit
    hdim' A.range hc S hS hi hj
end CannasHarness.Smooth.Ch27HamiltonianLocalHeight
