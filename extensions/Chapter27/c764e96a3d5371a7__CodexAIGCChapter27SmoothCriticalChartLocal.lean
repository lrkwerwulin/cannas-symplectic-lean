import CannasHarness.CodexAIGCChapter27CriticalSliceGermNative
import CannasHarness.CodexAIGCChapter27ManifoldFlatteningCalculus

set_option autoImplicit false
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27SmoothCriticalChartLocal

open Ch27ManifoldCriticalModel Ch27ManifoldFlatteningCalculus
open Ch27CriticalSliceGermNative Ch27SignedChartTransfer Ch27CriticalHeight

variable {E A V P N M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- A genuine smooth manifold critical-locus chart and signed Hessian
data in the stock preferred coordinates give the local height model.
No coordinate smoothness or slice derivative is assumed separately. -/
theorem localHeightModelAt_of_smooth_critical_chart
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h) (p : M)
    (κ : OpenPartialHomeomorph M (A × V)) (hp : p ∈ κ.source) {u : A}
    (hu : κ p = (u, 0))
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,A × V) 3 κ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,A × V) 𝓘(ℝ,E) 3 κ.symm κ.target)
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0) :
    let e := chartAt E p
    let B := fderiv ℝ (fderiv ℝ (h ∘ e.symm)) (e p)
    Module.finrank ℝ B.ker = Module.finrank ℝ A →
    ∀ (W : Submodule ℝ E), IsCompl W B.ker →
    ∀ (S : W ≃L[ℝ] (P × N)),
    (∀ w : W, (2⁻¹ : ℝ) * B w w = signedHeight (S w)) →
    (Subsingleton P ∨ 1 < Module.rank ℝ P) →
    (Subsingleton N ∨ 1 < Module.rank ℝ N) →
    LocalHeightModelAt h p := by
  let e := chartAt E p
  let k := e.symm.trans κ
  have hpe : p ∈ e.source := mem_chart_source E p
  have hy : e p ∈ e.target := e.mapsTo hpe
  have heInv : e.symm (e p) = p := e.left_inv hpe
  have hk : e p ∈ k.source := by
    change e p ∈ (e.symm.trans κ).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy, show e.symm (e p) ∈ κ.source from heInv.symm ▸ hp⟩
  have hkval : k (e p) = (u, 0) := by
    change κ (e.symm (e p)) = (u, 0)
    rw [heInv, hu]
  obtain ⟨hhc,hkc,hi⟩ := coordinate_flattening_calculus hh p κ hp hκ hκs
  rw [hu] at hi
  have hh1 : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 h := hh.of_le (by norm_num)
  have hslice := eventual_fderiv_zero_of_manifold_critical_slice hh1 p κ hp hu hcrit
  dsimp only
  intro hd W hW S hS hP hN
  exact localHeightModelAt_of_coordinate_flattening h e hpe k hk hkval hhc hkc hi hslice hd W hW S hS hP hN

end CannasHarness.Smooth.Ch27SmoothCriticalChartLocal
