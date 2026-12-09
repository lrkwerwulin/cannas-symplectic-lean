import CannasHarness.CodexAIGCChapter27CriticalSlicePullbackNative

set_option autoImplicit false
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27ManifoldFlatteningCalculus

variable {E Y M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 3 M]

/-- Actual composition of a supplied smooth local flattening with the
preferred chart provides all three smoothness witnesses on the correct
ambient coordinate representatives and their genuine inverses. -/
theorem coordinate_flattening_calculus
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h) (p : M)
    (κ : OpenPartialHomeomorph M Y) (hp : p ∈ κ.source)
    (hκ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Y) 3 κ κ.source)
    (hκs : ContMDiffOn 𝓘(ℝ,Y) 𝓘(ℝ,E) 3 κ.symm κ.target) :
    let e := chartAt E p
    let k := e.symm.trans κ
    ContDiffAt ℝ 3 (h ∘ e.symm) (e p) ∧ DifferentiableAt ℝ k (e p) ∧
      ContDiffAt ℝ 3 k.symm (κ p) := by
  let e := chartAt E p
  let k := e.symm.trans κ
  have heS : p ∈ e.source := mem_chart_source E p
  have heT : e p ∈ e.target := e.mapsTo heS
  have hκT : κ p ∈ κ.target := κ.mapsTo hp
  have heInv : e.symm (e p) = p := e.left_inv heS
  have hκInv : κ.symm (κ p) = p := κ.left_inv hp
  have hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 e e.source := contMDiffOn_chart
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 e.symm e.target := contMDiffOn_chart_symm
  have heDiff : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 3 e p :=
    hf.contMDiffAt (e.open_source.mem_nhds heS)
  have heSDiff : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 3 e.symm (e p) :=
    hi.contMDiffAt (e.open_target.mem_nhds heT)
  have hκDiff : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Y) 3 κ (e.symm (e p)) := by
    rw [heInv]
    exact hκ.contMDiffAt (κ.open_source.mem_nhds hp)
  have hκSDiff : ContMDiffAt 𝓘(ℝ,Y) 𝓘(ℝ,E) 3 κ.symm (κ p) :=
    hκs.contMDiffAt (κ.open_target.mem_nhds hκT)
  have hh' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 3 h (e.symm (e p)) := hh.contMDiffAt
  have he' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) 3 e (κ.symm (κ p)) := by
    rw [hκInv]
    exact heDiff
  refine ⟨(hh'.comp (e p) heSDiff).contDiffAt, ?_, ?_⟩
  · change DifferentiableAt ℝ (κ ∘ e.symm) (e p)
    exact ((hκDiff.comp (e p) heSDiff).contDiffAt).differentiableAt (by norm_num)
  · change ContDiffAt ℝ 3 (e ∘ κ.symm) (κ p)
    exact (he'.comp (κ p) hκSDiff).contDiffAt

end CannasHarness.Smooth.Ch27ManifoldFlatteningCalculus
