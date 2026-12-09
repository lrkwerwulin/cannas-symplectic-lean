import CannasHarness.CodexAIGCChapter27CriticalSlicePullbackNative
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
open Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27CriticalSliceGermNative

open Ch27CriticalSlicePullbackNative

variable {E A V M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedAddCommGroup V]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]

/-- A genuine chart flattening the manifold critical locus supplies the
actual eventual critical-slice derivative in the original stock chart.
Only the implication along the zero-normal slice is required. -/
theorem eventual_fderiv_zero_of_manifold_critical_slice
    {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 h) (p : M)
    (κ : OpenPartialHomeomorph M (A × V)) (hp : p ∈ κ.source)
    {u : A} (hcenter : κ p = (u, 0))
    (hcrit : ∀ q ∈ κ.source, (κ q).2 = 0 →
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0) :
    let e := chartAt E p
    let k := e.symm.trans κ
    ∀ᶠ z in 𝓝 u, fderiv ℝ (h ∘ e.symm) (k.symm (z, 0)) = 0 := by
  let e := chartAt E p
  let k := e.symm.trans κ
  have hpe : p ∈ e.source := mem_chart_source E p
  have hpu : (u, 0) ∈ k.target := by
    change (u, 0) ∈ (e.symm.trans κ).target
    rw [OpenPartialHomeomorph.trans_target, ← hcenter]
    refine ⟨κ.mapsTo hp, ?_⟩
    change κ.symm (κ p) ∈ e.source
    rw [κ.left_inv hp]
    exact hpe
  have hcon : Continuous fun z : A ↦ (z, (0 : V)) :=
    continuous_id.prodMk continuous_const
  have hevent : ∀ᶠ z in 𝓝 u, (z, (0 : V)) ∈ k.target :=
    hcon.continuousAt (k.open_target.mem_nhds hpu)
  filter_upwards [hevent] with z hz
  change fderiv ℝ (h ∘ e.symm) (k.symm (z, 0)) = 0
  change (z, (0 : V)) ∈ (e.symm.trans κ).target at hz
  rw [OpenPartialHomeomorph.trans_target] at hz
  have hzκ : (z, (0 : V)) ∈ κ.target := hz.1
  have hqe : κ.symm (z, (0 : V)) ∈ e.source := hz.2
  have hback : k.symm (z, (0 : V)) = e (κ.symm (z, 0)) := rfl
  rw [hback]
  apply fderiv_coordinate_height_eq_zero_of_critical hh p (e.mapsTo hqe)
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h (e.symm (e (κ.symm (z, 0)))) = 0
  rw [e.left_inv hqe]
  exact hcrit _ (κ.mapsTo_symm hzκ) (congrArg Prod.snd (κ.right_inv hzκ))

end CannasHarness.Smooth.Ch27CriticalSliceGermNative
