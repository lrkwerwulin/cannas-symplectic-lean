import CannasHarness.CodexAIGCChapter27MomentFiniteLevelComponents
import CannasHarness.CodexAIGCChapter27CompactLevelBand

open Set
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentSaturatedLevelBand

open Ch27MomentFiniteLevelComponents Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open CannasHarness.Chapter27CompactLevelBand

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- In a compact slab for the actual moment component, the chosen central
component has an open saturated band neighborhood. Saturation is by
connected components of the fibers, not by the fibers themselves. -/
theorem actualMomentComponent_compactSlab_open_saturated_band (n : ℕ) [T2Space M] :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n) (p : M),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (r : ℝ) (_hr : 0 < r) (_hS : IsCompact (H ⁻¹' Icc (H p-r) (H p+r))),
        ∃ (W : Set M) (d : ℝ), IsOpen W ∧ 0 < d ∧ d ≤ r ∧
          W ⊆ H ⁻¹' Ioo (H p-d) (H p+d) ∧
          W ∩ H ⁻¹' {H p} = connectedComponentIn (H ⁻¹' {H p}) p ∧
          ∀ q ∈ W, connectedComponentIn (H ⁻¹' {H q}) q ⊆ W := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p
  dsimp only
  intro r hr hS
  let H : M → ℝ := fun q ↦ μ q X
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hSmooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := L.contDiff.contMDiff.comp hm.smooth
  have hH : Continuous H := hSmooth.continuous
  let c := H p
  let F := H ⁻¹' {c}
  have hFc : IsClosed F := isClosed_singleton.preimage hH
  have hF : IsCompact F := hS.of_isClosed_subset hFc (by
    intro z hz
    have hh : H z = c := hz
    change H p-r ≤ H z ∧ H z ≤ H p+r
    rw [hh]
    exact ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩)
  obtain ⟨hFin,hEach⟩ := actualMomentComponent_compactLevel_finite_components n ψ w μ hm hψ X c hF
  obtain ⟨U,V,d,hoU,hoV,hUV,hd,hdr,hUF,hcover⟩ :=
    compactSlab_isolate_level_component H hH c r hr hS p rfl hFin hEach
  let B := H ⁻¹' Ioo (c-d) (c+d)
  have hcB : F ⊆ B := by
    intro x hx
    have hh : H x = c := hx
    change c-d < H x ∧ H x < c+d
    rw [hh]
    exact ⟨by linarith,by linarith⟩
  refine ⟨U ∩ B,d,hoU.inter (isOpen_Ioo.preimage hH),hd,hdr,inter_subset_right,?_,?_⟩
  · change (U ∩ B) ∩ F = connectedComponentIn F p
    rw [Set.inter_assoc, inter_eq_right.mpr hcB, hUF]
  · intro q hq
    let C := connectedComponentIn (H ⁻¹' {H q}) q
    have hFq : q ∈ H ⁻¹' {H q} := rfl
    have hCB : C ⊆ B := by
      intro z hz
      have hzF : z ∈ H ⁻¹' {H q} := connectedComponentIn_subset (H ⁻¹' {H q}) q hz
      have hh : H z = H q := hzF
      change c-d < H z ∧ H z < c+d
      rw [hh]
      exact hq.2
    have hCU : C ⊆ U :=
      IsPreconnected.subset_left_of_subset_union hoU hoV hUV (hCB.trans hcover)
        ⟨q,mem_connectedComponentIn hFq,hq.1⟩ isPreconnected_connectedComponentIn
    exact fun z hz ↦ ⟨hCU hz,hCB hz⟩

end CannasHarness.Smooth.Ch27MomentSaturatedLevelBand
