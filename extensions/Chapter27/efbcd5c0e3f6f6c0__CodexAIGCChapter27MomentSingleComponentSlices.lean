import CannasHarness.CodexAIGCChapter27MomentFiniteLevelComponents
import CannasHarness.CodexAIGCChapter27CompactLevelBand
import CannasHarness.CodexAIGCChapter27MomentGluedLevelSlices

open Set
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentSingleComponentSlices

open Ch27MomentFiniteLevelComponents Ch27MomentGluedLevelSlices
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open CannasHarness.Chapter27CompactLevelBand CannasHarness.Chapter27PersistentLevelOverlaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Near a central component in an actual compact moment slab, a common
open band has that component as its central slice and has exactly one
whole connected component in every nonempty nearby slice. No global
connectedness of the level or injectivity of the quotient is assumed. -/
theorem actualMomentComponent_compactSlab_singleComponentSlices (n : ℕ) [T2Space M] :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n) (p : M),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (r : ℝ) (_hr : 0 < r) (_hS : IsCompact (H ⁻¹' Icc (H p-r) (H p+r))),
      ∃ (W : Set M) (d : ℝ), IsOpen W ∧ 0 < d ∧ d ≤ r ∧
        W ⊆ H ⁻¹' Ioo (H p-d) (H p+d) ∧
        levelCut H W (H p) = connectedComponentIn (H ⁻¹' {H p}) p ∧
        ∀ t : ℝ, ∀ q ∈ levelCut H W t,
          levelCut H W t = connectedComponentIn (H ⁻¹' {t}) q := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X p
  dsimp only
  intro r hr hS
  let H : M → ℝ := fun q ↦ μ q X
  let c := H p
  let F := H ⁻¹' {c}
  let C := connectedComponentIn F p
  let L : (TorusVector n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hSmooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H := L.contDiff.contMDiff.comp hm.smooth
  have hH : Continuous H := hSmooth.continuous
  have hF : IsCompact F := hS.of_isClosed_subset (isClosed_singleton.preimage hH) (by
    intro z hz
    have hh : H z = c := hz
    change H p-r ≤ H z ∧ H z ≤ H p+r
    rw [hh]
    exact ⟨by dsimp [c]; linarith,by dsimp [c]; linarith⟩)
  have hpF : p ∈ F := rfl
  obtain ⟨hFin,hEach⟩ := actualMomentComponent_compactLevel_finite_components n ψ w μ hm hψ X c hF
  have hFr : IsCompact (F \ C) := compact_diff_component_of_finite hpF hFin hEach
  have hCd : Disjoint C (F \ C) := Set.disjoint_left.mpr (fun _ hx hy ↦ hy.2 hx)
  obtain ⟨U,V,hoU,hoV,hCU,hFV,hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hEach p hpF) hFr hCd
  obtain ⟨O,d₁,hoO,hCO,hOU,hd₁,hOpre⟩ :=
    actualMomentComponent_glue_boxes_at_compact_connected_level n ψ w μ hm hψ X c C U p
      (mem_connectedComponentIn hpF) (connectedComponentIn_subset _ _)
      (hEach p hpF) isPreconnected_connectedComponentIn hoU hCU
  have hFcover : F ⊆ O ∪ V := by
    intro z hz
    by_cases h : z ∈ C
    · exact Or.inl (hCO h)
    · exact Or.inr (hFV ⟨hz,h⟩)
  obtain ⟨e,he,her,heCover⟩ := compactSlab_shrink_into_open H hH c r hr hS
    (O ∪ V) (hoO.union hoV) hFcover
  let d := min d₁ e
  have hd : 0 < d := lt_min hd₁ he
  let J := H ⁻¹' Ioo (c-d) (c+d)
  let W := O ∩ J
  have hJ_e : J ⊆ H ⁻¹' Ioo (c-e) (c+e) := by
    rintro z ⟨hz₁,hz₂⟩
    exact ⟨by linarith [min_le_right d₁ e],by linarith [min_le_right d₁ e]⟩
  have hW_U : W ⊆ U := inter_subset_left.trans hOU
  have hWC : levelCut H W c = C := by
    apply subset_antisymm
    · rintro z ⟨hz,hzF⟩
      by_contra hzC
      exact Set.disjoint_left.mp hUV (hW_U hz) (hFV ⟨hzF,hzC⟩)
    · intro z hz
      have hzF : z ∈ F := connectedComponentIn_subset _ _ hz
      have hzc : H z = c := hzF
      have hzJ : z ∈ J := by
        change c-d < H z ∧ H z < c+d
        rw [hzc]
        exact ⟨by linarith,by linarith⟩
      exact ⟨⟨hCO hz,hzJ⟩,hzF⟩
  refine ⟨W,d,hoO.inter (isOpen_Ioo.preimage hH),hd,
    (min_le_right d₁ e).trans her,inter_subset_right,hWC,?_⟩
  intro t q hq
  have hqt : H q = t := hq.2
  have htJ : t ∈ Ioo (c-d) (c+d) := hqt ▸ hq.1.2
  have hAbs : |t-c| < d₁ := by
    rw [abs_lt]
    exact ⟨by linarith [min_le_left d₁ e,htJ.1],by linarith [min_le_left d₁ e,htJ.2]⟩
  let Cq := connectedComponentIn (H ⁻¹' {t}) q
  have hCqJ : Cq ⊆ J := by
    intro z hz
    have hzF : z ∈ H ⁻¹' {t} := connectedComponentIn_subset (H ⁻¹' {t}) q hz
    have hzt : H z = t := hzF
    change H z ∈ Ioo (c-d) (c+d)
    rwa [hzt]
  have hCqO : Cq ⊆ O :=
    IsPreconnected.subset_left_of_subset_union hoO hoV
      (hUV.mono_left hOU) ((hCqJ.trans hJ_e).trans heCover)
      ⟨q,mem_connectedComponentIn hq.2,hq.1.1⟩ isPreconnected_connectedComponentIn
  have hCqW : Cq ⊆ W := fun z hz ↦ ⟨hCqO hz,hCqJ hz⟩
  have hEq : levelCut H W t = levelCut H O t := by
    apply subset_antisymm
    · rintro z ⟨hz,hzt⟩
      exact ⟨hz.1,hzt⟩
    · rintro z hz
      have hzt : H z = t := hz.2
      refine ⟨⟨hz.1,?_⟩,hz.2⟩
      change H z ∈ Ioo (c-d) (c+d)
      rwa [hzt]
  apply subset_antisymm
  · exact ((hEq.symm ▸ hOpre t hAbs) : IsPreconnected (levelCut H W t)).subset_connectedComponentIn hq inter_subset_right
  · exact fun z hz ↦ ⟨hCqW hz,connectedComponentIn_subset _ _ hz⟩

end CannasHarness.Smooth.Ch27MomentSingleComponentSlices
