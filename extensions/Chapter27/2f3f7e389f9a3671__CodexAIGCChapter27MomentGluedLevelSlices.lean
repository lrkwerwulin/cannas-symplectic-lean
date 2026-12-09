import CannasHarness.CodexAIGCChapter27MomentHeightBoxAll
import CannasHarness.CodexAIGCChapter27MomentConnectedHeightGerms
import CannasHarness.CodexAIGCChapter27PersistentLevelOverlaps

open Set
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentGluedLevelSlices

open CannasHarness.Chapter27LocalHeightSigns CannasHarness.Chapter27SignedHeightInterval
open CannasHarness.Chapter27PersistentLevelOverlaps
open Ch27MomentHeightBoxAll Ch27MomentConnectedHeightGerms
open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A compact connected part of a moment level can be covered by finitely
many genuine local boxes in a prescribed open neighborhood, with all
sufficiently nearby nonempty slices of their union connected. -/
theorem actualMomentComponent_glue_boxes_at_compact_connected_level (n : ℕ) [T2Space M] :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (c : ℝ) (C W : Set M) (_p : M) (_hp : _p ∈ C)
        (_hc : C ⊆ H ⁻¹' {c}) (_hK : IsCompact C) (_hC : IsPreconnected C)
        (_hW : IsOpen W) (_hCW : C ⊆ W),
        ∃ (O : Set M) (d : ℝ), IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ 0 < d ∧
          ∀ t, |t-c| < d → IsPreconnected (levelCut H O t) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  classical
  intro ψ w μ hm hψ X
  dsimp only
  intro c C W p hp hc hK hC hW hCW
  let H : M → ℝ := fun q ↦ μ q X
  have hh (q : C) : H q.val = c := hc q.property
  have hboxes (x : C) :=
    actualMomentComponent_every_point_has_height_box n ψ w μ hm hψ X x.val W hW (hCW x.property)
  choose U r pos neg hr ho hxU hUW hpc hi hsec hslice using hboxes
  have hintr (x : C) : (HasLocalRight H x.val ↔ pos x) ∧ (HasLocalLeft H x.val ↔ neg x) := by
    obtain ⟨σ,hσ,hx,hval⟩ := hsec x
    exact signedBox_iff_intrinsic H (hr x) (ho x) (hxU x) (hi x)
      σ hσ hx (fun t ht ↦ (hval t ht).2)
  have hcSign (x : M) (hx : x ∈ C) :
      (HasLocalRight H x ↔ HasLocalRight H p) ∧ (HasLocalLeft H x ↔ HasLocalLeft H p) :=
    actualMomentComponent_intrinsicSides_constantOnPreconnectedLevel n ψ w μ hm hψ X c C hc hC p hp x hx
  have hCov : C ⊆ ⋃ x : C, U x := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho hCov
  let V : (↥s) → Set M := fun i ↦ U i.val
  let O := ⋃ i, V i
  have hCO : C ⊆ O := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,hxq⟩
  have hOW : O ⊆ W := by
    rintro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    exact hUW q.val hq
  have hne (i : ↥s) : (V i ∩ C).Nonempty :=
    ⟨i.val.val,hxU i.val,i.val.property⟩
  obtain ⟨d,hd,hEdge⟩ := finite_cover_edges_persist H c C hc V (fun i ↦ ho i.val)
    (HasLocalRight H p) (HasLocalLeft H p)
    (fun x hx ↦ (hcSign x hx).1.mpr) (fun x hx ↦ (hcSign x hx).2.mpr)
  refine ⟨O,d,isOpen_iUnion (fun i ↦ ho i.val),hCO,hOW,hd,?_⟩
  intro t ht
  by_cases hnon : (levelCut H O t).Nonempty
  · obtain ⟨y,hy,hyt⟩ := hnon
    obtain ⟨i,hyI⟩ := mem_iUnion.mp hy
    have htImage : t ∈ H '' U i.val := ⟨y,hyI,hyt⟩
    rw [hi] at htImage
    obtain ⟨a,ha,hat⟩ := htImage
    have ha' : (if neg i.val then -(r i.val ^ 2) < a else 0 ≤ a) ∧
        (if pos i.val then a < r i.val ^ 2 else a ≤ 0) := ha
    have heq : c + a = t := (congrArg (fun k : ℝ ↦ k+a) (hh i.val)).symm.trans hat
    have hp' : c<t → HasLocalRight H p := by
      intro h
      have hi' : pos i.val := by
        by_contra hnp
        have hn : a ≤ 0 := by simpa only [if_neg hnp] using ha'.2
        linarith
      exact (hcSign i.val.val i.val.property).1.mp ((hintr i.val).1.mpr hi')
    have hn' : t<c → HasLocalLeft H p := by
      intro h
      have hi' : neg i.val := by
        by_contra hnn
        have hn : 0 ≤ a := by simpa only [if_neg hnn] using ha'.1
        linarith
      exact (hcSign i.val.val i.val.property).2.mp ((hintr i.val).2.mpr hi')
    have hPre (j : ↥s) : IsPreconnected (levelCut H (V j) t) := by
      by_cases hJ : (levelCut H (V j) t).Nonempty
      · exact (IsPathConnected.isConnected (hslice j.val t hJ)).isPreconnected
      · rw [Set.not_nonempty_iff_eq_empty.mp hJ]
        exact isPreconnected_empty
    have hUnion := cover_preconnected_of_preserving_edges hC V (fun i ↦ levelCut H (V i) t)
      (fun i ↦ ho i.val) hCO hne (hEdge t ht hp' hn') hPre
    have hEq : levelCut H O t = ⋃ j, levelCut H (V j) t := by
      exact Set.iUnion_inter (H ⁻¹' {t}) V
    rwa [hEq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hnon]
    exact isPreconnected_empty

end CannasHarness.Smooth.Ch27MomentGluedLevelSlices
