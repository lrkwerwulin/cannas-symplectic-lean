import CannasHarness.CodexAIGCChapter27LocalHeightSigns
import Mathlib.Topology.Connected.Basic
import Mathlib.Order.Filter.Finite

open Set Filter Relation
open scoped Topology

namespace CannasHarness.Chapter27PersistentLevelOverlaps

open Chapter27LocalHeightSigns

variable {M ι : Type*} [TopologicalSpace M]

abbrev levelCut (H : M → ℝ) (U : Set M) (t : ℝ) : Set M := U ∩ H ⁻¹' {t}

/-- The connected nerve of the open cover on the central subset persists
whenever its actual pairwise overlaps survive in the new level. -/
theorem cover_preconnected_of_preserving_edges {C : Set M}
    (hC : IsPreconnected C) (U B : ι → Set M)
    (ho : ∀ i, IsOpen (U i)) (hCov : C ⊆ ⋃ i, U i)
    (hne : ∀ i, (U i ∩ C).Nonempty)
    (hEdge : ∀ i j, (U i ∩ U j ∩ C).Nonempty → (B i ∩ B j).Nonempty)
    (hB : ∀ i, IsPreconnected (B i)) : IsPreconnected (⋃ i, B i) := by
  let V : ι → Set C := fun i ↦ Subtype.val ⁻¹' U i
  have hV : (⋃ i, V i) = univ := by
    ext x
    constructor
    · intro _
      exact mem_univ _
    · intro _
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov x.property)
      exact mem_iUnion.mpr ⟨i,hi⟩
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hVpre : IsPreconnected (⋃ i, V i) := by rw [hV]; exact isPreconnected_univ
  have hVo (i : ι) : IsOpen (V i) := (ho i).preimage continuous_subtype_val
  have hVne (i : ι) : (V i).Nonempty := by
    obtain ⟨x,hx,hxC⟩ := hne i
    exact ⟨⟨x,hxC⟩,hx⟩
  apply IsPreconnected.iUnion_of_reflTransGen hB
  intro i j
  have hT := hVpre.transGen_of_iUnion hVo i j (hVne i) (hVne j)
  apply (hT.mono ?_).to_reflTransGen
  intro a b hab
  obtain ⟨x,hxa,hxb⟩ := hab
  exact hEdge a b ⟨x.val,⟨hxa,hxb⟩,x.property⟩

/-- Finite overlap witnesses persist uniformly on each admitted side
of the central height. No assumption that points off the central set
have the same local signs is needed. -/
theorem finite_cover_edges_persist [Finite ι] (H : M → ℝ) (c : ℝ)
    (C : Set M) (hC : C ⊆ H ⁻¹' {c}) (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (pos neg : Prop)
    (hR : ∀ x ∈ C, pos → HasLocalRight H x)
    (hL : ∀ x ∈ C, neg → HasLocalLeft H x) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, |t-c| < d → (c < t → pos) → (t < c → neg) →
      ∀ i j, (U i ∩ U j ∩ C).Nonempty →
        (levelCut H (U i) t ∩ levelCut H (U j) t).Nonempty := by
  classical
  have hev (i j : ι) :
      ∀ᶠ t in 𝓝 c, (c<t → pos) → (t<c → neg) →
        (U i ∩ U j ∩ C).Nonempty →
          (levelCut H (U i) t ∩ levelCut H (U j) t).Nonempty := by
    by_cases h : (U i ∩ U j ∩ C).Nonempty
    · obtain ⟨x,hx,hxC⟩ := h
      have hxc : H x = c := hC hxC
      have hR' : ∃ a : ℝ, 0 < a ∧ (pos → Ioo c (c+a) ⊆ H '' (U i ∩ U j)) := by
        by_cases hpos : pos
        · obtain ⟨a,ha,hs⟩ := hR x hxC hpos _ ((ho i).inter (ho j)) hx
          rw [hxc] at hs
          exact ⟨a,ha,fun _ ↦ hs⟩
        · exact ⟨1,by norm_num,fun hp ↦ (hpos hp).elim⟩
      have hL' : ∃ b : ℝ, 0 < b ∧ (neg → Ioo (c-b) c ⊆ H '' (U i ∩ U j)) := by
        by_cases hneg : neg
        · obtain ⟨b,hb,hs⟩ := hL x hxC hneg _ ((ho i).inter (ho j)) hx
          rw [hxc] at hs
          exact ⟨b,hb,fun _ ↦ hs⟩
        · exact ⟨1,by norm_num,fun hn ↦ (hneg hn).elim⟩
      obtain ⟨a,ha,ha'⟩ := hR'
      obtain ⟨b,hb,hb'⟩ := hL'
      filter_upwards [Metric.ball_mem_nhds c (lt_min ha hb)] with t ht hp hn _
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at ht
      have hm : t ∈ H '' (U i ∩ U j) := by
        rcases lt_trichotomy t c with hl | he | hg
        · exact hb' (hn hl) ⟨by linarith [min_le_right a b,ht.1],hl⟩
        · exact ⟨x,hx,hxc.trans he.symm⟩
        · exact ha' (hp hg) ⟨hg,by linarith [min_le_left a b,ht.2]⟩
      obtain ⟨y,hy,hy'⟩ := hm
      exact ⟨y,⟨hy.1,hy'⟩,⟨hy.2,hy'⟩⟩
    · exact Filter.Eventually.of_forall (fun _ _ _ h' ↦ (h h').elim)
  have hall : ∀ᶠ t in 𝓝 c, ∀ i j, (c<t → pos) → (t<c → neg) →
      (U i ∩ U j ∩ C).Nonempty → (levelCut H (U i) t ∩ levelCut H (U j) t).Nonempty :=
    Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hev i))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨d,hd,fun t ht hp hn i j h ↦ hball ?_ i j hp hn h⟩
  simpa only [Metric.mem_ball,Real.dist_eq] using ht

end CannasHarness.Chapter27PersistentLevelOverlaps
