import CannasHarness.CodexAIGCChapter27PersistentLevelOverlaps
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Topology.Ch27HeightBoxGluing
open CannasHarness.Chapter27LocalHeightSigns CannasHarness.Chapter27SignedHeightInterval
open CannasHarness.Chapter27PersistentLevelOverlaps

/-- Local signed box data for all points of a scalar height. The final
central-slice condition is what promotes the local flags to invariants of
connected level components. -/
def HeightBoxProvider {M : Type*} [TopologicalSpace M] (H : M → ℝ) : Prop :=
  ∀ p : M, ∃ pos neg : Prop, ∀ W : Set M, IsOpen W → p ∈ W →
    ∃ (U : Set M) (r : ℝ), 0 < r ∧ IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      IsPathConnected U ∧
      H '' U = (fun t : ℝ ↦ H p + t) '' signedHeightInterval pos neg r ∧
      (∃ σ : ℝ → M, ContinuousOn σ (H '' U) ∧ σ (H p) = p ∧
        ∀ t ∈ H '' U, σ t ∈ U ∧ H (σ t) = t) ∧
      (∀ t : ℝ, {q ∈ U | H q = t}.Nonempty → IsPathConnected {q ∈ U | H q = t}) ∧
      ∀ q ∈ U, H q = H p →
        (HasLocalRight H q ↔ pos) ∧ (HasLocalLeft H q ↔ neg)

private theorem locallyConstantProp_on_preconnected {M : Type*} [TopologicalSpace M]
    {C : Set M} (hC : IsPreconnected C) (P : M → Prop)
    (hloc : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ C → (P y ↔ P x))
    {x y : M} (hx : x ∈ C) (hy : y ∈ C) : (P y ↔ P x) := by
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  let s : Set C := {z | P z.val}
  have ho : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨U,ho,hmem,hU⟩ := hloc q.val q.property
    refine mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds hmem) ?_
    intro z hz
    exact (hU z.val hz z.property).mpr hq
  have hc : IsClosed s := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨U,ho,hmem,hU⟩ := hloc q.val q.property
    refine mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds hmem) ?_
    intro z hz hp
    exact hq ((hU z.val hz z.property).mp hp)
  have h : IsClopen s := ⟨hc,ho⟩
  change (⟨y,hy⟩ : C) ∈ s ↔ (⟨x,hx⟩ : C) ∈ s
  rcases isClopen_iff.mp h with h | h <;> rw [h] <;> simp

variable {M : Type*} [TopologicalSpace M]

/-- Local signs at every point of a connected subset of a level coincide. -/
theorem HeightBoxProvider.constantOnLevel (H : M → ℝ) (hbox : HeightBoxProvider H)
    (c : ℝ) (C : Set M) (hsub : C ⊆ H ⁻¹' {c}) (hc : IsPreconnected C)
    (x : M) (hx : x ∈ C) (y : M) (hy : y ∈ C) :
    (HasLocalRight H y ↔ HasLocalRight H x) ∧
    (HasLocalLeft H y ↔ HasLocalLeft H x) := by
  have hh (p : M) (hp : p ∈ C) : H p = c := hsub hp
  have localOnC (p : M) (hp : p ∈ C) :
      ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, q ∈ C →
        (HasLocalRight H q ↔ HasLocalRight H p) ∧
        (HasLocalLeft H q ↔ HasLocalLeft H p) := by
    obtain ⟨pos,neg,h⟩ := hbox p
    obtain ⟨U,_r,_hr,ho,hpU,_,_,_,_,_,hU⟩ := h univ isOpen_univ (mem_univ _)
    have hpSign := hU p hpU rfl
    refine ⟨U,ho,hpU,fun q hqU hqC ↦ ?_⟩
    have hqSign := hU q hqU ((hh q hqC).trans (hh p hp).symm)
    exact ⟨hqSign.1.trans hpSign.1.symm,hqSign.2.trans hpSign.2.symm⟩
  constructor
  · refine locallyConstantProp_on_preconnected hc (HasLocalRight H) (fun p hp ↦ ?_) hx hy
    obtain ⟨U,ho,hpU,hU⟩ := localOnC p hp
    exact ⟨U,ho,hpU,fun q hq hqc ↦ (hU q hq hqc).1⟩
  · refine locallyConstantProp_on_preconnected hc (HasLocalLeft H) (fun p hp ↦ ?_) hx hy
    obtain ⟨U,ho,hpU,hU⟩ := localOnC p hp
    exact ⟨U,ho,hpU,fun q hq hqc ↦ (hU q hq hqc).2⟩

/-- A compact preconnected part of a level has a received open neighborhood
with preconnected slices at every sufficiently nearby height. -/
theorem HeightBoxProvider.glueCompactLevel (H : M → ℝ) (hbox : HeightBoxProvider H)
    (c : ℝ) (C W : Set M) (p : M) (hp : p ∈ C)
    (hc : C ⊆ H ⁻¹' {c}) (hK : IsCompact C) (hC : IsPreconnected C)
    (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ (O : Set M) (d : ℝ), IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ 0 < d ∧
      ∀ t, |t-c| < d → IsPreconnected (levelCut H O t) := by
  classical
  have hh (q : C) : H q.val = c := hc q.property
  have hboxes (q : C) := hbox q.val
  choose pos neg boxes using hboxes
  have hboxes' (q : C) := boxes q W hW (hCW q.property)
  choose U r hr ho hxU hUW _hpc hi _hsec hslice hsign using hboxes'
  have hintr (x : C) : (HasLocalRight H x.val ↔ pos x) ∧ (HasLocalLeft H x.val ↔ neg x) :=
    hsign x x.val (hxU x) rfl
  have hcSign (x : M) (hx : x ∈ C) :
      (HasLocalRight H x ↔ HasLocalRight H p) ∧ (HasLocalLeft H x ↔ HasLocalLeft H p) :=
    HeightBoxProvider.constantOnLevel H hbox c C hc hC p hp x hx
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

end CannasHarness.Topology.Ch27HeightBoxGluing
