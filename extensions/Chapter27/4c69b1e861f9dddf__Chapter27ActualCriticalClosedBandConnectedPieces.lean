import CannasHarness.Chapter27CompactSourceConnectedQuotientFibers
import CannasHarness.Chapter27OriginalCircleActualCompactLevelCrossing
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
open Ch27ActualLevelGluing Ch27OriginalLevelGerms
universe u
variable {M : Type u} [TopologicalSpace M]

/-- A finite family of actual pairwise disjoint closed connected
pieces covering the ORIGINAL closed band. Each of its actual level
intersections is empty or connected. These are original point sets,
not abstract incidence vertices or postulated charts. -/
structure ActualClosedBandLayer (f : M → ℝ) (a b : ℝ) where
  Index : Type u
  finiteIndex : Finite Index
  piece : Index → Set M
  closed : ∀ i, IsClosed (piece i)
  connected : ∀ i, IsConnected (piece i)
  disjoint : Pairwise (Disjoint on piece)
  cover : (⋃ i, piece i) = f ⁻¹' (Icc a b)
  level : ∀ i, ∀ t ∈ Icc a b,
    (piece i ∩ f ⁻¹' {t})=∅ ∨ IsConnected (piece i ∩ f ⁻¹' {t})

/-- The precise closed scalar range resulting from an actual center
level and its two truth-valued availability flags. -/
theorem actual_closed_available_side_interval (a c b : ℝ) (hac : a≤c) (hcb : c≤b)
    (down up : Prop) [Decidable down] [Decidable up] :
    Icc a b ∩ {t | t=c ∨ (t<c ∧ down) ∨ (c<t ∧ up)} =
      Icc (if down then a else c) (if up then b else c) := by
  ext t
  constructor
  · rintro ⟨ht,hs⟩
    refine ⟨?_,?_⟩
    · by_cases h : down
      · rw [if_pos h]; exact ht.1
      · rw [if_neg h]
        rcases hs with he | ⟨_h,hd⟩ | ⟨hu,_h⟩
        · exact he.ge
        · exact (h hd).elim
        · exact hu.le
    · by_cases h : up
      · rw [if_pos h]; exact ht.2
      · rw [if_neg h]
        rcases hs with he | ⟨hd,_h⟩ | ⟨_h,hu⟩
        · exact he.le
        · exact hd.le
        · exact (h hu).elim
  · intro ht
    have ha : a≤(if down then a else c) := by split_ifs <;> first | exact le_rfl | exact hac
    have hb : (if up then b else c)≤b := by split_ifs <;> first | exact le_rfl | exact hcb
    refine ⟨⟨ha.trans ht.1,ht.2.trans hb⟩,?_⟩
    rcases lt_trichotomy t c with hl | he | hg
    · refine Or.inr (Or.inl ⟨hl,?_⟩)
      by_contra! hn
      exact (not_le.mpr hl) (by simpa only [if_neg hn] using ht.1)
    · exact Or.inl he
    · refine Or.inr (Or.inr ⟨hg,?_⟩)
      by_contra! hn
      exact (not_le.mpr hg) (by simpa only [if_neg hn] using ht.2)

/-- The verified ORIGINAL crossing leads to genuine connected
chambers over any sufficiently short CLOSED interval containing its
center. Each chamber is a closed compact subset of the original
manifold and maps onto a real closed interval (possibly singleton).
Its actual connected nonempty fibers imply that the whole chamber
is connected by the actual closed quotient argument. -/
theorem actual_crossing_has_connected_closed_layers [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (c : ℝ) [Finite (ConnectedComponents (f ⁻¹' ({c} : Set ℝ)))]
    (h : ActualCompactLevelCrossing f c) :
    ∃ ε>0, ∀ a b : ℝ, c-ε<a → a≤c → c≤b → b<c+ε →
      Nonempty (ActualClosedBandLayer f a b) := by
  classical
  obtain ⟨r,_hr,W,hW,hWd,_hWc,ε,hε,H⟩ := h
  refine ⟨ε,hε,?_⟩
  intro a b ha hac hcb hb
  let T := ConnectedComponents (f ⁻¹' ({c} : Set ℝ))
  let B := f ⁻¹' Icc a b
  let C (i : T) := W i ∩ B
  have hB : IsClosed B := isClosed_Icc.preimage hf
  have hWidth (t : ℝ) (ht : t∈Icc a b) : |t-c|<ε :=
    abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hBC : B⊆⋃ i, W i := fun q hq =>
    (H (f q) (hWidth _ hq)).1 (mem_singleton_iff.mpr rfl)
  have hCover : ⋃ i, C i=B := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      exact hi.2
    · intro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hBC hq)
      exact mem_iUnion.mpr ⟨i,hi,hq⟩
  have hCls (i : T) : IsClosed (C i) := by
    have hEq : C i = B ∩ (⋃ j : {j : T // j≠i}, W j.1)ᶜ := by
      ext q
      constructor
      · rintro ⟨hqi,hqB⟩
        refine ⟨hqB,?_⟩
        intro hq
        obtain ⟨j,hqj⟩ := mem_iUnion.mp hq
        exact Set.disjoint_left.mp (hWd j.2) hqj hqi
      · rintro ⟨hqB,hq⟩
        obtain ⟨j,hqj⟩ := mem_iUnion.mp (hBC hqB)
        have heq : j=i := by
          by_contra! hn
          exact hq (mem_iUnion.mpr ⟨⟨j,hn⟩,hqj⟩)
        exact ⟨heq ▸ hqj,hqB⟩
    rw [hEq]
    exact hB.inter (isOpen_iUnion (fun j : {j : T // j≠i} => hW j.1)).isClosed_compl
  have hFib (i : T) (t : ℝ) (ht : t∈Icc a b) : C i∩f ⁻¹' {t}=W i∩f ⁻¹' {t} := by
    ext q
    constructor
    · rintro ⟨⟨hq,_hB⟩,hqt⟩
      exact ⟨hq,hqt⟩
    · rintro ⟨hq,hqt⟩
      have he : f q=t := mem_singleton_iff.mp hqt
      have hqB : f q∈Icc a b := he.symm ▸ ht
      exact ⟨⟨hq,hqB⟩,hqt⟩
  have hConn (i : T) : IsConnected (C i) := by
    let down := (actualLevelSideProfile f c (r i).1).1
    let up := (actualLevelSideProfile f c (r i).1).2
    let l := if down then a else c
    let u := if up then b else c
    have hlam : l≤c := by dsimp [l]; split_ifs <;> first | exact hac | exact le_rfl
    have huam : c≤u := by dsimp [u]; split_ifs <;> first | exact hcb | exact le_rfl
    have hi : f '' C i=Icc l u := by
      rw [← actual_closed_available_side_interval a c b hac hcb down up]
      ext t
      constructor
      · rintro ⟨q,hq,hqt⟩
        have ht : t∈Icc a b := hqt ▸ hq.2
        have Ht := ((H t (hWidth t ht)).2.1 i).2
        exact ⟨ht,Ht.mp ⟨q,hq.1,mem_singleton_iff.mpr hqt⟩⟩
      · rintro ⟨ht,hs⟩
        have Ht := ((H t (hWidth t ht)).2.1 i).2
        obtain ⟨q,hq,hqt⟩ := Ht.mpr hs
        have he : f q=t := mem_singleton_iff.mp hqt
        exact ⟨q,⟨hq,by change f q∈Icc a b; rwa [he]⟩,he⟩
    apply actual_compact_set_connected_of_image_and_fibers (C i) (hCls i).isCompact f hf.continuousOn
    · rw [hi]
      exact isConnected_Icc (hlam.trans huam)
    · intro t ht
      obtain ⟨q,hq,hqt⟩ := ht
      have ht' : t∈Icc a b := hqt ▸ hq.2
      rw [hFib i t ht']
      rcases ((H t (hWidth t ht')).2.1 i).1 with hEmpty | hPath
      · have hex : q∈W i∩f ⁻¹' {t} := ⟨hq.1,mem_singleton_iff.mpr hqt⟩
        rw [hEmpty] at hex
        exact False.elim hex
      · exact hPath.isConnected
  refine ⟨⟨T,inferInstance,C,hCls,hConn,?_,hCover,?_⟩⟩
  · intro i j hij
    exact Disjoint.mono inter_subset_left inter_subset_left (hWd hij)
  · intro i t ht
    rw [hFib i t ht]
    exact (((H t (hWidth t ht)).2.1 i).1).imp id IsPathConnected.isConnected

#print axioms ActualClosedBandLayer
#print axioms actual_closed_available_side_interval
#print axioms actual_crossing_has_connected_closed_layers
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
