import CannasHarness.CodexAIGCChapter27CompactBandExhaustion
import CannasHarness.CodexAIGCChapter27CriticalHeightGerm

set_option autoImplicit false
set_option warningAsError true
open Set
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Refine one group of a disjoint central cover by a prescribed open
neighborhood of its central part. Its nearby slices stay inside that
neighborhood, even if the original group was not relatively compact. -/
theorem nearby_group_subset_open_refinement {B : Type*}
    [TopologicalSpace B] [T2Space B]
    (h : X → B) (hh : Continuous h) (c : B)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hc : h ⁻¹' {c} ⊆ ⋃ i, U i) (i : ι) {V : Set X} (hV : IsOpen V)
    (hcV : U i ∩ h ⁻¹' {c} ⊆ V) :
    ∃ J : Set B, IsOpen J ∧ c ∈ J ∧ U i ∩ h ⁻¹' J ⊆ V := by
  let W : Set X := (U i ∩ V) ∪ ⋃ j, ⋃ (_ : i ≠ j), U j
  have hW : IsOpen W := ((hU i).inter hV).union
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ : i ≠ j ↦ hU j)
  have hcover : univ ∩ h ⁻¹' {c} ⊆ W := by
    intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp (hc hx.2)
    by_cases e : i = j
    · subst j
      exact Or.inl ⟨hxj, hcV ⟨hxj, hx.2⟩⟩
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨e, hxj⟩⟩)
  obtain ⟨J, hJ, hcJ, hb⟩ := compact_band_exhaustion h hh isCompact_univ hW c hcover
  refine ⟨J, hJ, hcJ, ?_⟩
  intro x hx
  rcases hb ⟨mem_univ x, hx.2⟩ with h | h
  · exact h.2
  · obtain ⟨j, hj⟩ := mem_iUnion.mp h
    obtain ⟨hij, hxj⟩ := mem_iUnion.mp hj
    exact (Set.disjoint_left.mp (hd hij) hx.1 hxj).elim

/-- Pointwise absence on a group's whole central part gives uniform
emptiness of its nearby slices on the excluded side. -/
theorem nearby_group_empty_on_absent_side
    (h : X → ℝ) (hh : Continuous h) (c : ℝ)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hc : h ⁻¹' {c} ⊆ ⋃ i, U i) (i : ι) (right : Bool)
    (ha : ∀ x ∈ U i ∩ h ⁻¹' {c}, SideAbsent h x right) :
    ∃ J : Set ℝ, IsOpen J ∧ c ∈ J ∧
      ∀ t ∈ J ∩ heightSide c right, U i ∩ h ⁻¹' {t} = ∅ := by
  let V : Set X := ⋃ W : {W : Set X // IsOpen W ∧
      Disjoint (h '' W) (heightSide c right)}, W.val
  have hV : IsOpen V := isOpen_iUnion fun W ↦ W.property.1
  have hcV : U i ∩ h ⁻¹' {c} ⊆ V := by
    intro x hx
    obtain ⟨W, hW, hxW, hdW⟩ := ha x hx
    have hxc : h x = c := hx.2
    rw [hxc] at hdW
    exact mem_iUnion.mpr ⟨⟨W, hW, hdW⟩, hxW⟩
  obtain ⟨J, hJ, hcJ, hj⟩ := nearby_group_subset_open_refinement h hh c U hU hd hc i hV hcV
  refine ⟨J, hJ, hcJ, ?_⟩
  intro t ht
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxt : h x = t := hx.2
  have hxJ : h x ∈ J := hxt.symm ▸ ht.1
  obtain ⟨W, hxW⟩ := mem_iUnion.mp (hj ⟨hx.1, hxJ⟩)
  exact Set.disjoint_left.mp W.property.2 ⟨x, hxW, hxt⟩ ht.2

end CannasHarness.Smooth.Ch27CriticalHeight
