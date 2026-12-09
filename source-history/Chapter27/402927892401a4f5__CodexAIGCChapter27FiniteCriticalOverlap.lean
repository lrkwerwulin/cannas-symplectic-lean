import CannasHarness.CodexAIGCChapter27ComponentHeightSides

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

private theorem signedBand_mono {c δ ε : ℝ} (hle : δ ≤ ε) (right : Bool) :
    signedBand c δ right ⊆ signedBand c ε right := by
  intro t ht
  cases right
  · exact ⟨lt_of_le_of_lt (sub_le_sub_left hle _) ht.1,ht.2⟩
  · exact ⟨ht.1,lt_of_lt_of_le ht.2 (add_le_add_right hle _)⟩

private theorem finite_common_radius {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ > 0, ∀ i, δ ≤ r i := by
  classical
  have aux (s : Finset ι) : ∃ δ > 0, ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert p s hp ih =>
      obtain ⟨d,hd,hs⟩ := ih
      refine ⟨min (r p) d,lt_min (hr p) hd,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hs i hi')
  obtain ⟨δ,hδ,h⟩ := aux Finset.univ
  exact ⟨δ,hδ,fun i ↦ h i (Finset.mem_univ _)⟩

def centralOverlap {ι : Type*} {h : X → ℝ} {c : ℝ} (U : ι → Opens X)
    (C : Set (CentralFiber h c)) (i j : ι) : Prop :=
  ∃ x ∈ C, x.val ∈ U i ∧ x.val ∈ U j

/-- The entire finite central overlap graph persists at every sufficiently
close height on an intrinsically available side of the preconnected part. -/
theorem exists_uniform_nearbyOverlap {ι : Type*} [Fintype ι] {h : X → ℝ} {c : ℝ}
    (U : ι → Opens X) (H : HasSideClassifyingCover h c)
    {C : Set (CentralFiber h c)} (hC : IsPreconnected C)
    {x₀ : CentralFiber h c} (hx₀ : x₀ ∈ C) (right : Bool) (hs : SidePresent h x₀.val right) :
    ∃ δ > 0, ∀ i j, centralOverlap U C i j →
      ∀ t ∈ signedBand c δ right, ∃ y : X, y ∈ U i ∧ y ∈ U j ∧ h y = t := by
  classical
  have hlocal (p : ι × ι) : ∃ δ > 0, centralOverlap U C p.1 p.2 →
      ∀ t ∈ signedBand c δ right, ∃ y : X, y ∈ U p.1 ∧ y ∈ U p.2 ∧ h y = t := by
    by_cases he : centralOverlap U C p.1 p.2
    · obtain ⟨x,hx,hi,hj⟩ := he
      have hp : SidePresent h x.val right :=
        (Iff.of_eq (congrFun (sidesOf_eq_on_preconnected H hC hx₀ hx) right)).mp hs
      obtain ⟨δ,hδ,ho⟩ := overlap_has_slices_of_sidePresent hp
        (U p.1).isOpen (U p.2).isOpen ⟨hi,hj⟩
      rw [x.property] at ho
      refine ⟨δ,hδ,fun _ t ht ↦ ?_⟩
      obtain ⟨y,hy,heq⟩ := ho t ht
      exact ⟨y,hy.1,hy.2,heq⟩
    · exact ⟨1,zero_lt_one,fun h' ↦ (he h').elim⟩
  choose r hr hprop using hlocal
  obtain ⟨δ,hδ,hle⟩ := finite_common_radius r hr
  exact ⟨δ,hδ,fun i j he t ht ↦ hprop (i,j) he t (signedBand_mono (hle (i,j)) right ht)⟩

end CannasHarness.Smooth.Ch27CriticalHeight
