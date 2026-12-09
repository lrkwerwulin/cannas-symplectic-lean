import CannasHarness.CodexAIGCChapter27FiniteCriticalOverlap

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace Relation

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

/-- An open cover of an actual preconnected central fiber subset, each box
meeting the subset, has a connected central-overlap graph. -/
theorem connected_centralOverlapGraph {ι : Type*} {h : X → ℝ} {c : ℝ}
    (U : ι → Opens X) {C : Set (CentralFiber h c)} (hC : IsPreconnected C)
    (hcover : ∀ x ∈ C, ∃ k, x.val ∈ U k)
    (hmeets : ∀ k, ∃ x ∈ C, x.val ∈ U k) :
    ∀ i j, ReflTransGen (centralOverlap U C) i j := by
  classical
  intro i j
  by_contra hnot
  let W (k : ι) : Set (CentralFiber h c) := Subtype.val ⁻¹' (U k : Set X)
  let R (k : ι) := ReflTransGen (centralOverlap U C) i k
  let V : Set (CentralFiber h c) := ⋃ k, ⋃ (_ : R k), W k
  let Z : Set (CentralFiber h c) := ⋃ k, ⋃ (_ : ¬ R k), W k
  have hV : IsOpen V := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ : R k ↦
    (U k).isOpen.preimage continuous_subtype_val
  have hZ : IsOpen Z := isOpen_iUnion fun k ↦ isOpen_iUnion fun _ : ¬ R k ↦
    (U k).isOpen.preimage continuous_subtype_val
  have hsub : C ⊆ V ∪ Z := by
    intro x hx
    obtain ⟨k,hk⟩ := hcover x hx
    by_cases hp : R k
    · exact Or.inl (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hp,hk⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hp,hk⟩⟩)
  obtain ⟨xi,hxi,hi⟩ := hmeets i
  obtain ⟨xj,hxj,hj⟩ := hmeets j
  have hVi : (C ∩ V).Nonempty :=
    ⟨xi,hxi,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨ReflTransGen.refl,hi⟩⟩⟩
  have hZj : (C ∩ Z).Nonempty :=
    ⟨xj,hxj,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hnot,hj⟩⟩⟩
  obtain ⟨x,hx,hxV,hxZ⟩ := hC V Z hV hZ hsub hVi hZj
  obtain ⟨k,hk⟩ := mem_iUnion.mp hxV
  obtain ⟨hkR,hxk⟩ := mem_iUnion.mp hk
  obtain ⟨l,hl⟩ := mem_iUnion.mp hxZ
  obtain ⟨hlR,hxl⟩ := mem_iUnion.mp hl
  exact hlR (ReflTransGen.tail hkR ⟨x,hx,hxk,hxl⟩)

end CannasHarness.Smooth.Ch27CriticalHeight
