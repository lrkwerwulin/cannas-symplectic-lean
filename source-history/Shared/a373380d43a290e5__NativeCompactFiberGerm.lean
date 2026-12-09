import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

open Set Filter Topology

namespace CannasHarness.NativeCompactFiberGerm

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [T2Space Y]

/-- If an open set contains an entire compact-source fiber, all nearby
fibers lie inside the same open set, including any empty fibers. -/
theorem neighborhood_preimage_subset (f : X → Y) (hf : Continuous f)
    (y : Y) {U : Set X} (hU : IsOpen U) (h : f ⁻¹' {y} ⊆ U) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ f ⁻¹' V ⊆ U := by
  let C := f '' Uᶜ
  have hc : IsClosed C := (hU.isClosed_compl.isCompact.image hf).isClosed
  refine ⟨Cᶜ,hc.isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    exact hx (h (show f x ∈ ({y} : Set Y) from hxy))
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

/-- A finite subcover of the entire fiber provides a simultaneous
description of the nearby preimages and of the nearby image by the same
finitely many slices. There is no singleton assumption. -/
theorem finite_fiber_image_germ (f : X → Y) (hf : Continuous f)
    (y : Y) (W : ι → Set X) (hW : ∀ j, IsOpen (W j))
    (h : f ⁻¹' {y} ⊆ ⋃ j, W j) :
    ∃ (I : Finset ι) (V : Set Y), IsOpen V ∧ y ∈ V ∧
      f ⁻¹' V ⊆ ⋃ j ∈ I, W j ∧
      range f ∩ V = (⋃ j ∈ I, f '' W j) ∩ V := by
  classical
  have hK : IsCompact (f ⁻¹' ({y} : Set Y)) :=
    (isClosed_singleton.preimage hf).isCompact
  obtain ⟨I,hI⟩ := hK.elim_finite_subcover W hW h
  have hU : IsOpen (⋃ j ∈ I, W j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => hW j
  obtain ⟨V,hVo,hy,hV⟩ := neighborhood_preimage_subset f hf y hU hI
  refine ⟨I,V,hVo,hy,hV,?_⟩
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hV hx)
    obtain ⟨hIj,hjW⟩ := mem_iUnion.mp hj
    exact ⟨mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hIj,⟨x,hjW,rfl⟩⟩⟩,hx⟩
  · rintro ⟨hz,hzV⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    obtain ⟨_,⟨x,_,rfl⟩⟩ := mem_iUnion.mp hj
    exact ⟨mem_range_self x,hzV⟩

/-- If a compact fiber is separated into two open, disjoint neighborhoods,
nearby fibers meeting both are disconnected. This is not a converse to
scalar-fiber connectedness; the neighborhoods must cover the whole fiber. -/
theorem fibers_respect_two_open_pieces (f : X → Y) (hf : Continuous f)
    (y : Y) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hab : Disjoint A B) (h : f ⁻¹' {y} ⊆ A ∪ B) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ V, IsPreconnected (f ⁻¹' ({z} : Set Y)) →
        f ⁻¹' {z} ⊆ A ∨ f ⁻¹' {z} ⊆ B := by
  obtain ⟨V,ho,hy,hV⟩ := neighborhood_preimage_subset f hf y (hA.union hB) h
  refine ⟨V,ho,hy,?_⟩
  intro z hz hc
  have hzsub : f ⁻¹' ({z} : Set Y) ⊆ A ∪ B := by
    intro x hx
    exact hV (show f x ∈ V from (show f x = z from hx).symm ▸ hz)
  exact hc.subset_or_subset hA hB hab hzsub

end CannasHarness.NativeCompactFiberGerm
