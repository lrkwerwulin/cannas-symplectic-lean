import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Instances.Real.Lemmas

/-! Closed-map form of the interval preimage step in the Atiyah induction. -/
set_option autoImplicit false
open Set

namespace CannasHarness.ConnectedIntervalPreimage

/-- Unlike the closed-map lemma for embeddings, this allows nontrivial
fibers. Only the part of the target set inside the image matters. -/
theorem preconnected_preimage_of_connected_fibers
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (hclosed : IsClosedMap f)
    (S : Set Y) (hS : IsClosed S) (hImage : IsPreconnected (Set.range f ∩ S))
    (hFiber : ∀ y ∈ S, IsPreconnected (f ⁻¹' {y})) :
    IsPreconnected (f ⁻¹' S) := by
  let A := f ⁻¹' S
  have hA : IsClosed A := hS.preimage hf
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hA).2
  intro U V hU hV hcover hdis
  let U' := f '' (A ∩ U)
  let V' := f '' (A ∩ V)
  have hU' : IsClosed U' := hclosed _ (hA.inter hU)
  have hV' : IsClosed V' := hclosed _ (hA.inter hV)
  have hCover' : Set.range f ∩ S ⊆ U' ∪ V' := by
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    rcases hcover hx with hu | hv
    · exact Or.inl ⟨x, ⟨hx, hu⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, hv⟩, rfl⟩
  have hDis' : Disjoint U' V' := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨u, ⟨huA, huU⟩, hur⟩ ⟨v, ⟨_, hvV⟩, hvr⟩
    have hy : y ∈ S := hur ▸ huA
    have hFu : u ∈ f ⁻¹' {y} := hur
    have hFv : v ∈ f ⁻¹' {y} := hvr
    have hFc : f ⁻¹' {y} ⊆ U ∪ V := by
      intro z hz
      have hz' : f z = y := hz
      exact hcover (show f z ∈ S from hz'.symm ▸ hy)
    have hd : (f ⁻¹' {y}) ∩ (U ∩ V) = ∅ := by rw [hdis.inter_eq, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (hFiber y hy) U V hU hV hFc hd with hu | hv
    · exact Set.disjoint_left.mp hdis (hu hFv) hvV
    · exact Set.disjoint_left.mp hdis huU (hv hFu)
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hclosed _ hA)).1
      (show IsPreconnected (f '' A) from by rwa [Set.image_preimage_eq_inter_range, Set.inter_comm])
      U' V' hU' hV' (by rwa [Set.image_preimage_eq_inter_range, Set.inter_comm]) hDis' with hu | hv
  · left
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact hxU
    · exact False.elim (Set.disjoint_left.mp hDis' (hu ⟨x, hx, rfl⟩) ⟨x, ⟨hx, hxV⟩, rfl⟩)
  · right
    intro x hx
    rcases hcover hx with hxU | hxV
    · exact False.elim (Set.disjoint_left.mp hDis' ⟨x, ⟨hx, hxU⟩, rfl⟩ (hv ⟨x, hx, rfl⟩))
    · exact hxV

/-- On the compact partial level, a continuous real last coordinate
with preconnected level sets pulls back every closed interval to a
preconnected set. The interval need not lie in the image. -/
theorem compact_preconnected_preimage_Icc
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]
    (f : X → ℝ) (hf : Continuous f) (hFiber : ∀ t : ℝ, IsPreconnected (f ⁻¹' {t}))
    (a b : ℝ) : IsPreconnected (f ⁻¹' Icc a b) := by
  refine preconnected_preimage_of_connected_fibers f hf hf.isClosedMap (Icc a b)
    isClosed_Icc ?_ (fun y _ ↦ hFiber y)
  have hr : IsPreconnected (Set.range f) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image f hf.continuousOn
  exact isPreconnected_iff_ordConnected.2
    ((isPreconnected_iff_ordConnected.1 hr).inter inferInstance)

end CannasHarness.ConnectedIntervalPreimage
