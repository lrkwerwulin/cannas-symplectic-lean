import CannasHarness.CodexAIGCChapter27CompactGroupSlab
import CannasHarness.CodexAIGCChapter27CompactQuotientHeight
import CannasHarness.CodexAIGCChapter27SaturatedLevelChart

set_option autoImplicit false
set_option warningAsError true
open Set Topology
open scoped Function

namespace CannasHarness.Smooth.Ch27LevelComponentQuotient
open CannasHarness.Smooth.Ch27CriticalHeight

variable {X B ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace B] [T2Space B]

/-- An open sub-band of a compact slab gives an open chart in the actual
level-component quotient, with no assumed continuous section.
The target is the supported subset of the open sub-band. -/
theorem exists_open_group_slab_height_chart
    (h : X → B) (hh : Continuous h) (K J : Set B) (hK : IsClosed K)
    (hJ : IsOpen J) (hJK : J ⊆ K)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' K ⊆ ⋃ i, U i) (i : ι)
    (hcomp : ∀ t ∈ K, ∀ x ∈ U i ∩ h ⁻¹' {t},
      U i ∩ h ⁻¹' {t} = connectedComponentIn (h ⁻¹' {t}) x) :
    IsOpen (project h '' (U i ∩ h ⁻¹' J)) ∧
      ∃ e : ↥(project h '' (U i ∩ h ⁻¹' J)) ≃ₜ ↥(h '' (U i ∩ h ⁻¹' J)),
        ∀ z, (e z : B) = descendedHeight h (z : LevelQuotient h) := by
  let V : Set X := U i ∩ h ⁻¹' J
  let W : Set X := U i ∩ h ⁻¹' K
  have hs : ∀ x ∈ V, ∀ y, SameLevelComponent h x y → y ∈ V := by
    intro x hx y hy
    have hxc : U i ∩ h ⁻¹' {h x} = connectedComponentIn (h ⁻¹' {h x}) x :=
      hcomp (h x) (hJK hx.2) x ⟨hx.1, rfl⟩
    have hyU : y ∈ U i ∩ h ⁻¹' {h x} := hxc.symm ▸ hy
    have hxJ : h x ∈ J := hx.2
    have hyJ : h y ∈ J := (SameLevelComponent.height_eq hy) ▸ hxJ
    exact ⟨hyU.1, hyJ⟩
  refine ⟨isOpen_image_project_of_saturated h V ((hU i).inter (hJ.preimage hh)) hs, ?_⟩
  have hu : ∀ x ∈ W, ∀ y ∈ W, h x = h y → SameLevelComponent h x y := by
    intro x hx y hy he
    have hxc := hcomp (h x) hx.2 x ⟨hx.1, rfl⟩
    have hys : y ∈ U i ∩ h ⁻¹' {h x} := ⟨hy.1, he.symm⟩
    change y ∈ connectedComponentIn (h ⁻¹' {h x}) x
    rw [← hxc]
    exact hys
  obtain ⟨e, he⟩ := exists_compact_quotient_height_homeomorph h hh W
    (isCompact_group_in_closed_slab h hh K hK U hU hd hcover i) hu
  have hsub : project h '' V ⊆ project h '' W :=
    image_mono (fun _ hx ↦ ⟨hx.1, hJK hx.2⟩)
  let f : ↥(project h '' V) → B := fun z ↦ (e (Set.inclusion hsub z) : B)
  have hf : IsEmbedding f :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (IsEmbedding.inclusion hsub))
  have hfval (z : ↥(project h '' V)) : f z = descendedHeight h z.val :=
    he (Set.inclusion hsub z)
  have hR : Set.range f = h '' V := by
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx, hq⟩ := z.property
      refine ⟨x, hx, ?_⟩
      rw [hfval, ← hq, descendedHeight_project]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨project h x,⟨x,hx,rfl⟩⟩, ?_⟩
      rw [hfval, descendedHeight_project]
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hR), hfval⟩

end CannasHarness.Smooth.Ch27LevelComponentQuotient
