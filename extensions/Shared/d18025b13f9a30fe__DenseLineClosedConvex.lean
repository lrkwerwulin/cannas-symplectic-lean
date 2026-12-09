import CannasHarness.SingularSegmentAssembly
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Topology

namespace CannasHarness.DenseLineClosedConvex
open SingularSegmentAssembly

variable {X E Z : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A closed moment image with locally available open image neighborhoods is
convex if its sections along a dense family of directions have connected
preimages. No regular values need be imposed on the slices here. -/
theorem convex_range_of_dense_connected_slices
    (f : X → E) (hf : Continuous f)
    (D : Set E) (hD : Dense D) (e : E → E ≃L[ℝ] Z × ℝ)
    (hkill : ∀ d ∈ D, (e d d).1 = 0)
    (hIm : ∀ S : Set X, IsOpen S → S.Nonempty →
      ∃ O : Set E, IsOpen O ∧ O.Nonempty ∧ O ⊆ f '' S)
    (hLevel : ∀ d ∈ D, ∀ b : Z, IsPreconnected (partialLevel f (e d) b)) :
    Convex ℝ (range f) := by
  intro x hx y hy a b ha hb hab
  by_contra hz
  let F : E × E → E := fun p ↦ a • p.1 + b • p.2
  have hc : Continuous F := (continuous_fst.const_smul a).add (continuous_snd.const_smul b)
  have hclosed : IsClosed (range f) := isCompact_range hf |>.isClosed
  have hO : IsOpen (F ⁻¹' (range f)ᶜ) := hclosed.isOpen_compl.preimage hc
  obtain ⟨U,V,hU,hxU,hV,hyV,hne⟩ := mem_nhds_prod_iff'.mp (hO.mem_nhds (show (x,y) ∈ _ from hz))
  have hnx : (f ⁻¹' U).Nonempty := by
    obtain ⟨p,hp⟩ := hx
    refine ⟨p,?_⟩
    change f p ∈ U
    rwa [hp]
  have hny : (f ⁻¹' V).Nonempty := by
    obtain ⟨p,hp⟩ := hy
    refine ⟨p,?_⟩
    change f p ∈ V
    rwa [hp]
  obtain ⟨U',hU',hnU,hFU⟩ := hIm _ (hU.preimage hf) hnx
  obtain ⟨V',hV',hnV,hFV⟩ := hIm _ (hV.preimage hf) hny
  let P (d : E) : E →ₗ[ℝ] Z := (LinearMap.fst ℝ Z ℝ).comp (e d).toLinearEquiv.toLinearMap
  have hP (d : E) : IsOpenMap (P d) := isOpenMap_fst.comp (e d).toHomeomorph.isOpenMap
  obtain ⟨d,hd,s,_,u,v,hu,hv,hseg⟩ := DenseDirectionSlice.exists_regular_slice_segment D hD
    P (fun _ ↦ univ) hkill (fun d _ ↦ hP d) (fun _ _ ↦ dense_univ) univ U' V'
    (convex_univ) hU' hV' hnU hnV (subset_univ _) (subset_univ _)
  obtain ⟨pu,hpu,rfl⟩ := hFU hu
  obtain ⟨pv,hpv,rfl⟩ := hFV hv
  have hs₁ : (e d (f pu)).1 = s := (hseg (left_mem_segment ℝ _ _)).2
  have hs₂ : (e d (f pv)).1 = s := (hseg (right_mem_segment ℝ _ _)).2
  let H := lastHeight f (e d) s
  have hh : Continuous H := (((e d).continuous.comp hf).comp continuous_subtype_val).snd
  have hpc : IsPreconnected (range H) := by
    rw [← image_univ]
    letI : PreconnectedSpace (partialLevel f (e d) s) :=
      isPreconnected_iff_preconnectedSpace.mp (hLevel d hd s)
    exact isPreconnected_univ.image _ hh.continuousOn
  have hvSeg : F (f pu,f pv) ∈ segment ℝ (f pu) (f pv) := ⟨a,b,ha,hb,hab,rfl⟩
  obtain ⟨hzs,hzh⟩ := (mem_segment_iff_split_coordinate (e d) hs₁ hs₂).1 hvSeg
  have hhr : (e d (F (f pu,f pv))).2 ∈ range H :=
    (ordConnected_iff_uIcc_subset.mp hpc.ordConnected)
      ⟨⟨pu,hs₁⟩,rfl⟩ ⟨⟨pv,hs₂⟩,rfl⟩ hzh
  obtain ⟨p,hp⟩ := hhr
  have hev : f p.val = F (f pu,f pv) := (e d).injective (Prod.ext (p.property.trans hzs.symm) hp)
  exact (hne (show (f pu,f pv) ∈ U ×ˢ V from ⟨hpu,hpv⟩)) ⟨p.val,hev⟩

end CannasHarness.DenseLineClosedConvex
