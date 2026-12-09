import CannasHarness.CodexAIGCChapter23ProperSliceShrink
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Cannas da Silva §23.2 PDF152:b001: a supplied genuine
local orbit-action product yields a global open equivariant product onto
its saturation after shrinking, with translated local inverse. This proves
the topological stage only and does not construct the local product. -/
set_option autoImplicit false
set_option warningAsError true

open Set Filter Topology

namespace CannasHarness.Smooth.Ch23ProperSlice

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]

/-- Actual orbit action on the ambient space, restricted to a slice subset
and then to an open subset of that slice. -/
def sliceAction {S : Set X} (W : Set S) (gx : G × W) : X :=
  gx.1 • gx.2.val.val

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ProperSMul G X] in
theorem sliceAction_leftMul {S : Set X} (W : Set S) (g k : G) (s : W) :
    sliceAction W (g * k,s) = g • sliceAction W (k,s) :=
  mul_smul g k s.val.val

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ProperSMul G X] in
theorem sliceAction_saturated {S : Set X} (W : Set S) (g : G) {x : X}
    (hx : x ∈ range (sliceAction (G := G) W)) :
    g • x ∈ range (sliceAction (G := G) W) := by
  obtain ⟨⟨k,s⟩, rfl⟩ := hx
  exact ⟨(g * k,s), mul_smul _ _ _⟩

/-- A genuine local product map at the identity gives openness of the
global action map, even before global injectivity is established. -/
theorem isOpenMap_sliceAction {S : Set X} {U : Set G} {W : Set S}
    (e : OpenPartialHomeomorph (G × S) X)
    (hU : IsOpen U) (h1 : (1 : G) ∈ U) (hW : IsOpen W)
    (hsrc : U ×ˢ W ⊆ e.source)
    (he : ∀ a : G × S, a ∈ U ×ˢ W → e a = a.1 • a.2.val) :
    IsOpenMap (sliceAction (G := G) W) := by
  intro B hB
  let J : G × W → G × S := Prod.map id Subtype.val
  have hJ : IsOpenEmbedding J :=
    (IsOpenEmbedding.id (X := G)).prodMap (hW.isOpenEmbedding_subtypeVal)
  have hJB : IsOpen (J '' B) := hJ.isOpenMap _ hB
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a,ha,rfl⟩
  rcases a with ⟨g,s⟩
  let T : Set (G × S) :=
    (fun y : G × S ↦ (g * y.1,y.2)) ⁻¹' (J '' B) ∩ (U ×ˢ W)
  have hT : IsOpen T := (hJB.preimage ((continuous_const.mul continuous_fst).prodMk
    continuous_snd)).inter (hU.prod hW)
  have hI : IsOpen ((fun x : X ↦ g • x) '' (e '' T)) :=
    isOpenMap_smul g _ (e.isOpen_image_of_subset_source hT (inter_subset_right.trans hsrc))
  have hmem : sliceAction (G := G) W (g,s) ∈ (fun x : X ↦ g • x) '' (e '' T) := by
    have h1s : ((1 : G),s.val) ∈ U ×ˢ W := ⟨h1,s.property⟩
    refine ⟨e (1,s.val), ⟨(1,s.val),⟨?_,h1s⟩,rfl⟩,?_⟩
    · exact ⟨(g,s),ha, by simp [J]⟩
    · rw [he _ h1s, one_smul]
      rfl
  apply mem_of_superset (hI.mem_nhds hmem)
  rintro _ ⟨_,⟨⟨k,t⟩, ⟨⟨b,hb,hb'⟩,hbox⟩,rfl⟩,rfl⟩
  refine ⟨b,hb,?_⟩
  rw [he _ hbox]
  have h1' : b.1 = g * k := congrArg Prod.fst hb'
  have h2' : b.2.val = t := congrArg Prod.snd hb'
  change b.1 • b.2.val.val = _
  rw [h1',h2',mul_smul]

/-- The saturated action product is an honest open embedding after
shrinking the supplied local product near a free point. -/
theorem exists_openEmbedding_sliceAction {S : Set X} (p : S)
    (hfree : ∀ g : G, g • p.val = p.val → g = 1)
    {U : Set G} {V : Set S} (hU : IsOpen U) (h1 : (1 : G) ∈ U)
    (hV : IsOpen V) (hp : p ∈ V)
    (e : OpenPartialHomeomorph (G × S) X)
    (hsrc : U ×ˢ V ⊆ e.source)
    (he : ∀ a : G × S, a ∈ U ×ˢ V → e a = a.1 • a.2.val) :
    ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      IsOpenEmbedding (sliceAction (G := G) W) := by
  have hlocal : InjOn (fun gx : G × X ↦ gx.1 • gx.2) (U ×ˢ (Subtype.val '' V)) := by
    rintro ⟨g,s⟩ ⟨hg,⟨a,ha,rfl⟩⟩ ⟨k,t⟩ ⟨hk,⟨b,hb,rfl⟩⟩ hab
    have hp₁ : (g,a) ∈ U ×ˢ V := ⟨hg,ha⟩
    have hp₂ : (k,b) ∈ U ×ˢ V := ⟨hk,hb⟩
    have hh := e.injOn (hsrc hp₁) (hsrc hp₂) ((he _ hp₁).trans (hab.trans (he _ hp₂).symm))
    exact congrArg (Prod.map id Subtype.val) hh
  obtain ⟨A,hAo,hpA,hA⟩ := exists_global_slice_injOn p.val hfree hU h1
    (Subtype.val '' V) hlocal
  let W : Set S := V ∩ Subtype.val ⁻¹' A
  have hW : IsOpen W := hV.inter (hAo.preimage continuous_subtype_val)
  have hWV : W ⊆ V := inter_subset_left
  refine ⟨W,hW,⟨hp,hpA⟩,hWV,?_⟩
  rw [isOpenEmbedding_iff_continuous_injective_isOpenMap]
  refine ⟨continuous_fst.smul (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_snd)), ?_, ?_⟩
  · rintro ⟨g,s⟩ ⟨k,t⟩ h
    have ha : (g,s.val.val) ∈ (univ : Set G) ×ˢ ((Subtype.val '' V) ∩ A) :=
      ⟨mem_univ _,⟨⟨s.val,s.property.1,rfl⟩,s.property.2⟩⟩
    have hb : (k,t.val.val) ∈ (univ : Set G) ×ˢ ((Subtype.val '' V) ∩ A) :=
      ⟨mem_univ _,⟨⟨t.val,t.property.1,rfl⟩,t.property.2⟩⟩
    have hh := hA ha hb h
    have hgg : g = k := congrArg Prod.fst hh
    have hss : s.val.val = t.val.val := congrArg Prod.snd hh
    exact Prod.ext hgg
      (Subtype.ext (Subtype.ext hss))
  · exact isOpenMap_sliceAction e hU h1 hW
      (fun _ ha ↦ hsrc ⟨ha.1,hWV ha.2⟩)
      (fun a ha ↦ he a ⟨ha.1,hWV ha.2⟩)

omit [IsTopologicalGroup G] [ProperSMul G X] in
/-- Inverse on the open saturation computed by translation into the
local partial homeomorphism and translation back in the group factor. -/
theorem sliceAction_inverse_translate {S : Set X} {U : Set G} {W : Set S}
    (e : OpenPartialHomeomorph (G × S) X)
    (h : IsOpenEmbedding (sliceAction (G := G) W))
    (he : ∀ a : G × S, a ∈ U ×ˢ W → e a = a.1 • a.2.val)
    (g : G) (x : range (sliceAction (G := G) W))
    (hx : g⁻¹ • x.val ∈ e.target)
    (ha : e.symm (g⁻¹ • x.val) ∈ U ×ˢ W) :
    h.isEmbedding.toHomeomorph.symm x =
      (g * (e.symm (g⁻¹ • x.val)).1, ⟨(e.symm (g⁻¹ • x.val)).2,ha.2⟩) := by
  apply h.isEmbedding.toHomeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  let a := e.symm (g⁻¹ • x.val)
  change x.val = (g * a.1) • a.2.val
  rw [mul_smul, ← he a ha, e.right_inv hx, smul_inv_smul]

#print axioms sliceAction
#print axioms sliceAction_leftMul
#print axioms sliceAction_saturated
#print axioms isOpenMap_sliceAction
#print axioms exists_openEmbedding_sliceAction
#print axioms sliceAction_inverse_translate

end CannasHarness.Smooth.Ch23ProperSlice
