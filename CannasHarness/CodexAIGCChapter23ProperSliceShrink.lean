import Mathlib.Topology.Algebra.ProperAction.Basic

/-! Cannas da Silva §23.2 PDF151:b011–013 and PDF152:b001,b003:
the injectivity stage of the slice theorem and consequent freeness on
the saturation. The slice and local injectivity are supplied. This does not
establish the local inverse, openness of the saturation, or a smooth quotient. -/

set_option autoImplicit false
set_option warningAsError true

open Set Filter Topology

namespace CannasHarness.Smooth.Ch23ProperSlice

variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X]

/-- A continuous action of a compact group on a Hausdorff space is proper.
The second projection forgets the compact group parameter. -/
theorem compactAction_proper [CompactSpace G] [T2Space X] [ContinuousSMul G X] :
    ProperSMul G X :=
  ⟨isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
    continuous_snd isProperMap_snd_of_compactSpace⟩

/-- After shrinking about a free point, no group element outside the
specified identity neighborhood carries a point of the shrink into itself. -/
theorem exists_transporter_shrink [ProperSMul G X] (p : X)
    (hfree : ∀ g : G, g • p = p → g = 1)
    {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∀ (g : G) (s : X), s ∈ W → g • s ∈ W → g ∈ U := by
  let χ : G × X → X × X := fun gx ↦ (gx.1 • gx.2, gx.2)
  let bad := χ '' (Uᶜ ×ˢ (univ : Set X))
  have hb : IsClosed bad :=
    (ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isClosedMap _
      (hU.isClosed_compl.prod isClosed_univ)
  have hp : (p,p) ∈ badᶜ := by
    rintro ⟨⟨g,s⟩, ⟨hg,_⟩, hgs⟩
    have hsp : s = p := congrArg Prod.snd hgs
    have hgp : g • s = p := congrArg Prod.fst hgs
    subst s
    exact hg (hfree g hgp ▸ h1)
  obtain ⟨V₁,V₂,hV₁,hp₁,hV₂,hp₂,hbox⟩ :=
    mem_nhds_prod_iff'.mp (hb.isOpen_compl.mem_nhds hp)
  refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hp₁,hp₂⟩, ?_⟩
  intro g s hs hgs
  by_contra hgu
  exact (hbox ⟨hgs.1,hs.2⟩) ⟨(g,s), ⟨hgu,mem_univ _⟩, rfl⟩

/-- The actual action map on all of the group times a shrunken slice is
injective, if it was injective on the supplied identity patch times the slice. -/
theorem exists_global_slice_injOn [ProperSMul G X] (p : X)
    (hfree : ∀ g : G, g • p = p → g = 1)
    {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U)
    (S : Set X) :
    InjOn (fun gs : G × X ↦ gs.1 • gs.2) (U ×ˢ S) →
      ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
        InjOn (fun gs : G × X ↦ gs.1 • gs.2) (univ ×ˢ (S ∩ W)) := by
  intro hlocal
  obtain ⟨W,hWo,hp,hW⟩ := exists_transporter_shrink p hfree hU h1
  refine ⟨W,hWo,hp,?_⟩
  rintro ⟨g,s⟩ ⟨_,hs⟩ ⟨k,t⟩ ⟨_,ht⟩ heq
  change g • s = k • t at heq
  have hh : (k⁻¹ * g) • s = t := by
    have h := congrArg (fun z : X ↦ k⁻¹ • z) heq
    simpa only [mul_smul, inv_smul_smul] using h
  have hu : k⁻¹ * g ∈ U := hW _ _ hs.2 (hh.symm ▸ ht.2)
  have h := hlocal (x₁ := (k⁻¹ * g,s)) (x₂ := (1,t)) ⟨hu,hs.1⟩ ⟨h1,ht.1⟩
    (hh.trans (one_smul G t).symm)
  have hg : k⁻¹ * g = 1 := congrArg Prod.fst h
  have hkt : k = g := inv_mul_eq_one.mp hg
  have hst : s = t := congrArg Prod.snd h
  exact Prod.ext hkt.symm hst

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- On any saturation with an injective action parametrization the action
is free. This is the pointwise conclusion, not openness of that saturation. -/
theorem free_on_slice_saturation (S : Set X)
    (hinj : InjOn (fun gs : G × X ↦ gs.1 • gs.2) (univ ×ˢ S)) :
    ∀ (x : X), x ∈ (fun gs : G × X ↦ gs.1 • gs.2) '' (univ ×ˢ S) →
      ∀ g : G, g • x = x → g = 1 := by
  rintro x ⟨⟨k,s⟩,⟨_,hs⟩,rfl⟩ g hg
  have h := hinj (x₁ := (g * k,s)) (x₂ := (k,s)) ⟨mem_univ _,hs⟩ ⟨mem_univ _,hs⟩
    ((mul_smul g k s).trans hg)
  exact mul_right_cancel ((congrArg Prod.fst h).trans (one_mul k).symm)

#print axioms compactAction_proper
#print axioms exists_transporter_shrink
#print axioms exists_global_slice_injOn
#print axioms free_on_slice_saturation

end CannasHarness.Smooth.Ch23ProperSlice
