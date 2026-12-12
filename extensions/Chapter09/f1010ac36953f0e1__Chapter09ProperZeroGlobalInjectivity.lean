import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Proper.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Smooth.Ch09ProperZeroGlobalInjectivity
variable {X Y N : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]

def closedShell (K : CompactExhaustion Y) (n : ℕ) : Set Y :=
  K n \ interior (K.shiftr n)

theorem closedShell_compact (K : CompactExhaustion Y) (n : ℕ) :
    IsCompact (closedShell K n) :=
  (K.isCompact n).diff isOpen_interior

theorem closedShell_cover (K : CompactExhaustion Y) (y : Y) :
    ∃ n, y∈closedShell K n := by
  refine ⟨K.find y,K.mem_find y,?_⟩
  exact fun h=> (K.mem_sdiff_shiftr_find y).2 (interior_subset h)

/-- Compact target shells are locally finite even when the zero set is
noncompact. This is the step that avoids a compact-base restriction. -/
theorem closedShell_locallyFinite (K : CompactExhaustion Y) :
    LocallyFinite (closedShell K) := by
  intro y
  obtain ⟨j,hj⟩ := K.exists_mem_nhds y
  refine ⟨K j,hj,(Finset.finite_toSet (Finset.range (j+2))).subset ?_⟩
  intro n hn
  obtain ⟨z,hzs,hzj⟩ := hn
  apply Finset.mem_range.mpr
  by_contra hnj
  have hle : j+2≤n := Nat.le_of_not_gt hnj
  cases n with
  | zero => omega
  | succ m =>
    exact hzs.2 (K.subset_interior (by omega) hzj)

variable [T2Space Y]

/-- A REAL whole-zero globally injective open restriction, from a
given actual germ. The local maps are not assumed mutually compatible:
properness of the zero restriction and compact target shells make
the constructed single restriction globally injective.
This proves globalization only; existence of the local addition/germ
is deliberately still a separate input. -/
theorem exists_global_injective_neighborhood (K : CompactExhaustion Y)
    (i : N→X) (hi : Continuous i) (f : X→Y) (hf : Continuous f)
    (hproper : IsProperMap (f ∘ i)) (hzero : Function.Injective (f ∘ i))
    (hloc : ∀ p : N, ∃ V∈𝓝 (i p), InjOn f V) :
    ∃ U : Set X, IsOpen U ∧ range i⊆U ∧ InjOn f U := by
  let A (n : ℕ) : Set X := i '' ((f ∘ i) ⁻¹' closedShell K n)
  have hAcompact (n : ℕ) : IsCompact (A n) :=
    (hproper.isCompact_preimage (closedShell_compact K n)).image hi
  have hAinj (n : ℕ) : InjOn f (A n) := by
    rintro _ ⟨p,_,rfl⟩ _ ⟨q,_,rfl⟩ hpq
    exact congrArg i (hzero hpq)
  have hA_local (n : ℕ) : ∀ x∈A n, ∃ V∈𝓝 x, InjOn f V := by
    rintro _ ⟨p,_,rfl⟩
    exact hloc p
  have hex (n : ℕ) : ∃ V : Set X, IsOpen V ∧ A n⊆V ∧ InjOn f V :=
    (hAinj n).exists_isOpen_superset (hAcompact n)
      (fun _ _=>hf.continuousAt) (hA_local n)
  choose V hVo hAV hVinj using hex
  let bad (n : ℕ) : Set X := f ⁻¹' closedShell K n \ V n
  have hbad_closed (n : ℕ) : IsClosed (bad n) :=
    (((closedShell_compact K n).isClosed).preimage hf).sdiff (hVo n)
  have hbad_finite : LocallyFinite bad :=
    ((closedShell_locallyFinite K).preimage_continuous hf).subset
      (fun _=>sdiff_subset)
  let U := (⋃ n, bad n)ᶜ
  have hU : IsOpen U := (hbad_finite.isClosed_iUnion hbad_closed).isOpen_compl
  have hiU : range i⊆U := by
    rintro _ ⟨p,rfl⟩ hbad
    obtain ⟨n,hn⟩ := mem_iUnion.mp hbad
    exact hn.2 (hAV n ⟨p,hn.1,rfl⟩)
  refine ⟨U,hU,hiU,?_⟩
  intro x hx y hy hxy
  obtain ⟨n,hn⟩ := closedShell_cover K (f x)
  have hxV : x∈V n := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨n,hn,h⟩)
  have hyV : y∈V n := by
    by_contra h
    have hyn : f y∈closedShell K n := hxy ▸ hn
    exact hy (mem_iUnion.mpr ⟨n,hyn,h⟩)
  exact hVinj n hxV hyV hxy

/-- The same whole-zero globalization for a map genuinely defined
smoothly/continuously only on an original open germ domain. The map
outside that domain is never used to justify continuity or injectivity. -/
theorem exists_global_injective_open_germ (K : CompactExhaustion Y)
    (i : N→X) (hi : Continuous i) (f : X→Y) (O : Set X) (hO : IsOpen O)
    (hiO : range i⊆O) (hf : ContinuousOn f O)
    (hproper : IsProperMap (f ∘ i)) (hzero : Function.Injective (f ∘ i))
    (hloc : ∀ p : N, ∃ V∈𝓝 (i p), InjOn f V) :
    ∃ U : Set X, IsOpen U ∧ range i⊆U ∧ U⊆O ∧ InjOn f U := by
  let j : N→O := fun p=>⟨i p,hiO ⟨p,rfl⟩⟩
  have hj : Continuous j := hi.subtype_mk _
  let g : O→Y := fun x=>f x.val
  have hg : Continuous g := hf.restrict
  have hproper' : IsProperMap (g ∘ j) := hproper
  have hzero' : Function.Injective (g ∘ j) := hzero
  have hloc' (p : N) : ∃ V∈𝓝 (j p), InjOn g V := by
    obtain ⟨V,hV,hVinj⟩ := hloc p
    refine ⟨Subtype.val ⁻¹' V,continuous_subtype_val.continuousAt hV,?_⟩
    intro x hx y hy hxy
    exact Subtype.ext (hVinj hx hy hxy)
  obtain ⟨V,hVo,hjV,hVinj⟩ :=
    exists_global_injective_neighborhood K j hj g hg hproper' hzero' hloc'
  refine ⟨Subtype.val '' V,hO.isOpenMap_subtype_val V hVo,?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨j p,hjV ⟨p,rfl⟩,rfl⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
    exact congrArg Subtype.val (hVinj hx hy hxy)

#print axioms closedShell_cover
#print axioms closedShell_locallyFinite
#print axioms exists_global_injective_neighborhood
#print axioms exists_global_injective_open_germ
end CannasHarness.Smooth.Ch09ProperZeroGlobalInjectivity
