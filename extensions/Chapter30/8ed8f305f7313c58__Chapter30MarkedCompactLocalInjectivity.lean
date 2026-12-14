import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Compactness glues actual injectivity, not just local inverses.
A pair of points is safe if both are in one injective open or their
images differ. A product neighborhood of the compact square then
gives one open neighborhood where all distinct points are separated. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem marked_compact_injective_neighborhood [T2Space Y]
    {K U : Set X} {f : X → Y} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : ContinuousOn f U) (hInj : InjOn f K)
    (hLocal : ∀ p ∈ K, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ InjOn f V) :
    ∃ W : Set X, IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ InjOn f W := by
  let L : Set (X × X) := ⋃ V : {s : Set X // IsOpen s ∧ InjOn f s}, (V : Set X) ×ˢ (V : Set X)
  have hL : IsOpen L := isOpen_iUnion fun i => i.property.1.prod i.property.1
  let P : X × X → Y × Y := fun q => (f q.1,f q.2)
  let N : Set (Y × Y) := {q | q.1 ≠ q.2}
  have hN : IsOpen N := isOpen_ne_fun continuous_fst continuous_snd
  have hP : ContinuousOn P (U ×ˢ U) :=
    (hF.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      (hF.comp continuous_snd.continuousOn (fun _ h => h.2))
  let D := L ∪ ((U ×ˢ U) ∩ P ⁻¹' N)
  have hD : IsOpen D := hL.union (hP.isOpen_inter_preimage (hU.prod hU) hN)
  have hKK : K ×ˢ K ⊆ D := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩
    by_cases he : p = q
    · subst q
      obtain ⟨V,hV,hVp,hVi⟩ := hLocal p hp
      exact Or.inl (mem_iUnion.2 ⟨⟨V,hV,hVi⟩,hVp,hVp⟩)
    · exact Or.inr ⟨⟨hKU hp,hKU hq⟩,fun heq => he (hInj hp hq heq)⟩
  obtain ⟨u,v,hu,hv,hKu,hKv,hUV⟩ := generalized_tube_lemma hK hK hD hKK
  refine ⟨U ∩ (u ∩ v),hU.inter (hu.inter hv),fun _ hp => ⟨hKU hp,hKu hp,hKv hp⟩,
    inter_subset_left,?_⟩
  intro p hp q hq hf
  have hh := hUV (show (p,q) ∈ u ×ˢ v from ⟨hp.2.1,hq.2.2⟩)
  rcases hh with h|h
  · obtain ⟨V,hV⟩ := mem_iUnion.1 h
    exact V.property.2 hV.1 hV.2 hf
  · exact (h.2 hf).elim

/-- Openness of actual restricted images follows by genuine local
open partial homeomorphisms, with no common inverse selected yet. -/
theorem marked_open_image_of_local_realizations
    {f : X → Y} {V : Set X}
    (hV : IsOpen V)
    (hLoc : ∀ p ∈ V, ∃ d : OpenPartialHomeomorph X Y, p ∈ d.source ∧ (d : X → Y) = f) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨d,hdP,hd⟩ := hLoc p hp
  have hO : IsOpen (d '' (d.source ∩ V)) := d.isOpen_image_source_inter hV
  have hY : f p ∈ d '' (d.source ∩ V) := ⟨p,⟨hdP,hp⟩,congrFun hd p⟩
  refine mem_of_superset (hO.mem_nhds hY) ?_
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨q,hq.2,(congrFun hd q).symm⟩

end Cannas.ActualCoisotropicAffine
