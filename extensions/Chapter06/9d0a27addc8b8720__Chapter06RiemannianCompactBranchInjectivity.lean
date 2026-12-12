import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-! Local injectivity around a compact distinguished section and
injectivity on that section give a single nearby injectivity domain.
This accounts for collisions between different base neighborhoods. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

theorem compact_injective_neighborhood_of_local
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K D : Set X} (hK : IsCompact K) (hD : IsOpen D) (hKD : K ⊆ D)
    (f : X → Y) (hf : ContinuousOn f D) (hKi : InjOn f K)
    (hLoc : ∀ p ∈ K, ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ InjOn f W) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ V ⊆ D ∧ InjOn f V := by
  classical
  have hLoc' (p : K) : ∃ W : Set X, IsOpen W ∧ p.val ∈ W ∧ InjOn f W :=
    hLoc p.val p.prop
  choose W hWo hWin hWi using hLoc'
  let P := ⋃ p : K, W p ×ˢ W p
  let Z := D ×ˢ D
  let A : X × X → Y × Y := fun z => (f z.1,f z.2)
  let R := (Z ∩ A ⁻¹' (diagonal Y)ᶜ) ∪ P
  have hz : IsOpen Z := hD.prod hD
  have hA : ContinuousOn A Z :=
    (hf.comp continuousOn_fst (fun _ hz => hz.1)).prodMk
      (hf.comp continuousOn_snd (fun _ hz => hz.2))
  have hR : IsOpen R := (hA.isOpen_inter_preimage hz isClosed_diagonal.isOpen_compl).union
    (isOpen_iUnion (fun p => (hWo p).prod (hWo p)))
  have hKR : K ×ˢ K ⊆ R := by
    rintro ⟨u,v⟩ huv
    by_cases he : f u = f v
    · have h : u = v := hKi huv.1 huv.2 he
      subst v
      exact Or.inr (mem_iUnion.2 ⟨⟨u,huv.1⟩,hWin ⟨u,huv.1⟩,hWin ⟨u,huv.1⟩⟩)
    · exact Or.inl ⟨⟨hKD huv.1,hKD huv.2⟩,he⟩
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩ := generalized_tube_lemma hK hK hR hKR
  refine ⟨(U ∩ V) ∩ D,(hU.inter hV).inter hD,?_,inter_subset_right,?_⟩
  · intro p hp
    exact ⟨⟨hKU hp,hKV hp⟩,hKD hp⟩
  · intro u hu v hv he
    have h := hUV (show (u,v) ∈ U ×ˢ V from ⟨hu.1.1,hv.1.2⟩)
    rcases h with h | h
    · exact False.elim (h.2 he)
    · obtain ⟨p,hp⟩ := mem_iUnion.mp h
      exact hWi p hp.1 hp.2 he

#print axioms compact_injective_neighborhood_of_local
end CannasHarness.Smooth.Ch06RiemannianCoordinates
