import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
set_option warningAsError true
open Set
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X B ι : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace B]

/-- A single group in a disjoint open cover of a closed slab is compact.
No Hausdorff hypothesis on the ambient domain is needed. -/
theorem isCompact_group_in_closed_slab
    (h : X → B) (hh : Continuous h) (K : Set B) (hK : IsClosed K)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' K ⊆ ⋃ i, U i) (i : ι) :
    IsCompact (U i ∩ h ⁻¹' K) := by
  let T : Set X := h ⁻¹' K
  letI : CompactSpace T := isCompact_iff_compactSpace.mp (hK.preimage hh).isCompact
  let V : Set T := Subtype.val ⁻¹' U i
  let W : Set T := ⋃ j, ⋃ (_ : i ≠ j), Subtype.val ⁻¹' U j
  have hW : IsOpen W := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ : i ≠ j ↦
    (hU j).preimage continuous_subtype_val
  have e : Vᶜ = W := by
    ext x
    constructor
    · intro hv
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover x.property)
      have hne : i ≠ j := by
        intro q
        have hi : x.val ∈ U i := q.symm ▸ hj
        exact hv hi
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hne,hj⟩⟩
    · intro hx hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨hne,hxj⟩ := mem_iUnion.mp hj
      exact Set.disjoint_left.mp (hd hne) hi hxj
  have hv : IsClosed V := isOpen_compl_iff.mp (e.symm ▸ hW)
  have he : (Subtype.val : T → X) '' V = U i ∩ T := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · intro hx
      exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
  have hk := hv.isCompact.image (continuous_subtype_val (p := (· ∈ T)))
  rwa [he] at hk

end CannasHarness.Smooth.Ch27CriticalHeight
