import CannasHarness.CodexAIGCChapter27CompactBandExhaustion
import CannasHarness.CodexAIGCChapter27FiberClopenSaturation

set_option autoImplicit false
set_option warningAsError true
open Set
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight
open CannasHarness.Smooth.Ch27LevelComponentQuotient

variable {X B ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace B] [T2Space B]

/-- A disjoint open cover of an entire central fiber extends to a
partition by relatively clopen pieces on the nearby fibers. The pieces are
cut off outside a single open base neighborhood. -/
theorem nearby_band_groups_fiberwise_clopen (h : X → B) (hh : Continuous h) (c : B)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' {c} ⊆ ⋃ i, U i) :
    ∃ J : Set B, IsOpen J ∧ c ∈ J ∧ (h ⁻¹' J ⊆ ⋃ i, U i) ∧
      ∀ i t, IsClopen ((Subtype.val : ↥(h ⁻¹' {t}) → X) ⁻¹' (U i ∩ h ⁻¹' J)) := by
  obtain ⟨J, hJ, hc, hband⟩ := compact_band_exhaustion h hh
    (K := univ) isCompact_univ (isOpen_iUnion hU) c (fun _ hx ↦ hcover hx.2)
  have hband' : h ⁻¹' J ⊆ ⋃ i, U i := fun _ hx ↦ hband ⟨mem_univ _,hx⟩
  refine ⟨J, hJ, hc, hband', ?_⟩
  intro i t
  let F := ↥(h ⁻¹' {t})
  let W : Set F := Subtype.val ⁻¹' (U i ∩ h ⁻¹' J)
  have heq (x : F) : h x.val = t := x.property
  have ho : IsOpen W := ((hU i).inter (hJ.preimage hh)).preimage continuous_subtype_val
  refine ⟨isOpen_compl_iff.mp ?_, ho⟩
  by_cases ht : t ∈ J
  · let V : Set F := ⋃ j, ⋃ (_ : i ≠ j), Subtype.val ⁻¹' U j
    have hv : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ : i ≠ j ↦
      (hU j).preimage continuous_subtype_val
    have hWV : Wᶜ = V := by
      ext x
      have hxJ : h x.val ∈ J := (heq x).symm ▸ ht
      constructor
      · intro hx
        have hxnot : x.val ∉ U i := fun hxU ↦ hx ⟨hxU, hxJ⟩
        obtain ⟨j, hxj⟩ := mem_iUnion.mp (hband' hxJ)
        have hij : i ≠ j := fun he ↦ hxnot (he.symm ▸ hxj)
        exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, hxj⟩⟩
      · intro hx hxW
        obtain ⟨j, hjs⟩ := mem_iUnion.mp hx
        obtain ⟨hij, hxj⟩ := mem_iUnion.mp hjs
        exact Set.disjoint_left.mp (hd hij) hxW.1 hxj
    exact hWV.symm ▸ hv
  · have hW : Wᶜ = univ := by
      ext x
      refine iff_true_intro ?_
      exact fun hx ↦ ht ((heq x) ▸ hx.2)
    exact hW.symm ▸ isOpen_univ

/-- Each of the nearby disjoint ambient groups is saturated for the
actual equivalence relation of connected components of level sets. -/
theorem nearby_band_groups_saturated (h : X → B) (hh : Continuous h) (c : B)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' {c} ⊆ ⋃ i, U i) :
    ∃ J : Set B, IsOpen J ∧ c ∈ J ∧ (h ⁻¹' J ⊆ ⋃ i, U i) ∧
      ∀ i x, x ∈ U i ∩ h ⁻¹' J → ∀ y, SameLevelComponent h x y → y ∈ U i ∩ h ⁻¹' J := by
  obtain ⟨J, hJ, hc, hb, hcl⟩ := nearby_band_groups_fiberwise_clopen h hh c U hU hd hcover
  exact ⟨J, hJ, hc, hb, fun i ↦ saturated_of_fiberwise_clopen h _ (hcl i)⟩

end CannasHarness.Smooth.Ch27CriticalHeight
