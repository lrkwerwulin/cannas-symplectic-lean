import CannasHarness.CodexAIGCChapter27OpenBandGroupSaturation

set_option autoImplicit false
set_option warningAsError true
open Set
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight
open CannasHarness.Smooth.Ch27LevelComponentQuotient

variable {X B ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace B] [T2Space B]

/-- In a compact ambient space, near the central value each nonempty
connected slice of a disjoint covering group is an entire level component. -/
theorem compact_band_group_slice_eq_component (h : X → B) (hh : Continuous h) (c : B)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' {c} ⊆ ⋃ i, U i)
    (J₀ : Set B) (hJ₀ : IsOpen J₀) (hc₀ : c ∈ J₀)
    (pc : ∀ i t, t ∈ J₀ → IsPreconnected (U i ∩ h ⁻¹' {t})) :
    ∃ J : Set B, IsOpen J ∧ c ∈ J ∧ J ⊆ J₀ ∧ (h ⁻¹' J ⊆ ⋃ i, U i) ∧
      ∀ i t, t ∈ J → ∀ x ∈ U i ∩ h ⁻¹' {t},
        U i ∩ h ⁻¹' {t} = connectedComponentIn (h ⁻¹' {t}) x := by
  obtain ⟨J, hJ, hc, hb, hsat⟩ := nearby_band_groups_saturated h hh c U hU hd hcover
  refine ⟨J ∩ J₀, hJ.inter hJ₀, ⟨hc, hc₀⟩, inter_subset_right,
    (preimage_mono inter_subset_left).trans hb, ?_⟩
  intro i t ht x hx
  have hxt : h x = t := hx.2
  refine subset_antisymm ((pc i t ht.2).subset_connectedComponentIn hx inter_subset_right) ?_
  intro y hy
  have hxy : SameLevelComponent h x y := by
    change y ∈ connectedComponentIn (h ⁻¹' {h x}) x
    rwa [hxt]
  have hxJ : h x ∈ J := hxt.symm ▸ ht.1
  exact ⟨(hsat i x ⟨hx.1, hxJ⟩ y hxy).1, connectedComponentIn_subset _ _ hy⟩

end CannasHarness.Smooth.Ch27CriticalHeight
