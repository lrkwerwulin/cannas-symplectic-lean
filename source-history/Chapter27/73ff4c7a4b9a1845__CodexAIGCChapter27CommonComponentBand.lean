import CannasHarness.CodexAIGCChapter27OpenBandGroupSaturation

set_option autoImplicit false
set_option warningAsError true

open Set
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight
open CannasHarness.Smooth.Ch27LevelComponentQuotient

variable {X B ι : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace B] [T2Space B] [Finite ι]

/-- A single base neighborhood works for all finitely many groups, even
when each group's local connectivity window was obtained independently.
The set of tested heights may be one side of the center. Empty slices
are allowed; every nonempty slice is the actual entire level component. -/
theorem common_band_components_on_test_heights (h : X → B) (hh : Continuous h) (c : B)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hd : Pairwise (Disjoint on U))
    (hcover : h ⁻¹' {c} ⊆ ⋃ i, U i) (S : Set B)
    (pc : ∀ i, ∃ J : Set B, IsOpen J ∧ c ∈ J ∧
      ∀ t ∈ J ∩ S, IsPreconnected (U i ∩ h ⁻¹' {t})) :
    ∃ J : Set B, IsOpen J ∧ c ∈ J ∧ (h ⁻¹' J ⊆ ⋃ i, U i) ∧
      ∀ i t, t ∈ J ∩ S → ∀ x ∈ U i ∩ h ⁻¹' {t},
        U i ∩ h ⁻¹' {t} = connectedComponentIn (h ⁻¹' {t}) x := by
  classical
  obtain ⟨J, hJ, hc, hb, hsat⟩ := nearby_band_groups_saturated h hh c U hU hd hcover
  choose V hV hcV hpc using pc
  refine ⟨J ∩ ⋂ i, V i, hJ.inter (isOpen_iInter_of_finite hV),
    ⟨hc, mem_iInter.mpr hcV⟩, (preimage_mono inter_subset_left).trans hb, ?_⟩
  intro i t ht x hx
  have hxt : h x = t := hx.2
  have htV : t ∈ V i := mem_iInter.mp ht.1.2 i
  refine subset_antisymm ((hpc i t ⟨htV, ht.2⟩).subset_connectedComponentIn
    hx inter_subset_right) ?_
  intro y hy
  have hxy : SameLevelComponent h x y := by
    change y ∈ connectedComponentIn (h ⁻¹' {h x}) x
    rwa [hxt]
  have hxJ : h x ∈ J := hxt.symm ▸ ht.1.1
  exact ⟨(hsat i x ⟨hx.1, hxJ⟩ y hxy).1, connectedComponentIn_subset _ _ hy⟩

end CannasHarness.Smooth.Ch27CriticalHeight
