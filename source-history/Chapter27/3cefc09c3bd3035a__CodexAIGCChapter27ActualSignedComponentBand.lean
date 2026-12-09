import CannasHarness.CodexAIGCChapter27ComponentSideWindows
import CannasHarness.CodexAIGCChapter27OpenBandGroupSaturation

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight
open CannasHarness.Smooth.Ch27LevelComponentQuotient

variable {X κ : Type*} [TopologicalSpace X]

/-- The central piece of each disjoint group is exactly the component
whose cover was used to select that group. -/
theorem chartGroup_slice_at_center_eq_component {h : X → ℝ} {c : ℝ}
    (U : κ → Opens X) (I : ConnectedComponents (CentralFiber h c) → Finset κ)
    (hcover : ∀ a, ambientCentralComponent h c a ⊆ chartGroupOnLevel U (I a))
    (hsep : Pairwise (Disjoint on (fun a ↦ chartGroupOnLevel U (I a))))
    (a : ConnectedComponents (CentralFiber h c)) :
    chartGroupOnLevel U (I a) ∩ h ⁻¹' {c} = ambientCentralComponent h c a := by
  apply subset_antisymm
  · intro z hz
    let x : CentralFiber h c := ⟨z, hz.2⟩
    let b := ConnectedComponents.mk x
    have hb : z ∈ chartGroupOnLevel U (I b) := hcover b ⟨x, rfl, rfl⟩
    have hab : a = b := by
      by_contra ne
      exact Set.disjoint_left.mp (hsep ne) hz.1 hb
    exact ⟨x, hab.symm, rfl⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨hcover a ⟨x, hx, rfl⟩, x.property⟩

/-- On one neighborhood of a compact central level, the groups really
are the nearby components, and each side supports exactly the groups
whose central component supports that side. This is conditional on the
supplied chart cover and its signed-slice connectivity. -/
theorem actual_signed_components_on_one_band [CompactSpace X] {h : X → ℝ} (hh : Continuous h) {c : ℝ}
    [Finite (ConnectedComponents (CentralFiber h c))]
    (U : κ → Opens X) (I : ConnectedComponents (CentralFiber h c) → Finset κ)
    (H : HasSideClassifyingCover h c)
    (hcover : ∀ a, ambientCentralComponent h c a ⊆ chartGroupOnLevel U (I a))
    (hmeets : ∀ a j, j ∈ I a →
      (ambientCentralComponent h c a ∩ (U j : Set X)).Nonempty)
    (hsep : Pairwise (Disjoint on (fun a ↦ chartGroupOnLevel U (I a))))
    (hcentral : h ⁻¹' {c} ⊆ ⋃ a, chartGroupOnLevel U (I a))
    (classify : ∀ right (x : CentralFiber h c), SidePresent h x.val right ∨ SideAbsent h x.val right)
    (hslices : ∀ a right, (∃ x : CentralFiber h c,
      ConnectedComponents.mk x = a ∧ SidePresent h x.val right) →
      ∃ ε > 0, ∀ t ∈ signedBand c ε right, ∀ j ∈ I a,
        IsConnected (chartFiberSlice (h := h) (U j) t)) :
    ∃ J : Set ℝ, IsOpen J ∧ c ∈ J ∧ (h ⁻¹' J ⊆ ⋃ a, chartGroupOnLevel U (I a)) ∧
      (∀ a t, t ∈ J → ∀ x ∈ chartGroupOnLevel U (I a) ∩ h ⁻¹' {t},
        chartGroupOnLevel U (I a) ∩ h ⁻¹' {t} = connectedComponentIn (h ⁻¹' {t}) x) ∧
      (∀ a right t, t ∈ J ∩ heightSide c right →
        ((chartGroupOnLevel U (I a) ∩ h ⁻¹' {t}).Nonempty ↔
          ∃ x : CentralFiber h c, ConnectedComponents.mk x = a ∧ SidePresent h x.val right)) := by
  classical
  let G := fun a ↦ chartGroupOnLevel U (I a)
  obtain ⟨W, hW, hcW, hband, hsaturated⟩ := nearby_band_groups_saturated h hh c G
    (fun a ↦ chartGroupOnLevel_open U (I a)) hsep hcentral
  choose V hV hcV hwin using fun a right ↦ actual_component_side_window hh U I H hcover
    hmeets hsep hcentral a right (classify right) (hslices a right)
  let O := ⋂ a, V a false ∩ V a true
  have hO : IsOpen O := isOpen_iInter_of_finite fun a ↦ (hV a false).inter (hV a true)
  have hcO : c ∈ O := mem_iInter.mpr fun a ↦ ⟨hcV a false, hcV a true⟩
  have htV {a : ConnectedComponents (CentralFiber h c)} {t : ℝ}
      (ht : t ∈ O) (right : Bool) : t ∈ V a right := by
    have ht' := mem_iInter.mp ht a
    cases right
    · exact ht'.1
    · exact ht'.2
  refine ⟨W ∩ O, hW.inter hO, ⟨hcW, hcO⟩,
    (preimage_mono inter_subset_left).trans hband, ?_, ?_⟩
  · intro a t ht x hx
    have hpc : IsPreconnected (chartGroupOnLevel U (I a) ∩ h ⁻¹' {t}) := by
      rcases lt_trichotomy t c with hlt | he | hgt
      · exact (hwin a false t ⟨htV ht.2 false, hlt⟩).1
      · subst t
        rw [chartGroup_slice_at_center_eq_component U I hcover hsep a]
        exact isPreconnected_ambientCentralComponent h c a
      · exact (hwin a true t ⟨htV ht.2 true, hgt⟩).1
    have hxt : h x = t := hx.2
    refine subset_antisymm (hpc.subset_connectedComponentIn hx inter_subset_right) ?_
    intro y hy
    have hxy : SameLevelComponent h x y := by
      change y ∈ connectedComponentIn (h ⁻¹' {h x}) x
      rwa [hxt]
    have hxW : h x ∈ W := hxt.symm ▸ ht.1
    exact ⟨(hsaturated a x ⟨hx.1, hxW⟩ y hxy).1, connectedComponentIn_subset _ _ hy⟩
  · intro a right t ht
    exact (hwin a right t ⟨htV ht.1.2 right, ht.2⟩).2

end CannasHarness.Smooth.Ch27CriticalHeight
