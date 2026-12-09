import CannasHarness.CodexAIGCChapter27ActualCentralChartGroups
import CannasHarness.CodexAIGCChapter27CriticalOpenCoverGluing

set_option autoImplicit false
set_option warningAsError true

open Set TopologicalSpace

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X κ : Type*} [TopologicalSpace X]

/-- For a finite chart group covering one actual central component, transfer
the previously verified overlap gluing to the quotient-indexed component.
The conclusion concerns one specified present side and actual level slices. -/
theorem glue_actual_component_on_present_side {h : X → ℝ} {c : ℝ}
    (U : κ → Opens X) (I : Finset κ) (H : HasSideClassifyingCover h c)
    (a : ConnectedComponents (CentralFiber h c))
    (hcover : ambientCentralComponent h c a ⊆ ⋃ j ∈ I, (U j : Set X))
    (hmeets : ∀ j ∈ I, (ambientCentralComponent h c a ∩ (U j : Set X)).Nonempty)
    (x : CentralFiber h c) (hx : ConnectedComponents.mk x = a)
    (right : Bool) (hs : SidePresent h x.val right)
    (ε : ℝ) (hε : 0 < ε)
    (hslices : ∀ t ∈ signedBand c ε right, ∀ j ∈ I,
      IsConnected (chartFiberSlice (h := h) (U j) t)) :
    ∃ δ > 0, ∀ t ∈ signedBand c δ right,
      IsConnected ((⋃ j ∈ I, (U j : Set X)) ∩ h ⁻¹' {t}) := by
  let C : Set (CentralFiber h c) := ConnectedComponents.mk ⁻¹' {a}
  have hxC : x ∈ C := hx
  have hC : C = connectedComponent x := by
    ext y
    change (ConnectedComponents.mk y = a) ↔ y ∈ connectedComponent x
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  let V (j : ↥I) := U j.val
  have hcov : ∀ y ∈ C, ∃ j : ↥I, y.val ∈ V j := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover ⟨y, hy, rfl⟩)
    obtain ⟨hjI, hjy⟩ := mem_iUnion.mp hj
    exact ⟨⟨j, hjI⟩, hjy⟩
  have hmet : ∀ j : ↥I, ∃ y ∈ C, y.val ∈ V j := by
    intro j
    obtain ⟨_, ⟨y, hy, rfl⟩, hj⟩ := hmeets j.val j.property
    exact ⟨y, hy, hj⟩
  letI : Nonempty ↥I := ⟨(hcov x hxC).choose⟩
  obtain ⟨δ, hδ, hg⟩ := exists_glued_finiteCriticalSlices V H
    (hC ▸ isPreconnected_connectedComponent) hcov hmet hxC right hs hε
    (fun t ht j ↦ hslices t ht j.val j.property)
  have hU : ({y : X | y ∈ ⋃ j : ↥I, (V j : Set X)}) = ⋃ j ∈ I, (U j : Set X) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨j.val, mem_iUnion.mpr ⟨j.property, hj⟩⟩
    · intro hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      obtain ⟨hjI, hjy⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j, hjI⟩, hjy⟩
  exact ⟨δ, hδ, fun t ht ↦ hU ▸ hg t ht⟩

end CannasHarness.Smooth.Ch27CriticalHeight
