import CannasHarness.CodexAIGCChapter27CentralOverlapGraph
import CannasHarness.CodexAIGCChapter27FiniteCriticalSliceUnion

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

/-- The finite chart cover of a central connected portion produces a
connected nearby union on each present side, without a supplied chain.
The slices in individual boxes must be connected there. -/
theorem exists_glued_finiteCriticalSlices {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : X → ℝ} {c : ℝ} (U : ι → Opens X) (H : HasSideClassifyingCover h c)
    {C : Set (CentralFiber h c)} (hC : IsPreconnected C)
    (hcover : ∀ x ∈ C, ∃ i, x.val ∈ U i) (hmeets : ∀ i, ∃ x ∈ C, x.val ∈ U i)
    {x : CentralFiber h c} (hx : x ∈ C) (right : Bool) (hs : SidePresent h x.val right)
    {ε : ℝ} (hε : 0 < ε) (hslices : ∀ t ∈ signedBand c ε right, ∀ i,
      IsConnected (chartFiberSlice (h := h) (U i) t)) :
    ∃ δ > 0, ∀ t ∈ signedBand c δ right,
      IsConnected ({y : X | y ∈ ⋃ i, (U i : Set X)} ∩ h ⁻¹' {t}) := by
  obtain ⟨δ,hδ,hnear⟩ := exists_concentrated_finite_union U H hC hx right hs
    (connected_centralOverlapGraph U hC hcover hmeets) hε hslices
  refine ⟨δ,hδ,fun t ht ↦ ?_⟩
  have eqs : (⋃ i, chartFiberSlice (h := h) (U i) t) =
      ({y : X | y ∈ ⋃ i, (U i : Set X)} ∩ h ⁻¹' {t}) := by
    ext y
    simp only [mem_iUnion,chartFiberSlice,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_singleton_iff]
    exact ⟨fun ⟨i,hi,hy⟩ ↦ ⟨⟨i,hi⟩,hy⟩,fun ⟨⟨i,hi⟩,hy⟩ ↦ ⟨i,hi,hy⟩⟩
  exact eqs ▸ hnear t ht

end CannasHarness.Smooth.Ch27CriticalHeight
