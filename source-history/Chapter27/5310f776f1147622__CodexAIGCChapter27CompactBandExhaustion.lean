import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false
set_option warningAsError true

open Set

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [T2Space B]

/-- A cover of the central slice of a compact set by an open subset covers
its slices throughout one open neighborhood of the central value. -/
theorem compact_band_exhaustion (h : X → B) (hh : Continuous h)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (c : B)
    (hc : K ∩ h ⁻¹' {c} ⊆ U) :
    ∃ J : Set B, IsOpen J ∧ c ∈ J ∧ K ∩ h ⁻¹' J ⊆ U := by
  let Z := h '' (K \ U)
  have hZ : IsClosed Z := ((hK.diff hU).image hh).isClosed
  refine ⟨Zᶜ, hZ.isOpen_compl, ?_, ?_⟩
  · intro hz
    obtain ⟨x, ⟨hxK, hxU⟩, hxc⟩ := hz
    exact hxU (hc ⟨hxK, hxc⟩)
  · intro x ⟨hxK, hxJ⟩
    by_contra hxU
    exact hxJ ⟨x, ⟨hxK, hxU⟩, rfl⟩

end CannasHarness.Smooth.Ch27CriticalHeight
