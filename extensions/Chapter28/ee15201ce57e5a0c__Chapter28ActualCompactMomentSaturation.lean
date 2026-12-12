import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualCompactMomentSaturation

variable {M N V : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace V]
  [CompactSpace M] [CompactSpace N] [T2Space V]

/-- Actual saturation near a given fiber: remove the closed image of
the complement. This is an ORIGINAL inverse-image neighborhood, not
just a neighborhood of one representative inside the orbit. -/
theorem exists_actualMomentSaturatedOpenNeighborhood
    (μ : M→V) (hμ : Continuous μ) (W : Set M) (hW : IsOpen W) (q : V)
    (hFiber : μ ⁻¹' ({q}:Set V)⊆W) :
    ∃ U : Set V,IsOpen U ∧ q∈U ∧ μ ⁻¹' U⊆W := by
  classical
  let B := μ '' Wᶜ
  have hB : IsClosed B := (hW.isClosed_compl.isCompact.image hμ).isClosed
  refine ⟨Bᶜ,hB.isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxq⟩
    exact hx (hFiber (mem_singleton_iff.mpr hxq))
  · intro x hx
    by_contra hxW
    exact hx ⟨x,hxW,rfl⟩

/-- Two independent actual orbit-neighborhood comparisons can use
exactly the SAME small ambient moment patch. -/
theorem exists_actualCommonMomentSaturatedOpenNeighborhood
    (μ : M→V) (ν : N→V) (hμ : Continuous μ) (hν : Continuous ν)
    (WM : Set M) (WN : Set N) (hWM : IsOpen WM) (hWN : IsOpen WN) (q : V)
    (hFiberM : μ ⁻¹' ({q}:Set V)⊆WM) (hFiberN : ν ⁻¹' ({q}:Set V)⊆WN) :
    ∃ U : Set V,IsOpen U ∧ q∈U ∧ μ ⁻¹' U⊆WM ∧ ν ⁻¹' U⊆WN := by
  obtain ⟨UM,hUM,hqM,hM⟩ := exists_actualMomentSaturatedOpenNeighborhood μ hμ WM hWM q hFiberM
  obtain ⟨UN,hUN,hqN,hN⟩ := exists_actualMomentSaturatedOpenNeighborhood ν hν WN hWN q hFiberN
  exact ⟨UM∩UN,hUM.inter hUN,⟨hqM,hqN⟩,fun _ hx↦hM hx.1,fun _ hx↦hN hx.2⟩

end CannasHarness.Chapter28ActualCompactMomentSaturation
