import CannasHarness.Chapter28FinitePatchRoutes
import Mathlib.Topology.Connected.Clopen

/-! Actual finite source routes are CONSTRUCTED from genuine interiors
covering a preconnected space. No path, graph-connectivity or chain
witness is a premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Chapter28ActualPatchRouteConnectivity
open CannasHarness.Chapter28FinitePatchRoutes
variable {X I : Type*} [TopologicalSpace X] [PreconnectedSpace X]
  (K : I→Set X) (hCover : ∀x : X,∃i : I,x∈interior (K i))
include hCover in
theorem exists_actual_finite_patch_route (x y : X) : Nonempty (PatchRoute K x y) := by
  let R : Set X := {z | Nonempty (PatchRoute K x z)}
  have hOpen : IsOpen R := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨i,hi⟩ := hCover z
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds hi) ?_
    intro w hw
    obtain ⟨gamma⟩ := hz
    exact ⟨gamma.append (.cons i (interior_subset hi) (interior_subset hw) (.nil w))⟩
  have hComp : IsOpen Rᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨i,hi⟩ := hCover z
    refine Filter.mem_of_superset (isOpen_interior.mem_nhds hi) ?_
    intro w hw hwr
    obtain ⟨gamma⟩ := hwr
    exact hz ⟨gamma.append (.cons i (interior_subset hw) (interior_subset hi) (.nil z))⟩
  have hAll : R=Set.univ := (show IsClopen R from ⟨isOpen_compl_iff.mp hComp,hOpen⟩).eq_univ
    ⟨x,⟨.nil x⟩⟩
  change y∈R
  rw [hAll]
  exact Set.mem_univ y

end CannasHarness.Chapter28ActualPatchRouteConnectivity
