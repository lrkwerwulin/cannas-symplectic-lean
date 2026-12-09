import Mathlib.Topology.Connected.Clopen

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {F : Type*} [TopologicalSpace F]

/-- An open preconnected neighborhood for each point, not a full
neighborhood basis, is enough to make the components open. -/
theorem components_open_of_open_preconnected_cover
    (h : ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ IsPreconnected U)
    (x : F) : IsOpen (connectedComponent x) := by
  classical
  choose U hU hmem hpc using h
  let W := ⋃ y : connectedComponent x, U y.val
  have hW : W = connectedComponent x := by
    apply subset_antisymm
    · intro z hz
      obtain ⟨y, hy⟩ := mem_iUnion.mp hz
      rw [connectedComponent_eq y.property]
      exact (hpc y.val).subset_connectedComponent (hmem y.val) hy
    · intro y hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, hmem y⟩
  rw [← hW]
  exact isOpen_iUnion fun y ↦ hU y.val

/-- Compactness then supplies a finite list of the genuine components,
each clopen. The conclusion uses Mathlib's actual component quotient. -/
theorem finite_clopen_components_of_open_preconnected_cover [CompactSpace F]
    (h : ∀ x : F, ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ IsPreconnected U) :
    Finite (ConnectedComponents F) ∧ ∀ x : F, IsClopen (connectedComponent x) := by
  classical
  choose U hU hmem hpc using h
  have hcover : (univ : Set F) ⊆ ⋃ y : F, U y :=
    fun x _ ↦ mem_iUnion.mpr ⟨x, hmem x⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let f : ↥I → ConnectedComponents F := fun i ↦ ConnectedComponents.mk i.val
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI (mem_univ x))
    obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
    refine ⟨⟨i, hiI⟩, ?_⟩
    exact ConnectedComponents.coe_eq_coe'.mpr
      ((connectedComponent_eq ((hpc i).subset_connectedComponent (hmem i) hxi)) ▸
        (mem_connectedComponent (x := i)))
  exact ⟨Finite.of_surjective f hf, fun x ↦
    ⟨isClosed_connectedComponent, components_open_of_open_preconnected_cover (fun y ↦ ⟨U y, hU y, hmem y, hpc y⟩) x⟩⟩

end CannasHarness.Smooth.Ch27CriticalHeight
