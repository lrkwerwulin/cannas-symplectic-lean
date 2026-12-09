import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-! Countable bad-locus covers used in the regular-value part of the Atiyah
induction. Constructing the actual Hamiltonian cover is a separate step. -/
set_option autoImplicit false
open Set

namespace CannasHarness.BaireHyperplanes

theorem dense_complement_of_countable_cover
    {Y I : Type*} [TopologicalSpace Y] [BaireSpace Y] [Countable I]
    (Bad : Set Y) (A : I → Set Y) (hcover : Bad ⊆ ⋃ i, A i)
    (hclosed : ∀ i, IsClosed (A i)) (hinterior : ∀ i, interior (A i) = ∅) :
    Dense Badᶜ := by
  have h := dense_iInter_of_isOpen
    (f := fun i ↦ (A i)ᶜ) (fun i ↦ (hclosed i).isOpen_compl)
    (fun i ↦ interior_eq_empty_iff_dense_compl.mp (hinterior i))
  refine h.mono ?_
  intro x hx hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hb)
  exact (mem_iInter.mp hx i) hi

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem hyperplane_interior_empty (l : Y →L[ℝ] ℝ) (hl : l ≠ 0) (c : ℝ) :
    interior (l ⁻¹' {c}) = ∅ := by
  have hn : ∃ y : Y, l y ≠ 0 := by
    by_contra h
    push Not at h
    apply hl
    ext y
    exact h y
  obtain ⟨y, hy⟩ := hn
  have hs : Function.Surjective l := by
    intro a
    refine ⟨(a / l y) • y, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hy]
  have ho : IsOpenMap l := l.toLinearMap.isOpenMap_of_finiteDimensional hs
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hO : IsOpen (l '' interior (l ⁻¹' ({c} : Set ℝ))) := ho _ isOpen_interior
  have hSub : l '' interior (l ⁻¹' ({c} : Set ℝ)) ⊆ {c} := by
    rintro _ ⟨q,hq,rfl⟩
    have hh : q ∈ l ⁻¹' ({c} : Set ℝ) := interior_subset hq
    exact hh
  have hz' : l z ∈ interior ({c} : Set ℝ) :=
    interior_maximal hSub hO ⟨z,hz,rfl⟩
  rwa [interior_singleton] at hz'

theorem dense_compl_hyperplane_cover
    {I : Type*} [Countable I] [BaireSpace Y]
    (Bad : Set Y) (l : I → Y →L[ℝ] ℝ) (c : I → ℝ)
    (hn : ∀ i, l i ≠ 0) (h : Bad ⊆ ⋃ i, (l i) ⁻¹' {c i}) :
    Dense Badᶜ := by
  exact dense_complement_of_countable_cover Bad (fun i ↦ (l i) ⁻¹' {c i}) h
    (fun i ↦ isClosed_singleton.preimage (l i).continuous)
    (fun i ↦ hyperplane_interior_empty (l i) (hn i) (c i))

end CannasHarness.BaireHyperplanes
