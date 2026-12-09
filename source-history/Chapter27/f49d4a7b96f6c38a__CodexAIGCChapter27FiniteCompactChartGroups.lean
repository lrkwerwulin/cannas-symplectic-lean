import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Bases.Finite

set_option autoImplicit false
set_option warningAsError true

open Set Topology
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]

/-- Distinct compact sets have disjoint open neighborhoods simultaneously. -/
theorem disjoint_open_neighborhoods_of_finite_compacts (C : ι → Set X)
    (hC : ∀ i, IsCompact (C i)) (hd : Pairwise (Disjoint on C)) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i) ∧ C i ⊆ V i) ∧
      Pairwise (Disjoint on V) := by
  have hf : Pairwise (Disjoint on (fun i ↦ 𝓝ˢ (C i))) := by
    intro i j hij
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed
      (hC i) (hC j) (hC j).isClosed (hd hij)).disjoint_nhdsSet
  exact hf.exists_mem_filter_basis_of_disjoint (fun i ↦ hasBasis_nhdsSet (C i))

/-- Select actual members of the given chart family. Each selected chart meets
its compact set, and different groups have disjoint unions. -/
theorem finite_disjoint_compact_chart_groups (C : ι → Set X)
    (hC : ∀ i, IsCompact (C i)) (hd : Pairwise (Disjoint on C))
    (U : κ → Set X) (hU : ∀ j, IsOpen (U j))
    (hb : ∀ i x, x ∈ C i → ∀ V : Set X, IsOpen V → x ∈ V →
      ∃ j, x ∈ U j ∧ U j ⊆ V) :
    ∃ I : ι → Finset κ,
      (∀ i, C i ⊆ ⋃ j ∈ I i, U j) ∧
      (∀ i j, j ∈ I i → (C i ∩ U j).Nonempty) ∧
      Pairwise (Disjoint on (fun i ↦ ⋃ j ∈ I i, U j)) := by
  classical
  obtain ⟨V, hV, hdV⟩ := disjoint_open_neighborhoods_of_finite_compacts C hC hd
  have hchoose (i : ι) : ∃ I : Finset κ, (C i ⊆ ⋃ j ∈ I, U j) ∧
      ∀ j ∈ I, (C i ∩ U j).Nonempty ∧ U j ⊆ V i := by
    let G := {j : κ | (C i ∩ U j).Nonempty ∧ U j ⊆ V i}
    have hcover : C i ⊆ ⋃ j : G, U j.val := by
      intro x hx
      obtain ⟨j, hj, hsub⟩ := hb i x hx (V i) (hV i).1 ((hV i).2 hx)
      exact mem_iUnion.mpr ⟨⟨j, ⟨⟨x, hx, hj⟩, hsub⟩⟩, hj⟩
    obtain ⟨J, hJ⟩ := (hC i).elim_finite_subcover (fun j : G ↦ U j.val)
      (fun j ↦ hU j.val) hcover
    refine ⟨J.image Subtype.val, ?_, ?_⟩
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ hx)
      obtain ⟨hjJ, hjx⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨j.val, mem_iUnion.mpr
        ⟨Finset.mem_image.mpr ⟨j, hjJ, rfl⟩, hjx⟩⟩
    · intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact k.property
  choose I hI hsubset using hchoose
  refine ⟨I, hI, fun i j hj ↦ (hsubset i j hj).1, ?_⟩
  have hsub : ∀ i, (⋃ j ∈ I i, U j) ⊆ V i :=
    fun i ↦ iUnion_subset fun j ↦ iUnion_subset fun hj ↦ (hsubset i j hj).2
  intro i j hij
  exact (hdV hij).mono (hsub i) (hsub j)

end CannasHarness.Smooth.Ch27CriticalHeight
