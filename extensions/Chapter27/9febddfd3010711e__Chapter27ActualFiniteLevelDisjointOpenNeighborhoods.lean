import Mathlib.Topology.Separation.Regular
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5400000
noncomputable section
open Set Filter Function Topology
namespace CannasHarness.Smooth.Ch27ActualLevelGluing
variable {M ι : Type*} [TopologicalSpace M] [NormalSpace M] [Finite ι]

/-- Actual family of disjoint ambient open neighborhoods of finitely
many pairwise disjoint original closed pieces. Uses true pairwise
normal separation and finite intersections of BOTH sides. -/
theorem actual_finite_level_disjoint_open_neighborhoods
    (K : ι → Set M) (hc : ∀ i, IsClosed (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ U : ι → Set M, (∀ i, IsOpen (U i) ∧ K i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  have h (i j : ι) (hij : i≠j) :
      ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ K i⊆A ∧ K j⊆B ∧ Disjoint A B := by
    obtain ⟨A,B,hA,hB,hKA,hKB,hAB⟩ := normal_separation (hc i) (hc j) (hd hij)
    exact ⟨A,B,hA,hB,hKA,hKB,hAB⟩
  choose A B hA hB hKA hKB hAB using h
  let U (i : ι) : Set M :=
    (⋂ j : {j : ι // j≠i}, A i j.1 j.2.symm) ∩ (⋂ j : {j : ι // j≠i}, B j.1 i j.2)
  have hUo (i : ι) : IsOpen (U i) :=
    (isOpen_iInter_of_finite (fun j => hA _ _ j.2.symm)).inter
      (isOpen_iInter_of_finite (fun j => hB _ _ j.2))
  have hKu (i : ι) : K i ⊆ U i := by
    intro x hx
    exact ⟨mem_iInter.mpr (fun j => hKA i j.1 j.2.symm hx),
      mem_iInter.mpr (fun j => hKB j.1 i j.2 hx)⟩
  refine ⟨U,fun i => ⟨hUo i,hKu i⟩,?_⟩
  intro i j hij
  apply Disjoint.mono _ _ (hAB i j hij)
  · intro x hx
    exact mem_iInter.mp hx.1 ⟨j,hij.symm⟩
  · intro x hx
    exact mem_iInter.mp hx.2 ⟨i,hij⟩

#print axioms actual_finite_level_disjoint_open_neighborhoods
end CannasHarness.Smooth.Ch27ActualLevelGluing
