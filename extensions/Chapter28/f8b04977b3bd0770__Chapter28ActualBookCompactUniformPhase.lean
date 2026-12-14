import CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCompactUniformPhase
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The single positive time margin really covers the entire
original compact M, not just a given fixed locus. The auxiliary
candidate 1 makes the minimum genuine even for empty M. -/
theorem exists_actualBookUnitCircle_compact_uniform_no_short_return (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : M, ∀ h : ℝ, 0 < h → h < ε →
      (actualBookUnitCircleRealAction z (h,q) = q ↔ ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q) := by
  classical
  choose r hR U hU hp hChart hLocal using fun p : M ↦ exists_actualBookUnitCircle_short_returns_full_fixed z hAct p
  have hCover : (univ : Set M) ⊆ ⋃ p : M, U p := fun p _ ↦ mem_iUnion.mpr ⟨p,hp p⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hCover
  let T₀ : Finset ℝ := insert 1 (s.image r)
  have hT : T₀.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let ε := T₀.min' hT
  have hMem : ε ∈ T₀ := Finset.min'_mem _ _
  have hε : 0 < ε := by
    rcases Finset.mem_insert.mp hMem with h1 | hIm
    · rw [h1]
      exact zero_lt_one
    · obtain ⟨x,_,he⟩ := Finset.mem_image.mp hIm
      rw [← he]
      exact hR x
  refine ⟨ε,hε,fun q h hh he ↦ ?_⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (mem_univ q))
  obtain ⟨hps,hqp⟩ := mem_iUnion.mp hp
  have hpr : r p ∈ T₀ := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p,hps,rfl⟩)
  have hle : ε ≤ r p := Finset.min'_le _ _ hpr
  exact (hLocal p q hqp h hh (he.trans_le hle)).1

/-- For the actual original compact action there is one finite
order for the whole manifold, and the same equality holds for every
larger claimed order: the whole pointwise fixed sets agree literally. -/
theorem exists_actualBookUnitCircle_compact_uniform_finite_phase (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ N : ℕ, 1 < N ∧ ∀ m ≥ N,
      {q : M | actualBookCircleRestrictedAction z (actualBookUnitCircleClock (1/(m:ℝ)),q) = q} =
        {q : M | ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q} := by
  obtain ⟨ε,hε,hReturn⟩ := exists_actualBookUnitCircle_compact_uniform_no_short_return z hAct
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  let N := j+2
  have hN : 1 < N := by dsimp [N]; omega
  refine ⟨N,hN,fun m hm ↦ ?_⟩
  ext q
  have hmn : (j:ℝ)+1 ≤ (m:ℝ) := by
    exact_mod_cast (show j+1≤m by dsimp [N] at hm; omega)
  have hjp : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hmp : (0:ℝ) < (m:ℝ) := hjp.trans_le hmn
  have hlt : (1:ℝ)/(m:ℝ) < ε := (one_div_le_one_div_of_le hjp hmn).trans_lt hj
  exact hReturn q (1/(m:ℝ)) (div_pos zero_lt_one hmp) hlt

#print axioms exists_actualBookUnitCircle_compact_uniform_no_short_return
#print axioms exists_actualBookUnitCircle_compact_uniform_finite_phase
end CannasHarness.Chapter28ActualBookCompactUniformPhase
