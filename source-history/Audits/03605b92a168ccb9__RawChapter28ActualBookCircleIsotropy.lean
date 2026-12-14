import CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCircleReturnLattice
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound

section DoubledPhase
local notation "T" => ActualBookUnitTorus 1
local notation "C" => ActualBookUnitCircle

private def rawBookSingleAxis : T →* C where
  toFun g := Multiplicative.ofAdd (g.toAdd (0:Fin 1))
  map_one' := rfl
  map_mul' _ _ := rfl

local instance : MulAction T C := MulAction.compHom C rawBookSingleAxis
local notation "z₂" => (fun _ : Fin 1 ↦ (2:ℤ))

/-- For the actual rank-one evaluation action restricted by the
doubled cocharacter, the return group is precisely half-integers
and the true phase stabilizer at the original identity has two
points. This does not identify the half-turn with the whole circle. -/
theorem raw_actual_book_double_clock_two_stabilizer :
    actualBookCircleRealReturnGroup z₂ (1:C) = AddSubgroup.zmultiples (1/2:ℝ) ∧
    Finite (actualBookUnitPhaseStabilizer z₂ (1:C)) ∧
    Nat.card (actualBookUnitPhaseStabilizer z₂ (1:C)) = 2 := by
  have hR : actualBookCircleRealReturnGroup z₂ (1:C) = AddSubgroup.zmultiples (1/2:ℝ) := by
    ext t
    change (2:ℤ) • (t : AddCircle (1:ℝ)) + 0 = 0 ↔ t ∈ AddSubgroup.zmultiples (1/2:ℝ)
    rw [add_zero,← AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      rw [Int.smul_one_eq_cast,zsmul_eq_mul] at hk
      rw [zsmul_eq_mul]
      norm_num at hk
      linarith
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      rw [zsmul_eq_mul] at hk
      rw [Int.smul_one_eq_cast,zsmul_eq_mul]
      norm_num
      linarith
  exact ⟨hR,actualBookUnitPhaseStabilizer_card z₂ (1:C) 2 (by decide) hR⟩
end DoubledPhase

section CompactOriginal
variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The compact witness bounds the size of the true finite phase
set everywhere outside the actual full fixed locus. -/
theorem raw_actual_book_compact_bounded_proper_phase_cardinals (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ N : ℕ, ∀ q : M, (¬ ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q) →
      Finite (actualBookUnitPhaseStabilizer z q) ∧ Nat.card (actualBookUnitPhaseStabilizer z q) < N := by
  obtain ⟨N,_,hB⟩ := exists_actualBookUnitPhaseStabilizer_compact_order_bound z hAct
  refine ⟨N,fun q hq ↦ ?_⟩
  rcases hB q with hF | ⟨m,_,hm,_,_,_,hf,hC⟩
  · exact (hq hF).elim
  · exact ⟨hf,hC.symm ▸ hm⟩
end CompactOriginal

#print axioms raw_actual_book_double_clock_two_stabilizer
#print axioms raw_actual_book_compact_bounded_proper_phase_cardinals
