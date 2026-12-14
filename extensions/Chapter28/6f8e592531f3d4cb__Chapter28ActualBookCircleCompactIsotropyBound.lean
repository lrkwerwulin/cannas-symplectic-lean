import CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
import CannasHarness.Chapter28ActualBookCompactUniformPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1670000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookCompactUniformPhase
open CannasHarness.Chapter28ActualBookCircleReturnLattice
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- On the same compact original carrier and fixed direction,
proper circle stabilizers have one true finite cardinal bound.
The bound is for the actual subgroup, not the set of real time lifts. -/
theorem exists_actualBookUnitPhaseStabilizer_compact_order_bound (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ N : ℕ, 1 < N ∧ ∀ q : M,
      (∀ a : C, actualBookCircleRestrictedAction z (a,q) = q) ∨
      ∃ m : ℕ, 0 < m ∧ m < N ∧
        actualBookCircleRealReturnGroup z q = AddSubgroup.zmultiples (1/(m:ℝ)) ∧
        IsLeast {t : ℝ | 0 < t ∧ t ∈ actualBookCircleRealReturnGroup z q} (1/(m:ℝ)) ∧
        actualBookUnitPhaseStabilizer z q = Subgroup.zpowers (actualBookUnitCircleClock (1/(m:ℝ))) ∧
        Finite (actualBookUnitPhaseStabilizer z q) ∧ Nat.card (actualBookUnitPhaseStabilizer z q) = m := by
  obtain ⟨ε,hε,hReturn⟩ := exists_actualBookUnitCircle_compact_uniform_no_short_return z hAct
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  let N := j+2
  have hN : 1 < N := by dsimp [N]; omega
  have hjR : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hjN : (j:ℝ)+1 ≤ (N:ℝ) := by
    exact_mod_cast (show j+1 ≤ N by dsimp [N]; omega)
  refine ⟨N,hN,fun q ↦ ?_⟩
  by_cases hq : ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q
  · exact Or.inl hq
  obtain ⟨m,hm,hRm,hLeast,hS,hF,hC⟩ := actualBookUnitPhaseStabilizer_finite_cyclic_if_not_full z hAct q hq
  have hBound : m < N := by
    by_contra! hNM
    have hjm : (j:ℝ)+1 ≤ (m:ℝ) := hjN.trans (Nat.cast_le.mpr hNM)
    have ht : (1:ℝ)/(m:ℝ) < ε := (one_div_le_one_div_of_le hjR hjm).trans_lt hj
    exact hq ((hReturn q _ hLeast.1.1 ht).mp hLeast.1.2)
  exact Or.inr ⟨m,hm,hBound,hRm,hLeast,hS,hF,hC⟩

#print axioms exists_actualBookUnitPhaseStabilizer_compact_order_bound
end CannasHarness.Chapter28ActualBookCircleCompactIsotropyBound
