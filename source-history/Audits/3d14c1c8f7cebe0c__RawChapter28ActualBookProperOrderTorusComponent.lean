import CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Topology IsManifold unitInterval
open scoped ContDiff Manifold Pointwise
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderTorusStratum
open CannasHarness.Chapter28ActualBookProperOrderTorusComponentPaths
open CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus 2) M]
local notation "T" => ActualBookUnitTorus 2
local notation "D" => (Fin 2 → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace 2

/-- Simultaneously specialize the actual proper order to two and the
actual original ambient torus rank to two, without assuming that the
phase lies on the selected integer circle. -/
theorem raw_actual_order_two_full_torus_preserves_literal_component
    (z : Fin 2 → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (p : S z 2) (x : connectedComponent p) :
    letI : MulAction T (S z 2) := actualBookProperOrderStratumMulAction (M:=M) z 2
    letI := actualBookProperOrderComponentTorusMulAction z 2 hAct p
    let F := actualBookProperOrderComponentTorusHomeomorph z 2 hAct p g
    g • connectedComponent p = connectedComponent p ∧
      Nonempty (Path (x:S z 2) (g • (x:S z 2))) ∧ g • x = F x ∧
      ((F x).val : M) = g • (x.val : M) ∧
      ((F.symm x).val : M) = g⁻¹ • (x.val : M) := by
  exact ⟨actualBookProperOrderTorus_image_component z 2 hAct g p,
    ⟨actualBookProperOrderTorusPath z 2 hAct g x.val⟩,rfl,rfl,rfl⟩

#print axioms raw_actual_order_two_full_torus_preserves_literal_component
