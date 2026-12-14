import CannasHarness.HW23ActualBookMovingHorizontalPart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "Pure[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Ins[" act "]" => actualCartanContraction (OpenM[act]) (TimeU[act])
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])
local notation "Conn[" act "]" => Subtype.val (hw23ActualBookMovingHaarOne act)

theorem raw_book_moving_horizontal_part_pure_and_horizontal
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) {n : ℕ}
    (a : (Fms[h])) (ha : a ∈ (Pure[h]) n) :
    (a - (Conn[h]) * (Ins[h]) a ∈ (Pure[h]) n) ∧ (Ins[h]) (a - (Conn[h]) * (Ins[h]) a) = 0 :=
  ⟨hw23ActualBookMovingHorizontalPart_grade h a ha,hw23ActualBookMovingHorizontalPart_insert_zero h a⟩

theorem raw_book_moving_horizontal_part_actual_d
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) {n : ℕ} (a : (Fms[h])) (ha : a ∈ (Pure[h]) n) :
    (Der[h]) (a - (Conn[h]) * (Ins[h]) a) = (Der[h]) a - (Der[h]) (Conn[h]) * (Ins[h]) a - (Conn[h]) * (Ins[h]) ((Der[h]) a) :=
  hw23ActualBookMovingHorizontalPart_ordinaryD h a ha

#print axioms raw_book_moving_horizontal_part_pure_and_horizontal
#print axioms raw_book_moving_horizontal_part_actual_d
end CannasHarness.HW23
