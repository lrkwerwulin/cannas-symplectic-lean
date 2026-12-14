import CannasHarness.HW23ActualBookMovingPrimitiveTelescoping

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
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

theorem raw_moving_horner_fold_actual_d
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (C : ℕ → (Fms[h])) (n : ℕ) (hc : ∀ i ≤ n, C i ∈ (Pure[h]) (2*i))
    (hd : ∀ i ≤ n, (Der[h]) (C i) = (Ins[h]) (C (i+1))) :
    (Der[h]) (hw23ActualBookMovingPrimitiveFold h C (n+1)) = (Ins[h]) (C (n+1)) :=
  hw23ActualBookMovingPrimitiveFold_ordinaryD h C n hc hd

theorem raw_moving_actual_primitive_of_coefficient_chain
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (C : ℕ → (Fms[h])) (n : ℕ) (hn : Module.finrank ℝ E = 2*(n+1))
    (hc : ∀ i ≤ n+1, C i ∈ (Pure[h]) (2*i))
    (hd : ∀ i ≤ n, (Der[h]) (C i) = (Ins[h]) (C (i+1))) :
    let B := (-1:ℝ) • ((Conn[h]) * hw23ActualBookMovingPrimitiveFold h C (n+1))
    B ∈ (Pure[h]) (2*n+1) ∧ (Der[h]) B = C (n+1) :=
  hw23ActualBookMovingPrimitive_exact h C n hn hc hd

#print axioms raw_moving_horner_fold_actual_d
#print axioms raw_moving_actual_primitive_of_coefficient_chain
end CannasHarness.HW23
