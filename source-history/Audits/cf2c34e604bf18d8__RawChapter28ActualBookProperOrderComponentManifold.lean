import CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
  [T2Space M] [CompactSpace M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- Order two needs no primitive direction, global action effectiveness,
or externally supplied rank equality/atlas. The entire actual component,
not just the chart through p, uses the true same model. -/
theorem raw_actual_book_order_two_component_manifold (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z 2) :
    IsOpen (connectedComponent p) ∧ IsPathConnected (connectedComponent p) ∧
      (letI := actualBookProperOrderComponentChartedSpace z 2 (by decide) hAct p
       IsManifold 𝓘(ℝ,K z 2 p) ∞ (connectedComponent p) ∧
         ContMDiff 𝓘(ℝ,K z 2 p) IE ∞ (fun q : connectedComponent p ↦ ((q:S z 2):M))) := by
  obtain ⟨hO,hP,_⟩ := actualBookCircleProperOrderComponent_open_pathConnected_rank z 2 (by decide) hAct p
  exact ⟨hO,hP,actualBookCircleProperOrderComponent_native z 2 (by decide) hAct p⟩

/-- A second center in the literal component really gives a centered
chart in the first center's actual fixed tangent model. -/
theorem raw_actual_book_common_component_model_at_second_center (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    Module.finrank ℝ (K z m q.1) = Module.finrank ℝ (K z m p) ∧
      (letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
       q ∈ (chartAt (K z m p) q).source ∧ chartAt (K z m p) q q = 0) := by
  refine ⟨(actualBookCircleProperOrderComponent_open_pathConnected_rank z m hm hAct p).2.2 q,?_⟩
  rw [actualBookCircleProperOrderComponent_chartAt z m hm hAct p q]
  exact cyclicStratumComponentChart_center (actualBookProperOrderCyclicCharts z m hm hAct) p q

#print axioms raw_actual_book_order_two_component_manifold
#print axioms raw_actual_book_common_component_model_at_second_center
