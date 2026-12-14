import CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
import CannasHarness.Chapter28NativeCyclicStratumComponentManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentRank
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentManifold
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas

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

/-- The charts come from the verified original action and actual positive
proper order, not supplied independent coordinate data. -/
def actualBookProperOrderCyclicCharts (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z m) :
    ActualCyclicStratumChart (E:=E) (S z m) (actualBookRationalOrbitMap (M:=M) z 1 m) p := by
  letI hComplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h : Nonempty (ActualCyclicStratumChart (E:=E) (S z m)
      (actualBookRationalOrbitMap (M:=M) z 1 m) p) :=
    exists_actualBookCircleProperOrderNativeChart z m hm hAct p
  exact Classical.choice h

theorem actualBookCircleProperOrderComponent_open_pathConnected_rank (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z m) :
    IsOpen (connectedComponent p) ∧ IsPathConnected (connectedComponent p) ∧
      ∀ q : connectedComponent p, Module.finrank ℝ (K z m q.1) = Module.finrank ℝ (K z m p) := by
  let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
  obtain ⟨hO,hP⟩ := cyclicStratum_connectedComponent_open_pathConnected A p
  exact ⟨hO,hP,cyclicStratum_finrank_constant_on_component A p⟩

/-- One native model on the actual connected component of the original
order-m stratum. Different components need not have the same rank. -/
@[reducible] def actualBookProperOrderComponentChartedSpace (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z m) :
    ChartedSpace (K z m p) (connectedComponent p) :=
  cyclicStratumComponentChartedSpace (actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct) p

theorem actualBookCircleProperOrderComponent_native (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z m) :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    IsManifold 𝓘(ℝ,K z m p) ∞ (connectedComponent p) ∧
      ContMDiff 𝓘(ℝ,K z m p) IE ∞ (fun q : connectedComponent p ↦ ((q:S z m):M)) :=
  ⟨cyclicStratumComponent_isManifold (actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct) p,
    cyclicStratumComponent_inclusion_contMDiff (actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct) p⟩

theorem actualBookCircleProperOrderComponent_chartAt (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace (E:=E) (M:=M) z m hm hAct p
    chartAt (K z m p) q =
      cyclicStratumComponentChart (actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct) p q := rfl

#print axioms actualBookProperOrderCyclicCharts
#print axioms actualBookCircleProperOrderComponent_open_pathConnected_rank
#print axioms actualBookProperOrderComponentChartedSpace
#print axioms actualBookCircleProperOrderComponent_native
#print axioms actualBookCircleProperOrderComponent_chartAt
end CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
