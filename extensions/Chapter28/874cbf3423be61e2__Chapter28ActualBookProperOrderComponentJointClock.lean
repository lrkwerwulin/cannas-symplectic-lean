import CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderComponentJointClock
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
open CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The original real clock with its actual initial point allowed to
vary in this same proper-order component. Each curve is the literal
previously verified component-valued original orbit. -/
def actualBookProperOrderComponentJointClock (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (x : ℝ × connectedComponent p) : connectedComponent p :=
  actualBookProperOrderComponentOrbitCurve z m hAct p x.2 x.1

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [FiniteDimensional ℝ E]
  [T2Space M] [CompactSpace M]

/-- Joint native smoothness of the actual real action into the original
proper-order component, including variation of the initial point. -/
theorem actualBookProperOrderComponentJointClock_contMDiff (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    let I := 𝓘(ℝ,K z m p)
    ContMDiff (ModelWithCorners.prod IR I) I ∞ (actualBookProperOrderComponentJointClock z m hAct p) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let I := 𝓘(ℝ,K z m p)
  let IP := ModelWithCorners.prod IR I
  let N := connectedComponent p
  let i := fun q : N ↦ ((q:S z m):M)
  let G := actualBookProperOrderComponentJointClock z m hAct p
  let g : ℝ × N → M := fun x ↦ actualBookUnitCircleRealAction z (x.1,i x.2)
  let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
  have hi : ContMDiff I IE ∞ i := (actualBookCircleProperOrderComponent_native z m hm hAct p).2
  have hg : ContMDiff IP IE ∞ g :=
    (actualBookUnitCircleRealAction_contMDiff z hAct).comp
      (contMDiff_fst.prodMk (hi.comp contMDiff_snd))
  have hG : Continuous G :=
    (hg.continuous.subtype_mk (fun x => ((G x:S z m)).property)).subtype_mk
      (fun x => (G x).property)
  change ContMDiff IP I ∞ G
  intro x
  let r := G x
  let B := A r.1
  let L := cyclicStratumComponentModelEquiv A p r
  let Iq := 𝓘(ℝ,K z m r.1)
  have hB : ContMDiffAt IE IE ∞ B.ambient (g x) :=
    B.ambient_smooth.contMDiffAt (B.ambient.open_source.mem_nhds B.center_ambient)
  have hP : ContMDiff IE Iq ∞ B.projection := B.projection.contDiff.contMDiff
  have hL : ContMDiff Iq I ∞ L := L.contDiff.contMDiff
  apply contMDiffAt_iff_target.mpr
  refine ⟨hG.continuousAt,?_⟩
  change ContMDiffAt IP I ∞ (cyclicStratumComponentChart A p r ∘ G) x
  have hEq : (cyclicStratumComponentChart A p r ∘ G) =
      (fun y : ℝ × N ↦ L (B.projection (B.ambient (g y)))) :=
    funext fun y => congrArg L (B.chart_formula ((G y:N):S z m))
  rw [hEq]
  exact hL.contMDiffAt.comp x (hP.contMDiffAt.comp x (hB.comp x (hg x)))

#print axioms actualBookProperOrderComponentJointClock
#print axioms actualBookProperOrderComponentJointClock_contMDiff
end CannasHarness.Chapter28ActualBookProperOrderComponentJointClock
