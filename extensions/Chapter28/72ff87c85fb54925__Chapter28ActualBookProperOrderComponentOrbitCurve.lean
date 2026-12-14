import CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold
import CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookCircleProperOrderComponentManifold

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "S" => actualBookCircleProperOrderSet (M:=M)

/-- The original real orbit preserves the entire actual fixing
subgroup, not just its cardinality. Abelian cancellation is on the
same period-one group and action. -/
theorem actualBookProperOrderOrbit_same_stabilizer (z : Fin n → ℤ) (t : ℝ) (x : M) :
    actualBookUnitPhaseStabilizer z (actualBookUnitCircleRealAction z (t,x)) =
      actualBookUnitPhaseStabilizer z x := by
  letI : MulAction C M := actualBookRestrictedCircleMulAction (M:=M) z
  let b := actualBookUnitCircleClock t
  change MulAction.stabilizer C (b • x) = MulAction.stabilizer C x
  ext a
  change a • (b • x) = b • x ↔ a • x = x
  rw [← mul_smul,mul_comm a b,mul_smul]
  exact (MulAction.injective b).eq_iff

theorem actualBookProperOrderOrbit_mem (z : Fin n → ℤ) (m : ℕ) (q : S z m) (t : ℝ) :
    actualBookUnitCircleRealAction z (t,(q:M)) ∈ S z m := by
  let x := actualBookUnitCircleRealAction z (t,(q:M))
  have hS : actualBookUnitPhaseStabilizer z x = actualBookUnitPhaseStabilizer z (q:M) :=
    actualBookProperOrderOrbit_same_stabilizer z t (q:M)
  refine ⟨?_, (congrArg (fun H : Subgroup C ↦ Nat.card H) hS).trans q.property.2⟩
  intro hx
  apply q.property.1
  apply (actualBookUnitPhaseStabilizer_eq_top_iff z (q:M)).mp
  rw [←hS]
  exact (actualBookUnitPhaseStabilizer_eq_top_iff z x).mpr hx

def actualBookProperOrderOrbitSubtype (z : Fin n → ℤ) (m : ℕ) (q : S z m) (t : ℝ) : S z m :=
  ⟨actualBookUnitCircleRealAction z (t,(q:M)),actualBookProperOrderOrbit_mem z m q t⟩

theorem actualBookProperOrderOrbitSubtype_zero (z : Fin n → ℤ) (m : ℕ) (q : S z m) :
    actualBookProperOrderOrbitSubtype z m q 0 = q :=
  Subtype.ext (actualBookUnitCircleRealAction_zero z (q:M))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "K" => ActualBookProperOrderLinearModel (E:=E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

theorem actualBookRealOrbitCurve_contMDiff (z : Fin n → ℤ) (q : M)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ContMDiff IR IE ∞ (fun t : ℝ ↦ actualBookUnitCircleRealAction z (t,q)) :=
  (actualBookUnitCircleRealAction_contMDiff z hAct).comp (contMDiff_id.prodMk contMDiff_const)

theorem actualBookProperOrderOrbitSubtype_continuous (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (q : S z m) : Continuous (actualBookProperOrderOrbitSubtype z m q) :=
  (actualBookRealOrbitCurve_contMDiff z (q:M) hAct).continuous.subtype_mk
    (actualBookProperOrderOrbit_mem z m q)

/-- The entire continuous original orbit lies in the same literal
connected component, not merely the same finite-order carrier. -/
theorem actualBookProperOrderOrbit_mem_component (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) (t : ℝ) :
    actualBookProperOrderOrbitSubtype z m (q:S z m) t ∈ connectedComponent p := by
  let g := actualBookProperOrderOrbitSubtype z m (q:S z m)
  have hg : IsPreconnected (range g) :=
    isPreconnected_range (actualBookProperOrderOrbitSubtype_continuous z m hAct q.1)
  have hq : (q:S z m) ∈ range g := ⟨0,actualBookProperOrderOrbitSubtype_zero z m q.1⟩
  have hmem : g t ∈ connectedComponent (q:S z m) :=
    hg.subset_connectedComponent hq (mem_range_self t)
  exact (connectedComponent_eq q.property).symm.subset hmem

/-- The actual physical real orbit curve valued in the inherited
component; its ambient value is definitionally the original orbit. -/
def actualBookProperOrderComponentOrbitCurve (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) (t : ℝ) : connectedComponent p :=
  ⟨actualBookProperOrderOrbitSubtype z m q.1 t,actualBookProperOrderOrbit_mem_component z m hAct p q t⟩

theorem actualBookProperOrderComponentOrbitCurve_zero (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    actualBookProperOrderComponentOrbitCurve z m hAct p q 0=q :=
  Subtype.ext (actualBookProperOrderOrbitSubtype_zero z m q.1)

theorem actualBookProperOrderComponentOrbitCurve_continuous (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    Continuous (actualBookProperOrderComponentOrbitCurve z m hAct p q) :=
  (actualBookProperOrderOrbitSubtype_continuous z m hAct q.1).subtype_mk
    (actualBookProperOrderOrbit_mem_component z m hAct p q)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [FiniteDimensional ℝ E]
  [T2Space M] [CompactSpace M]

/-- Smoothness of the original curve as a map into the already
installed native component, not just its ambient smoothness. -/
theorem actualBookProperOrderComponentOrbitCurve_contMDiff (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (q : connectedComponent p) :
    letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
    ContMDiff IR 𝓘(ℝ,K z m p) ∞ (actualBookProperOrderComponentOrbitCurve z m hAct p q) := by
  letI := actualBookProperOrderComponentChartedSpace z m hm hAct p
  let I := 𝓘(ℝ,K z m p)
  let G := actualBookProperOrderComponentOrbitCurve z m hAct p q
  let g : ℝ → M := fun t ↦ actualBookUnitCircleRealAction z (t,((q:S z m):M))
  let A := actualBookProperOrderCyclicCharts (E:=E) (M:=M) z m hm hAct
  have hG : Continuous G := actualBookProperOrderComponentOrbitCurve_continuous z m hAct p q
  have hg : ContMDiff IR IE ∞ g := actualBookRealOrbitCurve_contMDiff z ((q:S z m):M) hAct
  intro t
  let r := G t
  let B := A r.1
  let L := cyclicStratumComponentModelEquiv A p r
  let Iq := 𝓘(ℝ,K z m r.1)
  have hB : ContMDiffAt IE IE ∞ B.ambient (g t) :=
    B.ambient_smooth.contMDiffAt (B.ambient.open_source.mem_nhds B.center_ambient)
  have hP : ContMDiff IE Iq ∞ B.projection := B.projection.contDiff.contMDiff
  have hL : ContMDiff Iq I ∞ L := L.contDiff.contMDiff
  apply contMDiffAt_iff_target.mpr
  refine ⟨hG.continuousAt,?_⟩
  change ContMDiffAt IR I ∞ (cyclicStratumComponentChart A p r ∘ G) t
  have hEq : (cyclicStratumComponentChart A p r ∘ G) =
      (fun s : ℝ ↦ L (B.projection (B.ambient (g s)))) := by
    funext s
    exact congrArg L (B.chart_formula ((G s : connectedComponent p):S z m))
  rw [hEq]
  exact hL.contMDiffAt.comp t (hP.contMDiffAt.comp t (hB.comp t (hg t)))

#print axioms actualBookProperOrderOrbit_same_stabilizer
#print axioms actualBookProperOrderOrbit_mem
#print axioms actualBookProperOrderOrbitSubtype_zero
#print axioms actualBookRealOrbitCurve_contMDiff
#print axioms actualBookProperOrderOrbitSubtype_continuous
#print axioms actualBookProperOrderOrbit_mem_component
#print axioms actualBookProperOrderComponentOrbitCurve_zero
#print axioms actualBookProperOrderComponentOrbitCurve_continuous
#print axioms actualBookProperOrderComponentOrbitCurve_contMDiff
end CannasHarness.Chapter28ActualBookProperOrderComponentOrbitCurve
