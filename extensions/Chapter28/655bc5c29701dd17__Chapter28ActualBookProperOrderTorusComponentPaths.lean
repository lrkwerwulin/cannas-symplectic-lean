import CannasHarness.Chapter28ActualBookProperOrderTorusStratum
import CannasHarness.Chapter28ActualBookUnitNativePeriodJet
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold unitInterval
open scoped ContDiff Manifold Pointwise
namespace CannasHarness.Chapter28ActualBookProperOrderTorusComponentPaths
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitNativePeriodJet
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderTorusStratum

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,D)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- This genuine interval track uses a real representative of the
specified original phase. There is no globally continuous choice
of representatives in this formula. -/
def actualBookProperOrderTorusTrack
    (z : Fin n → ℤ) (m : ℕ) (g : T) (x : S z m) (t : ℝ) : S z m :=
  actualBookProperOrderTorusOnStratum z m
    (actualBookUnitTimeParameter n (t • actualBookUnitRealLift g)) x

theorem actualBookProperOrderTorusTrack_zero
    (z : Fin n → ℤ) (m : ℕ) (g : T) (x : S z m) :
    actualBookProperOrderTorusTrack z m g x 0 = x := by
  have h0 : actualBookUnitTimeParameter n (0:D) = (1:T) :=
    (actualBookUnitTimeParameter_eq_one_iff n _).mpr ⟨0,(actualBookIntegralLieEmbedding n).map_zero⟩
  rw [actualBookProperOrderTorusTrack,zero_smul,h0,actualBookProperOrderTorusOnStratum_one]

theorem actualBookProperOrderTorusTrack_one
    (z : Fin n → ℤ) (m : ℕ) (g : T) (x : S z m) :
    actualBookProperOrderTorusTrack z m g x 1 = actualBookProperOrderTorusOnStratum z m g x := by
  rw [actualBookProperOrderTorusTrack,one_smul,actualBookUnitRealLift_rep]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

theorem actualBookProperOrderTorusOnStratum_continuous
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    Continuous (fun gp : T × S z m => actualBookProperOrderTorusOnStratum z m gp.1 gp.2) := by
  have hC : Continuous (fun gp : T × S z m => (gp.1,(gp.2:M))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact (hAct.continuous.comp hC).subtype_mk
    (fun gp => (actualBookProperOrderTorusOnStratum z m gp.1 gp.2).property)

theorem actualBookProperOrderTorusTrack_physical_contMDiff
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (x : S z m) :
    ContMDiff IR IE ∞ (fun t : ℝ => (actualBookProperOrderTorusTrack z m g x t : M)) := by
  let v : D := actualBookUnitRealLift g
  have hD : ContMDiff IR IT ∞ (fun t : ℝ => t • v) :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).contMDiff
  have hT : ContMDiff IR IT ∞ (fun t : ℝ => actualBookUnitTimeParameter n (t • v)) :=
    (actualBookUnitTimeParameter_contMDiff (n:=n)).comp hD
  exact hAct.comp (hT.prodMk contMDiff_const)

theorem actualBookProperOrderTorusTrack_continuous
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (x : S z m) : Continuous (actualBookProperOrderTorusTrack z m g x) :=
  (actualBookProperOrderTorusTrack_physical_contMDiff z m hAct g x).continuous.subtype_mk
    (fun t => (actualBookProperOrderTorusTrack z m g x t).property)

/-- A genuine continuous path in the same proper-order subtype
joins any point to its translate by any original ambient phase. -/
def actualBookProperOrderTorusPath
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (x : S z m) :
    Path x (actualBookProperOrderTorusOnStratum z m g x) where
  toFun t := actualBookProperOrderTorusTrack z m g x (t:ℝ)
  continuous_toFun := (actualBookProperOrderTorusTrack_continuous z m hAct g x).comp continuous_subtype_val
  source' := actualBookProperOrderTorusTrack_zero z m g x
  target' := actualBookProperOrderTorusTrack_one z m g x

theorem actualBookProperOrderTorus_mem_component
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (p : S z m) {x : S z m} (hx : x ∈ connectedComponent p) :
    actualBookProperOrderTorusOnStratum z m g x ∈ connectedComponent p := by
  have hP : actualBookProperOrderTorusOnStratum z m g x ∈ pathComponent x :=
    ⟨actualBookProperOrderTorusPath z m hAct g x⟩
  exact (connectedComponent_eq hx).symm.subset (pathComponent_subset_component x hP)

/-- The literal connected component is preserved with equality, not
just sent into itself. Surjectivity on that specific component uses
the actual inverse torus phase on the same inherited carrier. -/
theorem actualBookProperOrderTorus_image_component
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (g : T) (p : S z m) :
    letI : MulAction T (S z m) := actualBookProperOrderStratumMulAction (M:=M) z m
    g • connectedComponent p = connectedComponent p := by
  change actualBookProperOrderTorusOnStratum z m g '' connectedComponent p = connectedComponent p
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact actualBookProperOrderTorus_mem_component z m hAct g p hx
  · intro y hy
    refine ⟨actualBookProperOrderTorusOnStratum z m g⁻¹ y,
      actualBookProperOrderTorus_mem_component z m hAct g⁻¹ p hy,?_⟩
    rw [← actualBookProperOrderTorusOnStratum_mul,mul_inv_cancel,actualBookProperOrderTorusOnStratum_one]

#print axioms actualBookProperOrderTorusTrack_zero
#print axioms actualBookProperOrderTorusTrack_one
#print axioms actualBookProperOrderTorusOnStratum_continuous
#print axioms actualBookProperOrderTorusTrack_physical_contMDiff
#print axioms actualBookProperOrderTorusTrack_continuous
#print axioms actualBookProperOrderTorusPath
#print axioms actualBookProperOrderTorus_mem_component
#print axioms actualBookProperOrderTorus_image_component
end CannasHarness.Chapter28ActualBookProperOrderTorusComponentPaths
