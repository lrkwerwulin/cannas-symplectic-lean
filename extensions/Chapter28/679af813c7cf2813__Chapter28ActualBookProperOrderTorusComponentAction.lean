import CannasHarness.Chapter28ActualBookProperOrderTorusComponentPaths

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookProperOrderTorusStratum
open CannasHarness.Chapter28ActualBookProperOrderTorusComponentPaths

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "S" => actualBookCircleProperOrderSet (M:=M)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n

/-- The original full torus action with its range restricted to the
original selected connected component of the actual order layer. -/
def actualBookProperOrderTorusOnComponent
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (g : T) (x : connectedComponent p) : connectedComponent p :=
  ⟨actualBookProperOrderTorusOnStratum z m g x.val,
    actualBookProperOrderTorus_mem_component z m hAct g p x.property⟩

theorem actualBookProperOrderTorusOnComponent_one
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (x : connectedComponent p) :
    actualBookProperOrderTorusOnComponent z m hAct p (1:T) x = x :=
  Subtype.ext (actualBookProperOrderTorusOnStratum_one z m x.val)

theorem actualBookProperOrderTorusOnComponent_mul
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (g k : T) (x : connectedComponent p) :
    actualBookProperOrderTorusOnComponent z m hAct p (g*k) x =
      actualBookProperOrderTorusOnComponent z m hAct p g
        (actualBookProperOrderTorusOnComponent z m hAct p k x) :=
  Subtype.ext (actualBookProperOrderTorusOnStratum_mul z m g k x.val)

@[implicit_reducible] def actualBookProperOrderComponentTorusMulAction
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) : MulAction T (connectedComponent p) where
  smul := actualBookProperOrderTorusOnComponent z m hAct p
  one_smul := actualBookProperOrderTorusOnComponent_one z m hAct p
  mul_smul := actualBookProperOrderTorusOnComponent_mul z m hAct p

theorem actualBookProperOrderTorusOnComponent_continuous
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) :
    Continuous (fun gp : T × connectedComponent p =>
      actualBookProperOrderTorusOnComponent z m hAct p gp.1 gp.2) := by
  have hC : Continuous (fun gp : T × connectedComponent p => (gp.1,(gp.2:S z m))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  exact ((actualBookProperOrderTorusOnStratum_continuous z m hAct).comp hC).subtype_mk
    (fun gp => (actualBookProperOrderTorusOnComponent z m hAct p gp.1 gp.2).property)

/-- The induced fixed-phase map is a homeomorphism of the same
component with its inherited topology; the inverse is not chosen. -/
def actualBookProperOrderComponentTorusHomeomorph
    (z : Fin n → ℤ) (m : ℕ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2))
    (p : S z m) (g : T) : connectedComponent p ≃ₜ connectedComponent p where
  toFun := actualBookProperOrderTorusOnComponent z m hAct p g
  invFun := actualBookProperOrderTorusOnComponent z m hAct p g⁻¹
  left_inv := fun x => by
    rw [← actualBookProperOrderTorusOnComponent_mul,inv_mul_cancel,actualBookProperOrderTorusOnComponent_one]
  right_inv := fun x => by
    rw [← actualBookProperOrderTorusOnComponent_mul,mul_inv_cancel,actualBookProperOrderTorusOnComponent_one]
  continuous_toFun := (actualBookProperOrderTorusOnComponent_continuous z m hAct p).comp
    (continuous_const.prodMk continuous_id)
  continuous_invFun := (actualBookProperOrderTorusOnComponent_continuous z m hAct p).comp
    (continuous_const.prodMk continuous_id)

#print axioms actualBookProperOrderComponentTorusMulAction
#print axioms actualBookProperOrderTorusOnComponent_continuous
#print axioms actualBookProperOrderComponentTorusHomeomorph
end CannasHarness.Chapter28ActualBookProperOrderTorusComponentAction
