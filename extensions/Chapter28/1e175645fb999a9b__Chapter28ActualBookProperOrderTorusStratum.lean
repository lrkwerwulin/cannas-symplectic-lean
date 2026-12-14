import CannasHarness.Chapter28ActualBookCircleOrderDivisibility

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Function
namespace CannasHarness.Chapter28ActualBookProperOrderTorusStratum
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCircleFiniteIsotropy
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "S" => actualBookCircleProperOrderSet (M:=M)

/-- Every element of the original full torus leaves the entire fixing
subgroup in the restricted circle unchanged. The element need not
be in the image of that circle. -/
theorem actualBookAmbientTorus_preserves_restricted_stabilizer
    (z : Fin n → ℤ) (g : T) (x : M) :
    actualBookUnitPhaseStabilizer z (g • x) = actualBookUnitPhaseStabilizer z x := by
  ext a
  simp only [actualBookUnitPhaseStabilizer_mem_iff,actualBookCircleRestrictedAction]
  let b : T := actualBookUnitCircleAlong z a
  change b • (g • x) = g • x ↔ b • x = x
  rw [← mul_smul,mul_comm b g,mul_smul]
  exact (MulAction.injective g).eq_iff

/-- This is exact invariance of the original nonfixed order carrier,
not just preservation of the number on a locally selected window. -/
theorem actualBookAmbientTorus_properOrder_mem_iff
    (z : Fin n → ℤ) (m : ℕ) (g : T) (x : M) :
    g • x ∈ S z m ↔ x ∈ S z m := by
  change
    (¬ (∀ a : C, actualBookCircleRestrictedAction z (a,g • x) = g • x) ∧
      Nat.card (actualBookUnitPhaseStabilizer z (g • x)) = m) ↔
    (¬ (∀ a : C, actualBookCircleRestrictedAction z (a,x) = x) ∧
      Nat.card (actualBookUnitPhaseStabilizer z x) = m)
  rw [← actualBookUnitPhaseStabilizer_eq_top_iff z (g • x),
    ← actualBookUnitPhaseStabilizer_eq_top_iff z x,
    actualBookAmbientTorus_preserves_restricted_stabilizer]

/-- The actual ambient action with its range restricted to the same
literal order carrier. No new topology or action convention. -/
def actualBookProperOrderTorusOnStratum
    (z : Fin n → ℤ) (m : ℕ) (g : T) (x : S z m) : S z m :=
  ⟨g • (x:M),(actualBookAmbientTorus_properOrder_mem_iff z m g (x:M)).mpr x.property⟩

theorem actualBookProperOrderTorusOnStratum_one
    (z : Fin n → ℤ) (m : ℕ) (x : S z m) :
    actualBookProperOrderTorusOnStratum z m (1:T) x = x :=
  Subtype.ext (one_smul T (x:M))

theorem actualBookProperOrderTorusOnStratum_mul
    (z : Fin n → ℤ) (m : ℕ) (g k : T) (x : S z m) :
    actualBookProperOrderTorusOnStratum z m (g*k) x =
      actualBookProperOrderTorusOnStratum z m g (actualBookProperOrderTorusOnStratum z m k x) :=
  Subtype.ext (mul_smul g k (x:M))

@[implicit_reducible] def actualBookProperOrderStratumMulAction
    (z : Fin n → ℤ) (m : ℕ) : MulAction T (S z m) where
  smul := actualBookProperOrderTorusOnStratum z m
  one_smul := actualBookProperOrderTorusOnStratum_one z m
  mul_smul := actualBookProperOrderTorusOnStratum_mul z m

#print axioms actualBookAmbientTorus_preserves_restricted_stabilizer
#print axioms actualBookAmbientTorus_properOrder_mem_iff
#print axioms actualBookProperOrderTorusOnStratum_one
#print axioms actualBookProperOrderTorusOnStratum_mul
#print axioms actualBookProperOrderStratumMulAction
end CannasHarness.Chapter28ActualBookProperOrderTorusStratum
