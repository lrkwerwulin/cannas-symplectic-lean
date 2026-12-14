import CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
import Mathlib.Algebra.BigOperators.Pi

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Function BigOperators
namespace CannasHarness.Chapter28ActualBookUnitTorusCoordinateClocks
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion

variable {n : ℕ}
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "A" => (Fin n → AddCircle (1 : ℝ))

/-- The actual clock of the positive integer unit direction in the
specified original period-one coordinate. -/
def actualBookCoordinatePhase (i : Fin n) (t : ℝ) : T :=
  actualBookUnitCircleAlong (Pi.single i (1 : ℤ)) (actualBookUnitCircleClock t)

/-- Time one is the original ambient identity for every integer
cocharacter, including the coordinate clocks. -/
theorem actualBookIntegralClock_phase_one (z : Fin n → ℤ) :
    actualBookUnitCircleAlong z (actualBookUnitCircleClock 1) = (1 : T) := by
  rw [actualBookUnitCircleClock,actualBookUnitCircleAlong_literal_phase,one_smul]
  exact (actualBookUnitTimeParameter_eq_one_iff n _).mpr ⟨z,rfl⟩

theorem actualBookCoordinatePhase_timeParameter (i : Fin n) (t : ℝ) :
    actualBookCoordinatePhase i t = actualBookUnitTimeParameter n (Pi.single i t) := by
  rw [actualBookCoordinatePhase,actualBookUnitCircleClock,actualBookUnitCircleAlong_literal_phase]
  apply congrArg (actualBookUnitTimeParameter n)
  funext j
  by_cases h : j = i
  · subst j
    simp [actualBookIntegralLieEmbedding_apply]
  · simp only [Pi.smul_apply,actualBookIntegralLieEmbedding_apply,Pi.single_eq_of_ne h,Int.cast_zero,smul_zero]

private def bookUnitAdditivePeriod : D →+ A where
  toFun v := fun i => (v i : AddCircle (1 : ℝ))
  map_zero' := funext fun _ => AddCircle.coe_zero (1:ℝ)
  map_add' v w := funext fun i => AddCircle.coe_add (1:ℝ) (v i) (w i)

/-- Finite coordinate clocks give exactly the original parameter,
not a new finite-cover time normalization. -/
theorem actualBookUnitTimeParameter_eq_coordinateProduct (v : D) :
    actualBookUnitTimeParameter n v = ∏ i : Fin n, actualBookCoordinatePhase i (v i) := by
  simp only [actualBookCoordinatePhase_timeParameter]
  change Multiplicative.ofAdd (bookUnitAdditivePeriod v) =
    ∏ i : Fin n, Multiplicative.ofAdd (bookUnitAdditivePeriod (Pi.single i (v i)))
  rw [← ofAdd_sum, ← map_sum, LinearMap.sum_single_apply]

/-- Every element of the same original native torus is literally a
product of those clocks at real times. No continuous angle choice
is asserted. -/
theorem actualBookUnitTorus_eq_coordinateProduct (g : T) :
    ∃ v : D, g = ∏ i : Fin n, actualBookCoordinatePhase i (v i) :=
  ⟨actualBookUnitRealLift g,(actualBookUnitRealLift_rep g).symm.trans
    (actualBookUnitTimeParameter_eq_coordinateProduct _)⟩

#print axioms actualBookIntegralClock_phase_one
#print axioms actualBookCoordinatePhase_timeParameter
#print axioms actualBookUnitTimeParameter_eq_coordinateProduct
#print axioms actualBookUnitTorus_eq_coordinateProduct
end CannasHarness.Chapter28ActualBookUnitTorusCoordinateClocks
