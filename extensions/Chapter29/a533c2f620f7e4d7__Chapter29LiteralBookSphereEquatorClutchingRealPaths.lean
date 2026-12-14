import CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
import Mathlib.Topology.UnitInterval

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Topology
open scoped ContDiff unitInterval
namespace CannasHarness.Chapter29LiteralBookSphereEquatorClutchingRealPaths
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching

private theorem bookGeometricClock_continuous : Continuous bookSpherePeriodPhase :=
  (bookSpherePoleCharacter_contDiff false).continuous.subtype_mk _

/-- This loop is in the true physical phase circle: the input to the
coefficient is the actual height-zero spherical equator point. -/
def bookAuthorEquatorClutchingLoop (b : Bool) (t : I) : BookUnitPhase :=
  bookAuthorSphereClutchingCoefficient b
    (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val))

def bookAuthorEquatorCanonicalRealLift (b : Bool) (t : I) : ℝ :=
  if b then -t.val else t.val

def BookAuthorEquatorContinuousRealLift (b : Bool) (l : I → ℝ) : Prop :=
  Continuous l ∧ ∀ t, bookSpherePeriodPhase (l t) = bookAuthorEquatorClutchingLoop b t

theorem bookAuthorEquatorCanonicalRealLift_continuous (b : Bool) :
    Continuous (bookAuthorEquatorCanonicalRealLift b) := by
  cases b
  · exact continuous_subtype_val
  · exact continuous_subtype_val.neg

theorem bookAuthorEquatorCanonicalRealLift_zero (b : Bool) :
    bookAuthorEquatorCanonicalRealLift b 0 = 0 := by
  cases b
  · rfl
  · exact neg_zero

theorem bookAuthorEquatorCanonicalRealLift_one (b : Bool) :
    bookAuthorEquatorCanonicalRealLift b 1 = (if b then -1 else 1 : ℝ) := by
  cases b <;> rfl

theorem bookAuthorEquatorCanonicalRealLift_projects (b : Bool) (t : I) :
    bookSpherePeriodPhase (bookAuthorEquatorCanonicalRealLift b t) =
      bookAuthorEquatorClutchingLoop b t := by
  cases b
  · exact (bookAuthorSphereEquator_forward_clock t.val).symm
  · exact (bookAuthorSphereEquator_reverse_clock t.val).symm

theorem bookAuthorEquatorCanonicalRealLift_is_lift (b : Bool) :
    BookAuthorEquatorContinuousRealLift b (bookAuthorEquatorCanonicalRealLift b) :=
  ⟨bookAuthorEquatorCanonicalRealLift_continuous b,bookAuthorEquatorCanonicalRealLift_projects b⟩

theorem bookAuthorEquatorClutchingLoop_continuous (b : Bool) :
    Continuous (bookAuthorEquatorClutchingLoop b) :=
  (bookGeometricClock_continuous.comp (bookAuthorEquatorCanonicalRealLift_continuous b)).congr
    (bookAuthorEquatorCanonicalRealLift_projects b)

theorem bookAuthorEquatorPhaseParameter_continuous :
    Continuous (fun t : I => bookSpherePeriodPhase t.val) :=
  bookGeometricClock_continuous.comp continuous_subtype_val

theorem bookAuthorEquatorPhaseParameter_closed :
    bookSpherePeriodPhase ((0 : I) : ℝ) = bookSpherePeriodPhase ((1 : I) : ℝ) := by
  apply Subtype.ext
  change P 0 = P 1
  exact (phaseClock_eq_iff_int 0 1).mpr ⟨-1,by norm_num⟩

theorem bookAuthorEquatorClutchingLoop_closed (b : Bool) :
    bookAuthorEquatorClutchingLoop b 0 = bookAuthorEquatorClutchingLoop b 1 :=
  congrArg (fun u : BookUnitPhase =>
    bookAuthorSphereClutchingCoefficient b (bookAuthorSphereEquatorOverOverlap u))
    bookAuthorEquatorPhaseParameter_closed

#print axioms bookAuthorEquatorClutchingLoop
#print axioms bookAuthorEquatorCanonicalRealLift_continuous
#print axioms bookAuthorEquatorCanonicalRealLift_zero
#print axioms bookAuthorEquatorCanonicalRealLift_one
#print axioms bookAuthorEquatorCanonicalRealLift_projects
#print axioms bookAuthorEquatorCanonicalRealLift_is_lift
#print axioms bookAuthorEquatorClutchingLoop_continuous
#print axioms bookAuthorEquatorPhaseParameter_continuous
#print axioms bookAuthorEquatorPhaseParameter_closed
#print axioms bookAuthorEquatorClutchingLoop_closed
end CannasHarness.Chapter29LiteralBookSphereEquatorClutchingRealPaths
