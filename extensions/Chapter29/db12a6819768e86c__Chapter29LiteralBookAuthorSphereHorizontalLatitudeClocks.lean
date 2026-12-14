import CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching
import CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

def bookLatitudePhaseShift (t : ℝ) (u : BookUnitPhase) : BookUnitPhase :=
  bookGeometricPhaseProduct (bookSpherePeriodPhase t) u

theorem bookLatitudePhaseShift_zero (u : BookUnitPhase) : bookLatitudePhaseShift 0 u = u := by
  apply Subtype.ext
  change bookSpherePoleCharacter false 0 * u.val = u.val
  rw [bookSpherePoleCharacter_zero,one_mul]

theorem bookLatitudePhaseShift_one (u : BookUnitPhase) : bookLatitudePhaseShift 1 u = u := by
  apply Subtype.ext
  change bookSpherePoleCharacter false 1 * u.val = u.val
  rw [bookSphereNorthCharacter_one,one_mul]

theorem bookLatitudePhaseShift_product (s t : ℝ) (u v : BookUnitPhase) :
    bookGeometricPhaseProduct (bookLatitudePhaseShift s u) (bookLatitudePhaseShift t v) =
      bookLatitudePhaseShift (s+t) (bookGeometricPhaseProduct u v) := by
  apply Subtype.ext
  change (P s * u.val) * (P t * v.val) = P (s+t) * (u.val*v.val)
  rw [phaseClock_add]
  ring

/-- Signed pivot-phase speeds with respect to one revolution of the
same positive physical latitude clock. -/
def bookAuthorLatitudePivotSpeed (b : Bool) (h : ℝ) : ℝ :=
  if b then (1+h)/2 else (h-1)/2

theorem bookAuthorLatitudePivotSpeed_south_north (h : ℝ) :
    bookAuthorLatitudePivotSpeed false h + 1 = bookAuthorLatitudePivotSpeed true h := by
  unfold bookAuthorLatitudePivotSpeed
  simp only [Bool.false_eq_true,if_false,if_true]
  ring

def bookAuthorLatitudeClockInput (b : Bool) (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    BookAuthorPhaseHeightCollar :=
  (bookLatitudePhaseShift (bookAuthorLatitudePivotSpeed b q.2.2.val*t) q.1,
    bookLatitudePhaseShift t q.2.1,q.2.2)

theorem bookAuthorLatitudeClockInput_zero (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorLatitudeClockInput b q 0 = q := by
  cases q with
  | mk v x =>
    cases x with
    | mk u h =>
      simp only [bookAuthorLatitudeClockInput,mul_zero,bookLatitudePhaseShift_zero]

/-- Evaluate the known physical two-chart transition on the moving
clocks. The extra positive latitude unit of angular speed is exact. -/
theorem bookAuthorLatitudeClockInput_true_change (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    bookAuthorNativeCollarChange false (bookAuthorLatitudeClockInput false q t) =
      bookAuthorLatitudeClockInput true (bookAuthorNativeCollarChange false q) t := by
  refine Prod.ext ?_ rfl
  change bookGeometricPhaseProduct (bookLatitudePhaseShift (bookAuthorLatitudePivotSpeed false q.2.2.val*t) q.1)
      (bookLatitudePhaseShift t q.2.1) =
    bookLatitudePhaseShift (bookAuthorLatitudePivotSpeed true q.2.2.val*t)
      (bookGeometricPhaseProduct q.1 q.2.1)
  rw [bookLatitudePhaseShift_product,
    show bookAuthorLatitudePivotSpeed false q.2.2.val*t + t =
        bookAuthorLatitudePivotSpeed true q.2.2.val*t from by
      rw [← bookAuthorLatitudePivotSpeed_south_north,add_mul,one_mul]]

theorem bookAuthorLatitudeClockInput_same_original (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    bookAuthorNativePhaseHeightCollar false (bookAuthorLatitudeClockInput false q t) =
      bookAuthorNativePhaseHeightCollar true
        (bookAuthorLatitudeClockInput true (bookAuthorNativeCollarChange false q) t) := by
  rw [← bookAuthorLatitudeClockInput_true_change]
  exact (bookAuthorNativeCollarChange_same_original false (bookAuthorLatitudeClockInput false q t)).symm

/-- The literal path on the already constructed physical S²: it is
the original residual real rotation, not a new parametrized circle. -/
theorem bookAuthorLatitudeClockInput_actual_projection (b : Bool) (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    bookAuthorNativeProjection (bookAuthorNativePhaseHeightCollar b (bookAuthorLatitudeClockInput b q t)).val =
      bookSphereRealRotation t (bookAuthorNativeProjection (bookAuthorNativePhaseHeightCollar b q).val) := by
  rw [bookAuthorNativePhaseHeightCollar_projection,bookAuthorNativePhaseHeightCollar_projection]
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereRealRotation_horizontal,bookOpenBandLatitude_identifies_lift,bookOpenBandLatitude_identifies_lift,
      bookCylinderLatitude_horizontal,bookCylinderLatitude_horizontal]
    let r := bookLatitudeRadius (interiorToBookHeight q.2.2.val q.2.2.property)
    change (r : ℂ) * (P t * q.2.1.val) = P t * ((r : ℂ)*q.2.1.val)
    ring
  · rw [bookSphereRealRotation_height,bookOpenBandLatitude_height,bookOpenBandLatitude_height]
    rfl

#print axioms bookLatitudePhaseShift_zero
#print axioms bookLatitudePhaseShift_one
#print axioms bookLatitudePhaseShift_product
#print axioms bookAuthorLatitudePivotSpeed_south_north
#print axioms bookAuthorLatitudeClockInput_zero
#print axioms bookAuthorLatitudeClockInput_true_change
#print axioms bookAuthorLatitudeClockInput_same_original
#print axioms bookAuthorLatitudeClockInput_actual_projection
end CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
