import CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped unitInterval
namespace RawChapter29LiteralBookSphereEquatorClutchingLift
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookSphereEquatorClutchingRealPaths
open CannasHarness.Chapter29LiteralBookSphereEquatorClutchingLiftEndpoints
open CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle

theorem actual_coefficient_paths_close (b : Bool) :
    Continuous (fun t : I => bookAuthorSphereClutchingCoefficient b
      (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val))) ∧
    bookAuthorSphereClutchingCoefficient b
      (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase ((0 : I) : ℝ))) =
    bookAuthorSphereClutchingCoefficient b
      (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase ((1 : I) : ℝ))) :=
  ⟨bookAuthorEquatorClutchingLoop_continuous b,bookAuthorEquatorClutchingLoop_closed b⟩

theorem actual_normalized_clocks (t : I) :
    bookSpherePeriodPhase t.val =
      bookAuthorSphereClutchingCoefficient false
        (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val)) ∧
    bookSpherePeriodPhase (-t.val) =
      bookAuthorSphereClutchingCoefficient true
        (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val)) :=
  ⟨bookAuthorEquatorCanonicalRealLift_projects false t,bookAuthorEquatorCanonicalRealLift_projects true t⟩

theorem actual_any_forward_lift_endpoints (l : I → ℝ) (hc : Continuous l)
    (h : ∀ t : I, bookSpherePeriodPhase (l t) =
      bookAuthorSphereClutchingCoefficient false
        (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val))) :
    l 1 - l 0 = 1 :=
  bookAuthorEquatorClutchingLift_endpoint_displacement false l ⟨hc,h⟩

theorem actual_any_reverse_lift_endpoints (l : I → ℝ) (hc : Continuous l)
    (h : ∀ t : I, bookSpherePeriodPhase (l t) =
      bookAuthorSphereClutchingCoefficient true
        (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val))) :
    l 1 - l 0 = -1 :=
  bookAuthorEquatorClutchingLift_endpoint_displacement true l ⟨hc,h⟩

theorem actual_lift_integer_shift (b : Bool) (l : I → ℝ) (hc : Continuous l)
    (h : ∀ t : I, bookSpherePeriodPhase (l t) =
      bookAuthorSphereClutchingCoefficient b
        (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val))) :
    ∃ n : ℤ, ∀ t : I, l t = (if b then -t.val else t.val) + (n : ℝ) :=
  bookAuthorEquatorClutchingLift_constantShift b l ⟨hc,h⟩

theorem actual_one_normalized_lift (b : Bool) :
    ∃! l : I → ℝ, (Continuous l ∧ ∀ t : I, bookSpherePeriodPhase (l t) =
      bookAuthorSphereClutchingCoefficient b
        (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t.val))) ∧ l 0 = 0 :=
  bookAuthorEquatorClutchingLift_existsUnique_normalized b

theorem actual_forward_no_real_angle :
    ¬ ∃ l : BookPhysicalLatitude 0 → ℝ, Continuous l ∧
      ∀ p, bookSpherePeriodPhase (l p) =
        bookAuthorSphereClutchingCoefficient false (bookAuthorPhysicalEquatorIncl p) :=
  bookAuthorEquatorClutching_not_exists_continuousRealAngle false

theorem actual_reverse_no_real_angle :
    ¬ ∃ l : BookPhysicalLatitude 0 → ℝ, Continuous l ∧
      ∀ p, bookSpherePeriodPhase (l p) =
        bookAuthorSphereClutchingCoefficient true (bookAuthorPhysicalEquatorIncl p) :=
  bookAuthorEquatorClutching_not_exists_continuousRealAngle true

#print axioms actual_coefficient_paths_close
#print axioms actual_normalized_clocks
#print axioms actual_any_forward_lift_endpoints
#print axioms actual_any_reverse_lift_endpoints
#print axioms actual_lift_integer_shift
#print axioms actual_one_normalized_lift
#print axioms actual_forward_no_real_angle
#print axioms actual_reverse_no_real_angle
end RawChapter29LiteralBookSphereEquatorClutchingLift
