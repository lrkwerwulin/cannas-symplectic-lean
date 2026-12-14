import CannasHarness.Chapter29LiteralBookSphereEquatorClutchingLiftEndpoints

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function Topology
open scoped unitInterval
namespace CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookSphereEquatorClutchingRealPaths
open CannasHarness.Chapter29LiteralBookSphereEquatorClutchingLiftEndpoints

def bookAuthorPhysicalEquatorIncl (p : BookPhysicalLatitude 0) : bookAuthorSphereChartOverlap :=
  ⟨p.val,(bookAuthorSphereChartOverlap_height_iff _).mpr (by rw [p.property]; norm_num)⟩

theorem bookAuthorPhysicalEquatorIncl_on_parameter (u : BookUnitPhase) :
    bookAuthorPhysicalEquatorIncl (bookPhysicalLatitudeMap bookAuthorEquator_zero_mem u) =
      bookAuthorSphereEquatorOverOverlap u :=
  Subtype.ext rfl

theorem bookAuthorPhysicalEquatorIncl_continuous : Continuous bookAuthorPhysicalEquatorIncl :=
  continuous_subtype_val.subtype_mk _

/-- On the literal physical height-zero subtype, the specified
clutching coefficient has no single continuous real phase angle.
This does not assert bundle nontriviality. -/
theorem bookAuthorEquatorClutching_no_continuousRealAngle (b : Bool) (l : BookPhysicalLatitude 0 → ℝ)
    (hl : Continuous l)
    (hh : ∀ p, bookSpherePeriodPhase (l p) =
      bookAuthorSphereClutchingCoefficient b (bookAuthorPhysicalEquatorIncl p)) :
    False := by
  let L := fun t : I => l (bookPhysicalLatitudeMap bookAuthorEquator_zero_mem (bookSpherePeriodPhase t.val))
  have hL : BookAuthorEquatorContinuousRealLift b L := by
    constructor
    · exact hl.comp
        ((bookPhysicalLatitudeHomeomorph bookAuthorEquator_zero_mem).continuous.comp
          bookAuthorEquatorPhaseParameter_continuous)
    · intro t
      have h := hh (bookPhysicalLatitudeMap bookAuthorEquator_zero_mem (bookSpherePeriodPhase t.val))
      rw [bookAuthorPhysicalEquatorIncl_on_parameter] at h
      exact h
  have he : L 0 = L 1 :=
    congrArg (fun u : BookUnitPhase => l (bookPhysicalLatitudeMap bookAuthorEquator_zero_mem u))
      bookAuthorEquatorPhaseParameter_closed
  have hd := bookAuthorEquatorClutchingLift_endpoint_displacement b L hL
  rw [← he,sub_self] at hd
  cases b <;> norm_num at hd

theorem bookAuthorEquatorClutching_not_exists_continuousRealAngle (b : Bool) :
    ¬ ∃ l : BookPhysicalLatitude 0 → ℝ, Continuous l ∧
      ∀ p, bookSpherePeriodPhase (l p) =
        bookAuthorSphereClutchingCoefficient b (bookAuthorPhysicalEquatorIncl p) := by
  rintro ⟨l,h1,h2⟩
  exact bookAuthorEquatorClutching_no_continuousRealAngle b l h1 h2

#print axioms bookAuthorPhysicalEquatorIncl_on_parameter
#print axioms bookAuthorPhysicalEquatorIncl_continuous
#print axioms bookAuthorEquatorClutching_no_continuousRealAngle
#print axioms bookAuthorEquatorClutching_not_exists_continuousRealAngle
end CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle
