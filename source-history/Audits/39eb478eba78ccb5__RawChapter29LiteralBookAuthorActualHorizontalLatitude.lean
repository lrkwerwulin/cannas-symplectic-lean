import CannasHarness.Chapter29LiteralBookAuthorActualHorizontalLatitudeLift

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookAuthorActualHorizontalLatitude
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching
open CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
open CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorActualHorizontalLatitudeLift

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawEveryOriginalPointHasActualHorizontalLift (w : bookAuthorNativeOpenBand) :
    ∃ g : ℝ → BookAuthorIntervalLevel, g 0 = w.val ∧ ContMDiff IR IZ ∞ g ∧
      (∀ t : ℝ, bookAuthorNativeProjection (g t) = bookSphereRealRotation t (bookAuthorNativeProjection w.val)) ∧
      ∀ t : ℝ, bookAuthorNativeConnection (g t) (mfderiv IR IZ g t (1 : ℝ)) = 0 :=
  bookAuthorActualHorizontalLatitudeLift w

theorem rawBothClocksReadSameOriginalPoint (w : bookAuthorNativeOpenBand) (b : Bool) (t : ℝ) :
    let e := bookAuthorNativePhaseHeightCollar b
    e.symm (bookAuthorLatitudeLiftAt w t) =
      (bookGeometricPhaseProduct (bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed b (e.symm w).2.2.val*t))
          (e.symm w).1,
        bookGeometricPhaseProduct (bookSpherePeriodPhase t) (e.symm w).2.1,(e.symm w).2.2) :=
  bookAuthorLatitudeLiftAt_clock_readout w b t

theorem rawActualClocksWithSignedPhysicalHeight (w : bookAuthorNativeOpenBand) (t : ℝ) :
    let h := bookSphereHeight (bookAuthorNativeProjection w.val)
    let N := bookAuthorNativePhaseHeightCollar false
    let S := bookAuthorNativePhaseHeightCollar true
    (N.symm (bookAuthorLatitudeLiftAt w t)).1.val = P ((h-1)/2*t) * (N.symm w).1.val ∧
    (S.symm (bookAuthorLatitudeLiftAt w t)).1.val = P ((1+h)/2*t) * (S.symm w).1.val := by
  intro h N S
  have hn := bookAuthorLatitudeLiftAt_clock_readout w false t
  have hs := bookAuthorLatitudeLiftAt_clock_readout w true t
  let phaseVal := fun q : BookAuthorPhaseHeightCollar => q.1.val
  have HN := congrArg phaseVal hn
  have HS := congrArg phaseVal hs
  change (N.symm (bookAuthorLatitudeLiftAt w t)).1.val =
    P (((N.symm w).2.2.val-1)/2*t) * (N.symm w).1.val at HN
  change (S.symm (bookAuthorLatitudeLiftAt w t)).1.val =
    P ((1+(S.symm w).2.2.val)/2*t) * (S.symm w).1.val at HS
  rw [bookAuthorNativePhaseHeightCollar_inverse_height false w] at HN
  rw [bookAuthorNativePhaseHeightCollar_inverse_height true w] at HS
  exact ⟨HN,HS⟩

theorem rawActualLiftNativeThetaZeroAllRealTimes (w : bookAuthorNativeOpenBand) (t : ℝ) :
    let s := fun r : ℝ => (bookAuthorLatitudeLiftAt w r).val
    bookAuthorNativeConnection (s t) (mfderiv IR IZ s t (1 : ℝ)) = 0 :=
  bookAuthorLatitudeLiftAt_horizontal w t

theorem rawOriginalClosedBaseAndNonclosedLift (w : bookAuthorNativeOpenBand) :
    bookAuthorNativeProjection (bookAuthorLatitudeLiftAt w 1).val = bookAuthorNativeProjection w.val ∧
      (bookAuthorLatitudeLiftAt w 1).val ≠ (bookAuthorLatitudeLiftAt w 0).val := by
  rw [bookAuthorLatitudeLiftAt_start]
  exact ⟨bookAuthorLatitudeLiftAt_projects_closed w,bookAuthorLatitudeLiftAt_has_nontrivial_phase w⟩

theorem rawBothSignedEndpointMultipliers (w : bookAuthorNativeOpenBand) :
    let h := bookSphereHeight (bookAuthorNativeProjection w.val)
    (bookAuthorLatitudeLiftAt w 1).val =
      bookAuthorNativeDiagonalAct (bookSpherePeriodPhase ((h-1)/2)) w.val ∧
    (bookAuthorLatitudeLiftAt w 1).val =
      bookAuthorNativeDiagonalAct (bookSpherePeriodPhase ((1+h)/2)) w.val :=
  ⟨bookAuthorLatitudeLiftAt_endpoint_each_clock w false,bookAuthorLatitudeLiftAt_endpoint_each_clock w true⟩

theorem rawTrueGeometricPeriodOneShiftMatches (h : ℝ) :
    bookSpherePeriodPhase ((h-1)/2) = bookSpherePeriodPhase ((1+h)/2) :=
  bookAuthorLatitudeEndpointPhases_agree h

theorem rawActualEquatorHorizontalAntipode (w : bookAuthorNativeOpenBand)
    (hw : bookSphereHeight (bookAuthorNativeProjection w.val) = 0) :
    (bookAuthorLatitudeLiftAt w 1).val.val = -w.val.val ∧
      bookAuthorNativeProjection (bookAuthorLatitudeLiftAt w 1).val = bookAuthorNativeProjection w.val :=
  ⟨bookAuthorLatitudeLiftAt_equator_antipodal w hw,bookAuthorLatitudeLiftAt_projects_closed w⟩

#print axioms rawEveryOriginalPointHasActualHorizontalLift
#print axioms rawBothClocksReadSameOriginalPoint
#print axioms rawActualClocksWithSignedPhysicalHeight
#print axioms rawActualLiftNativeThetaZeroAllRealTimes
#print axioms rawOriginalClosedBaseAndNonclosedLift
#print axioms rawBothSignedEndpointMultipliers
#print axioms rawTrueGeometricPeriodOneShiftMatches
#print axioms rawActualEquatorHorizontalAntipode
end CannasHarness.RawChapter29LiteralBookAuthorActualHorizontalLatitude
