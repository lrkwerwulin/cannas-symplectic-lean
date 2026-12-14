import CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
open CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem bookAuthorLatitudeClockInput_one (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorLatitudeClockInput b q 1 =
      (bookGeometricPhaseProduct (bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed b q.2.2.val)) q.1,q.2) := by
  cases q with
  | mk v x =>
    cases x with
    | mk u h =>
      simp only [bookAuthorLatitudeClockInput,mul_one,bookLatitudePhaseShift_one]
      rfl

theorem bookAuthorLatitudeLiftAt_endpoint_each_clock (w : bookAuthorNativeOpenBand) (b : Bool) :
    (bookAuthorLatitudeLiftAt w 1).val =
      bookAuthorNativeDiagonalAct
        (bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed b (bookSphereHeight (bookAuthorNativeProjection w.val))))
        w.val := by
  let E := bookAuthorNativePhaseHeightCollar b
  let q := E.symm w
  have hh : q.2.2.val = bookSphereHeight (bookAuthorNativeProjection w.val) :=
    bookAuthorNativePhaseHeightCollar_inverse_height b w
  have h := bookAuthorNativePhaseHeightCollar_diagonalPeriod b (bookAuthorLatitudePivotSpeed b q.2.2.val) q
  rw [← bookAuthorNativeDiagonalAct_period] at h
  rw [bookAuthorLatitudeLiftAt_both_charts w b 1,bookAuthorLatitudeClockInput_one]
  calc
    _ = bookAuthorNativeDiagonalAct (bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed b q.2.2.val)) (E q).val := h
    _ = _ := by rw [E.apply_symm_apply w,hh]

theorem bookAuthorLatitudeEndpointPhases_agree (h : ℝ) :
    bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed false h) =
      bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed true h) := by
  apply Subtype.ext
  change P (bookAuthorLatitudePivotSpeed false h) = P (bookAuthorLatitudePivotSpeed true h)
  rw [← bookAuthorLatitudePivotSpeed_south_north,phaseClock_add]
  change P (bookAuthorLatitudePivotSpeed false h) =
    P (bookAuthorLatitudePivotSpeed false h) * bookSpherePoleCharacter false 1
  rw [bookSphereNorthCharacter_one,mul_one]

theorem bookAuthorLatitudeLiftAt_projects_closed (w : bookAuthorNativeOpenBand) :
    bookAuthorNativeProjection (bookAuthorLatitudeLiftAt w 1).val = bookAuthorNativeProjection w.val := by
  rw [bookAuthorLatitudeLiftAt_actual_rotation,bookSphereRealRotation_one]

theorem bookAuthorLatitudeEndpointPhase_nontrivial (h : ℝ) (hh : h ∈ Ioo (-1 : ℝ) 1) :
    bookSpherePeriodPhase (bookAuthorLatitudePivotSpeed false h) ≠ bookSpherePeriodPhase 0 := by
  intro he
  have hp := congrArg Subtype.val he
  obtain ⟨n,hn⟩ := (phaseClock_eq_iff_int _ _).mp hp
  change (h-1)/2 = 0 + (n : ℝ) at hn
  have H₁ : (-1 : ℝ) < (n : ℝ) := by linarith [hh.1]
  have H₂ : (n : ℝ) < 0 := by linarith [hh.2]
  have H₁' : (-1 : ℤ) < n := by exact_mod_cast H₁
  have H₂' : n < 0 := by exact_mod_cast H₂
  omega

theorem bookAuthorLatitudeLiftAt_has_nontrivial_phase (w : bookAuthorNativeOpenBand) :
    (bookAuthorLatitudeLiftAt w 1).val ≠ w.val := by
  intro he
  let h := bookSphereHeight (bookAuthorNativeProjection w.val)
  have hh : h ∈ Ioo (-1 : ℝ) 1 := (bookAuthorNativeOpenBand_height_iff w.val).mp w.property
  have hp := (bookAuthorLatitudeLiftAt_endpoint_each_clock w false).symm.trans
    (he.trans (bookAuthorNativeDiagonalAct_one w.val).symm)
  exact bookAuthorLatitudeEndpointPhase_nontrivial h hh
    (bookAuthorNativeDiagonalAct_injective_orbit w.val hp)

/-- At the actual equator the common endpoint phase is minus one.
This is a pointwise endpoint calculation, not an integral invariant. -/
theorem bookAuthorLatitudeLiftAt_equator_antipodal (w : bookAuthorNativeOpenBand)
    (hw : bookSphereHeight (bookAuthorNativeProjection w.val) = 0) :
    (bookAuthorLatitudeLiftAt w 1).val.val = -w.val.val := by
  have h := bookAuthorLatitudeLiftAt_endpoint_each_clock w true
  rw [hw,show bookAuthorLatitudePivotSpeed true 0 = (1/2 : ℝ) by norm_num [bookAuthorLatitudePivotSpeed]] at h
  have H := congrArg Subtype.val h
  change _ = P (1/2) • w.val.val at H
  rwa [phaseClock_half,neg_one_smul] at H

#print axioms bookAuthorLatitudeClockInput_one
#print axioms bookAuthorLatitudeLiftAt_endpoint_each_clock
#print axioms bookAuthorLatitudeEndpointPhases_agree
#print axioms bookAuthorLatitudeLiftAt_projects_closed
#print axioms bookAuthorLatitudeEndpointPhase_nontrivial
#print axioms bookAuthorLatitudeLiftAt_has_nontrivial_phase
#print axioms bookAuthorLatitudeLiftAt_equator_antipodal
end CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint
