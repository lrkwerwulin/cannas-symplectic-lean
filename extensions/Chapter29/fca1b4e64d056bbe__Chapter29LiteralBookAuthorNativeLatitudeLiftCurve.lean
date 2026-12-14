import CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching
open CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IRR" => ModelWithCorners.prod IR IR
local notation "IRRR" => ModelWithCorners.prod IR IRR
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem bookLatitudePhaseShift_contMDiff (u : BookUnitPhase) :
    ContMDiff IR IR ∞ (fun t : ℝ => bookLatitudePhaseShift t u) :=
  bookNativeGeometricPhaseProduct_contMDiff.comp
    (bookAuthorNativePhysicalPeriodClock_contMDiff.prodMk contMDiff_const)

theorem bookAuthorLatitudeClockInput_contMDiff (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    ContMDiff IR IRRR ∞ (bookAuthorLatitudeClockInput b q) := by
  have hv := (bookLatitudePhaseShift_contMDiff q.1).comp
    ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ (fun t : ℝ =>
      bookAuthorLatitudePivotSpeed b q.2.2.val * t)).contMDiff)
  have hu := bookLatitudePhaseShift_contMDiff q.2.1
  have hh : ContMDiff IR IR ∞ (fun _ : ℝ => q.2.2) := contMDiff_const
  exact hv.prodMk (hu.prodMk hh)

def bookAuthorLatitudeLiftInChart (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (t : ℝ) : BookAuthorIntervalLevel :=
  (bookAuthorNativePhaseHeightCollar b (bookAuthorLatitudeClockInput b q t)).val

theorem bookAuthorLatitudeLiftInChart_contMDiff (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    ContMDiff IR IZ ∞ (bookAuthorLatitudeLiftInChart b q) :=
  (contMDiff_subtype_val (U := bookAuthorNativeOpenBand)).comp
    ((bookAuthorNativePhaseHeightCollar b).contMDiff.comp (bookAuthorLatitudeClockInput_contMDiff b q))

/-- Same physical level carrier. The north presentation is a definition;
the south readout below is a genuine equality for this SAME curve. -/
def bookAuthorLatitudeLiftAt (w : bookAuthorNativeOpenBand) (t : ℝ) : bookAuthorNativeOpenBand :=
  bookAuthorNativePhaseHeightCollar false
    (bookAuthorLatitudeClockInput false ((bookAuthorNativePhaseHeightCollar false).symm w) t)

theorem bookAuthorLatitudeLiftAt_start (w : bookAuthorNativeOpenBand) :
    bookAuthorLatitudeLiftAt w 0 = w := by
  unfold bookAuthorLatitudeLiftAt
  rw [bookAuthorLatitudeClockInput_zero,Diffeomorph.apply_symm_apply]

theorem bookAuthorLatitudeReadout_opposite (w : bookAuthorNativeOpenBand) :
    bookAuthorNativeCollarChange false ((bookAuthorNativePhaseHeightCollar false).symm w) =
      (bookAuthorNativePhaseHeightCollar true).symm w := by
  let N := bookAuthorNativePhaseHeightCollar false
  let S := bookAuthorNativePhaseHeightCollar true
  apply S.injective
  change S (bookAuthorNativeCollarChange false (N.symm w)) = S (S.symm w)
  exact ((bookAuthorNativeCollarChange_same_original false (N.symm w)).trans
    (N.apply_symm_apply w)).trans (S.apply_symm_apply w).symm

theorem bookAuthorLatitudeLiftAt_both_charts (w : bookAuthorNativeOpenBand) (b : Bool) (t : ℝ) :
    bookAuthorLatitudeLiftAt w t = bookAuthorNativePhaseHeightCollar b
      (bookAuthorLatitudeClockInput b ((bookAuthorNativePhaseHeightCollar b).symm w) t) := by
  cases b
  · rfl
  · rw [← bookAuthorLatitudeReadout_opposite]
    exact bookAuthorLatitudeClockInput_same_original ((bookAuthorNativePhaseHeightCollar false).symm w) t

theorem bookAuthorLatitudeLiftAt_clock_readout (w : bookAuthorNativeOpenBand) (b : Bool) (t : ℝ) :
    (bookAuthorNativePhaseHeightCollar b).symm (bookAuthorLatitudeLiftAt w t) =
      bookAuthorLatitudeClockInput b ((bookAuthorNativePhaseHeightCollar b).symm w) t := by
  rw [bookAuthorLatitudeLiftAt_both_charts w b t,Diffeomorph.symm_apply_apply]

theorem bookAuthorLatitudeLiftAt_contMDiff (w : bookAuthorNativeOpenBand) :
    ContMDiff IR IZ ∞ (bookAuthorLatitudeLiftAt w) :=
  (bookAuthorNativePhaseHeightCollar false).contMDiff.comp (bookAuthorLatitudeClockInput_contMDiff false _)

theorem bookAuthorLatitudeLiftAt_contMDiff_original (w : bookAuthorNativeOpenBand) :
    ContMDiff IR IZ ∞ (fun t => (bookAuthorLatitudeLiftAt w t).val) :=
  bookAuthorLatitudeLiftInChart_contMDiff false ((bookAuthorNativePhaseHeightCollar false).symm w)

theorem bookAuthorLatitudeLiftAt_actual_rotation (w : bookAuthorNativeOpenBand) (t : ℝ) :
    bookAuthorNativeProjection (bookAuthorLatitudeLiftAt w t).val =
      bookSphereRealRotation t (bookAuthorNativeProjection w.val) := by
  have h := bookAuthorLatitudeClockInput_actual_projection false
    ((bookAuthorNativePhaseHeightCollar false).symm w) t
  rw [Diffeomorph.apply_symm_apply] at h
  exact h

#print axioms bookLatitudePhaseShift_contMDiff
#print axioms bookAuthorLatitudeClockInput_contMDiff
#print axioms bookAuthorLatitudeLiftInChart_contMDiff
#print axioms bookAuthorLatitudeLiftAt_start
#print axioms bookAuthorLatitudeReadout_opposite
#print axioms bookAuthorLatitudeLiftAt_both_charts
#print axioms bookAuthorLatitudeLiftAt_clock_readout
#print axioms bookAuthorLatitudeLiftAt_contMDiff
#print axioms bookAuthorLatitudeLiftAt_contMDiff_original
#print axioms bookAuthorLatitudeLiftAt_actual_rotation
end CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
