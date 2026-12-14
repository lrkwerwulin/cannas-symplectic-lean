import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionBand

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionJet
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionBand

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IT" => ModelWithCorners.prod IR IZ
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawActualFullAddAction (s t : ℝ) (w : BookAuthorIntervalLevel) :
    letI := bookAuthorFullHorizontalAddAction
    t +ᵥ w = bookAuthorFullHorizontalAct t w ∧ (s+t) +ᵥ w = s +ᵥ (t +ᵥ w) :=
  ⟨rfl, bookAuthorFullHorizontalAct_add s t w⟩

theorem rawActualJointNativeHorizontalAction :
    ContMDiff IT IZ ∞ (fun q : ℝ × BookAuthorIntervalLevel => bookAuthorFullHorizontalAct q.1 q.2) :=
  bookAuthorFullHorizontalAct_joint_contMDiff

theorem rawActualClockRatesAndProjectionAllPoints (t : ℝ) (w : BookAuthorIntervalLevel) :
    let h := bookSphereHeight (bookAuthorNativeProjection w)
    (bookAuthorFullHorizontalAct t w).val 0 = P ((h-1)/2*t)*w.val 0 ∧
    (bookAuthorFullHorizontalAct t w).val 1 = P ((1+h)/2*t)*w.val 1 ∧
    bookAuthorNativeProjection (bookAuthorFullHorizontalAct t w) =
      bookSphereRealRotation t (bookAuthorNativeProjection w) := by
  intro h
  obtain ⟨h₀,h₁⟩ := bookAuthorFullHorizontalWeight_reads_height w
  exact ⟨by rw [bookAuthorFullHorizontalAct_eval,h₀],
    by rw [bookAuthorFullHorizontalAct_eval,h₁],bookAuthorFullHorizontalAct_project t w⟩

theorem rawBothLiteralPoleRepresentativesFixed (b : Bool) (u : BookUnitPhase) (t : ℝ) :
    let w := bookLevelPhaseRatioParameter b (u,0)
    bookSphereHeight (bookAuthorNativeProjection w) = (if b then -1 else 1 : ℝ) ∧
      bookAuthorFullHorizontalAct t w = w := by
  intro w
  have hh : bookSphereHeight (bookAuthorNativeProjection w) = (if b then -1 else 1 : ℝ) := by
    change bookSphereHeight (bookAuthorNativeProjection (bookLevelPhaseRatioParameter b (u,0))) = _
    rw [bookAuthorNativeProjection_phaseRatioParameter]
    cases b
    · change bookSphereHeight (bookNorthSphereChart.symm 0) = 1
      rw [bookNorthSphereChart_symm_apply,bookNorthSphereInverse_height]
      norm_num [bookSphereInvScale,bookRoundSphereDenominator]
    · change bookSphereHeight (bookSouthSphereChart.symm 0) = -1
      rw [bookSouthSphereChart_symm_apply,bookSphereHalfTurn_height,bookNorthSphereInverse_height]
      norm_num [bookSphereInvScale,bookRoundSphereDenominator]
  exact ⟨hh,bookAuthorFullHorizontalAct_fixes_actual_poles w
    (by cases b <;> simp_all) t⟩

theorem rawOriginalFullTrueNativeHorizontalFlowJet (w : BookAuthorIntervalLevel) (t : ℝ) :
    HasMFDerivAt IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t
      (ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorFullHorizontalField (bookAuthorFullHorizontalAct t w))) ∧
    bookAuthorNativeConnection (bookAuthorFullHorizontalAct t w)
      (mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t (1 : ℝ)) = 0 :=
  ⟨bookAuthorFullHorizontalAct_time_hasMFDerivAt w t,bookAuthorFullHorizontalAct_time_horizontal w t⟩

theorem rawActualActionCommutesDiagonal (t : ℝ) (a : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct t (bookAuthorNativeDiagonalAct a w) =
      bookAuthorNativeDiagonalAct a (bookAuthorFullHorizontalAct t w) :=
  bookAuthorFullHorizontalAct_commutes_diagonal t a w

theorem rawExactSameAuthorBandFlow (w : bookAuthorNativeOpenBand) (t : ℝ) :
    bookAuthorFullHorizontalAct t w.val = (bookAuthorLatitudeLiftAt w t).val :=
  bookAuthorFullHorizontalAct_matches_band w t

theorem rawActualTimeOneMapSamePhase (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct 1 w =
      bookAuthorNativeDiagonalAct
        (bookSpherePeriodPhase ((bookSphereHeight (bookAuthorNativeProjection w)-1)/2)) w := by
  rw [bookAuthorFullHorizontalAct_one_diagonal,(bookAuthorFullHorizontalWeight_reads_height w).1]

theorem rawActualTimeOneFixedLocusIsPoleFibers (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct 1 w = w ↔
      bookSphereHeight (bookAuthorNativeProjection w) = -1 ∨
        bookSphereHeight (bookAuthorNativeProjection w) = 1 :=
  bookAuthorFullHorizontalAct_time_one_fixed_iff w

#print axioms rawActualFullAddAction
#print axioms rawActualJointNativeHorizontalAction
#print axioms rawActualClockRatesAndProjectionAllPoints
#print axioms rawBothLiteralPoleRepresentativesFixed
#print axioms rawOriginalFullTrueNativeHorizontalFlowJet
#print axioms rawActualActionCommutesDiagonal
#print axioms rawExactSameAuthorBandFlow
#print axioms rawActualTimeOneMapSamePhase
#print axioms rawActualTimeOneFixedLocusIsPoleFibers
end CannasHarness.RawChapter29LiteralBookAuthorFullHorizontalAction
