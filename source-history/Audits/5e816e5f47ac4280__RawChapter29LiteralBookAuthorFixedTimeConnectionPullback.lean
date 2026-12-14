import CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionSignWitness

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookAuthorFixedTimeConnectionPullback
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
open CannasHarness.Chapter29LiteralBookAuthorResidualConnectionInvariant
open CannasHarness.Chapter29LiteralBookNativePhaseClockCovectorJet
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightPhaseGauge
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionPullback
open CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionSignWitness

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawActualOriginalResidualFactorization (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct t w =
      bookAuthorNativeDiagonalAct
        (bookSpherePeriodPhase ((t/2)*(bookSphereHeight (bookAuthorNativeProjection w)-1)))
        (bookAuthorResidualRotation (bookSpherePeriodPhase t) w) :=
  bookAuthorFullHorizontalAct_factor_residual_gauge t w

theorem rawOriginalFixedResidualPreservesTheta (u : BookUnitPhase) (w : BookAuthorIntervalLevel)
    (v : TangentSpace IZ w) :
    bookAuthorNativeConnection (bookAuthorResidualRotation u w)
      (mfderiv IZ IZ (bookAuthorResidualRotation u) w v) = bookAuthorNativeConnection w v :=
  bookAuthorResidualRotation_native_connection u w v

theorem rawActualPositiveUnitPeriodClockCovector (t s : ℝ) :
    bookNativePhasePeriodCovector (bookSpherePeriodPhase t)
      (mfderiv IR IR bookSpherePeriodPhase t s) = s :=
  bookNativePhasePeriodCovector_clock t s

theorem rawTrueFixedTimeConnectionAndBaseHeight (t : ℝ) (w : BookAuthorIntervalLevel)
    (v : TangentSpace IZ w) :
    bookAuthorNativeConnection (bookAuthorFullHorizontalAct t w)
      (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v) =
    bookAuthorNativeConnection w v + (t/2) *
      (show ℝ from mfderiv IS IR bookSphereHeight (bookAuthorNativeProjection w)
        (mfderiv IZ IS bookAuthorNativeProjection w v)) := by
  rw [bookAuthorFullHorizontalAct_connection_eval,bookAuthorPhysicalHeight_mfderiv]

theorem rawTimeOneIsPositiveHalfPhysicalHeight (w : BookAuthorIntervalLevel) :
    let B : TangentSpace IZ w →L[ℝ] ℝ :=
      (mfderiv IS IR bookSphereHeight (bookAuthorNativeProjection w)).comp
        (mfderiv IZ IS bookAuthorNativeProjection w)
    bookAuthorFullHorizontalConnectionPullback 1 w =
      bookAuthorNativeConnection w + (1/2 : ℝ) • B :=
  bookAuthorFullHorizontalAct_connection_base_dh 1 w

theorem rawActualUnitHeightWitnessNative (w : BookAuthorIntervalLevel)
    (hw : bookSphereHeight (bookAuthorNativeProjection w) ∈ Ioo (-1 : ℝ) 1) :
    ∃ v : TangentSpace IZ w,
      (mfderiv IS IR bookSphereHeight (bookAuthorNativeProjection w) (mfderiv IZ IS bookAuthorNativeProjection w v) : ℝ) = (1 : ℝ) := by
  obtain ⟨v,hv⟩ := bookAuthorPhysicalHeight_has_unit_tangent w hw
  exact ⟨v,(bookAuthorPhysicalHeight_mfderiv w v).symm.trans hv⟩

theorem rawLiteralPositiveShearWitness (t : ℝ) (w : BookAuthorIntervalLevel)
    (hw : bookSphereHeight (bookAuthorNativeProjection w) ∈ Ioo (-1 : ℝ) 1) :
    ∃ v : TangentSpace IZ w, bookAuthorPhysicalHeightOneForm w v = (1 : ℝ) ∧
      bookAuthorNativeConnection (bookAuthorFullHorizontalAct t w)
        (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v) - bookAuthorNativeConnection w v = t/2 :=
  bookAuthorFullHorizontalAct_connection_unit_height t w hw

theorem rawActualRegularNonpreservationUnlessZero (t : ℝ) (w : BookAuthorIntervalLevel)
    (hw : bookSphereHeight (bookAuthorNativeProjection w) ∈ Ioo (-1 : ℝ) 1) :
    bookAuthorFullHorizontalConnectionPullback t w = bookAuthorNativeConnection w ↔ t = 0 :=
  bookAuthorFullHorizontalAct_connection_fixed_iff_regular t w hw

#print axioms rawActualOriginalResidualFactorization
#print axioms rawOriginalFixedResidualPreservesTheta
#print axioms rawActualPositiveUnitPeriodClockCovector
#print axioms rawTrueFixedTimeConnectionAndBaseHeight
#print axioms rawTimeOneIsPositiveHalfPhysicalHeight
#print axioms rawActualUnitHeightWitnessNative
#print axioms rawLiteralPositiveShearWitness
#print axioms rawActualRegularNonpreservationUnlessZero
end CannasHarness.RawChapter29LiteralBookAuthorFixedTimeConnectionPullback
