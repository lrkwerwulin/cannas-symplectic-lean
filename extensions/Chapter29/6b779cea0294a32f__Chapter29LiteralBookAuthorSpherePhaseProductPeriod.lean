import CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
import CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
import CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

open Set Function Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- Multiplying the displayed factor is the actual common complex
phase multiplication of the two original author coordinates. -/
theorem bookAuthorSpherePhaseProductDiffeomorph_diagonal (b : Bool) (v : BookUnitPhase)
    (q : BookAuthorPhaseSphereProduct b) :
    (bookAuthorSpherePhaseProductDiffeomorph b (bookGeometricPhaseProduct v q.1,q.2)).val.val =
      v.val • (bookAuthorSpherePhaseProductDiffeomorph b q).val.val := by
  let z := bookSphereTwoCharts b q.2.val
  change (v.val*q.1.val) • (bookLevelSection b z).val =
    v.val • (q.1.val • (bookLevelSection b z).val)
  rw [smul_smul]

theorem bookAuthorSpherePhaseProductDiffeomorph_period_one (b : Bool) (t : ℝ)
    (q : BookAuthorPhaseSphereProduct b) :
    (bookAuthorSpherePhaseProductDiffeomorph b
      (bookGeometricPhaseProduct (bookSpherePeriodPhase t) q.1,q.2)).val =
      bookAuthorDiagonalPeriodOrbit (bookAuthorSpherePhaseProductDiffeomorph b q).val t := by
  apply Subtype.ext
  rw [bookAuthorSpherePhaseProductDiffeomorph_diagonal]
  have h : (bookSpherePeriodPhase t).val = bookAuthorDiagonalPeriodFactor t := by
    change bookSpherePoleCharacter false t = bookAuthorDiagonalPeriodFactor t
    simp [bookSpherePoleCharacter,bookSphereRateInPoleChart,bookSpherePeriodRate,
      bookAuthorDiagonalPeriodFactor,bookAuthorPeriodRate,Complex.ofReal_mul]
  change (bookSpherePeriodPhase t).val • (bookAuthorSpherePhaseProductDiffeomorph b q).val.val =
    bookAuthorDiagonalPeriodFactor t • (bookAuthorSpherePhaseProductDiffeomorph b q).val.val
  rw [h]

#print axioms bookAuthorSpherePhaseProductDiffeomorph_diagonal
#print axioms bookAuthorSpherePhaseProductDiffeomorph_period_one
end CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod
