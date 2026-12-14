import CannasHarness.Chapter29LiteralBookAuthorNativePrincipalTransverseSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookAuthorNativePrincipalCircle
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator
open CannasHarness.Chapter29LiteralBookAuthorNativeOrbitPhaseDerivative
open CannasHarness.Chapter29LiteralBookAuthorNativePrincipalTransverseSlice

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IPZ" => ModelWithCorners.prod IR IZ
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawTrueDiagonalSmoothAction :
    ContMDiff IPZ IZ ∞ (fun q : BookUnitPhase × BookAuthorIntervalLevel => bookAuthorNativeDiagonalAct q.1 q.2) :=
  bookAuthorNativeDiagonalAct_joint_contMDiff

theorem rawOriginalFibresAreFreeTransitive (w z : BookAuthorIntervalLevel) :
    bookAuthorNativeProjection w = bookAuthorNativeProjection z ↔
      ∃! u : BookUnitPhase, bookAuthorNativeDiagonalAct u w = z :=
  bookAuthorNativeDiagonalAct_unique_fibre w z

theorem rawOriginalPeriodOneAction (w : BookAuthorIntervalLevel) (t : ℝ) :
    bookAuthorNativeDiagonalAct (bookSpherePeriodPhase t) w = bookAuthorDiagonalPeriodOrbit w t :=
  bookAuthorNativeDiagonalAct_period t w

theorem rawIdentityPhaseNativeClockJet :
    mfderiv IR IR bookSpherePeriodPhase (0 : ℝ) = ContinuousLinearMap.id ℝ ℝ :=
  bookAuthorNativePhysicalPeriodClock_mfderiv_zero

theorem rawOriginalComplexVelocity (w : BookAuthorIntervalLevel) (i : Fin 2) :
    bookLevelInclusionJet w (bookAuthorIntrinsicDiagonalGenerator w) i =
      (((2*Real.pi : ℝ) : ℂ) * Complex.I) * w.val i :=
  congrArg (fun z : C2 => z i) (bookAuthorIntrinsicDiagonalGenerator_inclusion w)

theorem rawCircleOrbitIdentityJetAndProjectionKernel (w : BookAuthorIntervalLevel) :
    Injective (bookAuthorNativeDiagonalPhaseDerivative w) ∧
      (bookAuthorNativeDiagonalPhaseDerivative w).range = (mfderiv IZ IC bookAuthorNativeProjection w).ker :=
  ⟨bookAuthorNativeDiagonalPhaseDerivative_injective w,bookAuthorNativeDiagonalPhaseDerivative_range w⟩

theorem rawLiteralSliceJetRightInverse (b : Bool) (w : BookAuthorIntervalLevel) (hw : w ∈ bookLevelWindow b) :
    bookAuthorPrincipalSlice b (bookUnitize (w.val (bookLevelBase b)))
      (bookSphereTwoCharts b (bookAuthorNativeProjection w)) = w ∧
    (mfderiv IZ IC bookAuthorNativeProjection w).comp (bookAuthorNativePrincipalLiftAt b w) =
      ContinuousLinearMap.id ℝ (TangentSpace IC (bookAuthorNativeProjection w)) :=
  ⟨bookAuthorPrincipalSlice_through b w hw,bookAuthorNativePrincipalLiftAt_right_inverse b w hw⟩

theorem rawActualTransverseDecomposition (w : BookAuthorIntervalLevel) :
    ∃ b : Bool, w ∈ bookLevelWindow b ∧
      (mfderiv IZ IC bookAuthorNativeProjection w).comp (bookAuthorNativePrincipalLiftAt b w) =
        ContinuousLinearMap.id ℝ (TangentSpace IC (bookAuthorNativeProjection w)) ∧
      ∀ v : TangentSpace IZ w, ∃! t : ℝ, v = t • bookAuthorIntrinsicDiagonalGenerator w +
        bookAuthorNativePrincipalLiftAt b w (mfderiv IZ IC bookAuthorNativeProjection w v) :=
  bookAuthorNativePrincipalLift_exists_everywhere w

theorem rawTruePolarSliceSplitting (b : Bool) (u : BookUnitPhase) :
    let w := bookAuthorPrincipalSlice b u 0
    bookSphereHeight (bookAuthorNativeProjection w) = (if b then -1 else 1 : ℝ) ∧
      ∀ v : TangentSpace IZ w, ∃! t : ℝ, v = t • bookAuthorIntrinsicDiagonalGenerator w +
        bookAuthorNativePrincipalLiftAt b w (mfderiv IZ IC bookAuthorNativeProjection w v) := by
  intro w
  refine ⟨?_,bookAuthorNativePrincipalLiftAt_splits b w (bookLevelPhaseRatioParameter_mem b (u,0))⟩
  change bookSphereHeight (bookAuthorNativeProjection (bookAuthorPrincipalSlice b u 0)) = _
  rw [bookAuthorPrincipalSlice_projection]
  cases b
  · change bookSphereHeight (bookNorthSphereChart.symm 0) = 1
    rw [bookNorthSphereChart_symm_apply,bookNorthSphereInverse_height]
    norm_num [bookSphereInvScale,bookRoundSphereDenominator]
  · change bookSphereHeight (bookSouthSphereChart.symm 0) = -1
    rw [bookSouthSphereChart_symm_apply,bookSphereHalfTurn_height,bookNorthSphereInverse_height]
    norm_num [bookSphereInvScale,bookRoundSphereDenominator]

theorem rawActualEquivariantLocalPhaseProduct (b : Bool) (u : BookUnitPhase)
    (q : BookAuthorPhaseSphereProduct b) :
    (bookAuthorSpherePhaseProductDiffeomorph b (bookGeometricPhaseProduct u q.1,q.2)).val =
      bookAuthorNativeDiagonalAct u (bookAuthorSpherePhaseProductDiffeomorph b q).val :=
  bookAuthorNativeSphereProduct_equivariant b u q

#print axioms rawTrueDiagonalSmoothAction
#print axioms rawOriginalFibresAreFreeTransitive
#print axioms rawOriginalPeriodOneAction
#print axioms rawIdentityPhaseNativeClockJet
#print axioms rawOriginalComplexVelocity
#print axioms rawCircleOrbitIdentityJetAndProjectionKernel
#print axioms rawLiteralSliceJetRightInverse
#print axioms rawActualTransverseDecomposition
#print axioms rawTruePolarSliceSplitting
#print axioms rawActualEquivariantLocalPhaseProduct
end CannasHarness.RawChapter29LiteralBookAuthorNativePrincipalCircle
