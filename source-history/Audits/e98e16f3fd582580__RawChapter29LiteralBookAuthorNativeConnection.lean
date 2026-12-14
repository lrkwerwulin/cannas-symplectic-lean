import CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature
import CannasHarness.Chapter29LiteralBookAuthorNativeConnectionOverlap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionOverlap

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawLiteralCovector (w : BookAuthorIntervalLevel) (u : TangentSpace IZ w) :
    bookAuthorNativeConnection w u =
      (1/4 : ℝ)* (conj (w.val 0)*bookLevelInclusionJet w u 0 +
        conj (w.val 1)*bookLevelInclusionJet w u 1).im :=
  bookAuthorAmbientConnection_eval w.val (bookLevelInclusionJet w u)

theorem rawLiteralPhysicalGeneratorNormalization (w : BookAuthorIntervalLevel) :
    bookAuthorNativeConnection w (mfderiv IP IZ (bookAuthorNativeDiagonalTimeOrbit w) 0 (1 : ℝ)) = 1 :=
  bookAuthorNativeConnection_generator_one w

theorem rawBothPhysicalPolesNormalized (b : Bool) (u : BookUnitPhase) :
    let w := bookLevelPhaseRatioParameter b (u,0)
    bookSphereHeight (bookAuthorNativeProjection w) = (if b then -1 else 1 : ℝ) ∧
      bookAuthorNativeConnection w (mfderiv IP IZ (bookAuthorNativeDiagonalTimeOrbit w) 0 (1 : ℝ)) = 1 := by
  intro w
  refine ⟨?_,bookAuthorNativeConnection_generator_one w⟩
  change bookSphereHeight (bookAuthorNativeProjection (bookLevelPhaseRatioParameter b (u,0))) = _
  rw [bookAuthorNativeProjection_phaseRatioParameter]
  cases b
  · change bookSphereHeight (bookNorthSphereChart.symm 0) = 1
    rw [bookNorthSphereChart_symm_apply,bookNorthSphereInverse_height]
    norm_num [bookSphereInvScale,bookRoundSphereDenominator]
  · change bookSphereHeight (bookSouthSphereChart.symm 0) = -1
    rw [bookSouthSphereChart_symm_apply,bookSphereHalfTurn_height,bookNorthSphereInverse_height]
    norm_num [bookSphereInvScale,bookRoundSphereDenominator]

theorem rawActualPhaseInvariance (a : BookUnitPhase) (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    bookAuthorNativeConnection (bookAuthorNativeDiagonalAct a w)
      (mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w v) = bookAuthorNativeConnection w v :=
  bookAuthorNativeConnection_fixed_phase_invariant a w v

theorem rawNativeConnectionSmoothInTrueAtlas
    (e : OpenPartialHomeomorph BookAuthorIntervalLevel BookAuthorLevelModel)
    (he : e ∈ atlas BookAuthorLevelModel BookAuthorIntervalLevel) :
    ContDiffOn ℝ ∞ (fun x : BookAuthorLevelModel =>
      ((bookAuthorNativeConnection (e.symm x)).comp (mfderiv IZ IZ e.symm x) :
        BookAuthorLevelModel →L[ℝ] ℝ)) e.target :=
  bookAuthorNativeConnection_smooth_actual_atlas e he

theorem rawActualCurvatureDerivativeHalfArea (b k : Bool) (x u v : BookAuthorLevelModel)
    (hx : x ∈ (bookLevelActualChart b k).target) :
    let e := bookLevelActualChart b k
    let F : BookAuthorLevelModel → BookAuthorLevelModel →L[ℝ] ℝ :=
      fun y => (bookAuthorNativeConnection (e.symm y)).comp (mfderiv IZ IZ e.symm y)
    fderiv ℝ F x u v - fderiv ℝ F x v u =
      (1/2 : ℝ) * bookSphereNativeAuthorArea (bookAuthorNativeProjection (e.symm x))
        ![mfderiv IZ IS (bookAuthorNativeProjection ∘ e.symm) x u,
          mfderiv IZ IS (bookAuthorNativeProjection ∘ e.symm) x v] :=
  bookAuthorNativeConnection_chart_exterior_derivative b k x u v hx

theorem rawActualBasicCurvatureHorizontalInvariant (a : BookUnitPhase)
    (w : BookAuthorIntervalLevel) (u v : TangentSpace IZ w) :
    bookAuthorNativeConnectionCurvature w ![mfderiv IP IZ (bookAuthorNativeDiagonalTimeOrbit w) 0 (1 : ℝ),v] = 0 ∧
    bookAuthorNativeConnectionCurvature (bookAuthorNativeDiagonalAct a w)
      ![mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w u,
        mfderiv IZ IZ (bookAuthorNativeDiagonalAct a) w v] = bookAuthorNativeConnectionCurvature w ![u,v] :=
  ⟨bookAuthorNativeConnectionCurvature_horizontal w v,
    bookAuthorNativeConnectionCurvature_fixed_phase_invariant a w u v⟩

theorem rawActualBasicCurvatureUnique (σ : BookSphereNativeTwoForm)
    (hσ : bookAuthorPullbackSphereTwoForm σ = bookAuthorNativeConnectionCurvature) :
    ∀ p, σ p = (1/2 : ℝ) • bookSphereNativeAuthorArea p :=
  congrFun (bookAuthorNativeBasicCurvature_unique σ hσ)

theorem rawActualPhasePotentialNorthSouth (b : Bool) (p : bookAuthorSphereChartOverlap)
    (v : TangentSpace IS p) :
    let c := bookAuthorSphereClutchingCoefficient b
    bookAuthorConnectionSectionPotential b p v - bookAuthorConnectionSectionPotential (!b) p v =
      (2 * Real.pi)⁻¹ *
        (conj (c p).val * (show ℂ from mfderiv IP IS (Subtype.val : BookUnitPhase → ℂ) (c p)
          (mfderiv IS IP c p v))).im := by
  intro c
  rw [bookAuthorConnectionSectionPotential_clutching b p v,add_sub_cancel_left]
  exact bookNativePhasePeriodCovector_eval (c p) _

#print axioms rawLiteralCovector
#print axioms rawLiteralPhysicalGeneratorNormalization
#print axioms rawBothPhysicalPolesNormalized
#print axioms rawActualPhaseInvariance
#print axioms rawNativeConnectionSmoothInTrueAtlas
#print axioms rawActualCurvatureDerivativeHalfArea
#print axioms rawActualBasicCurvatureHorizontalInvariant
#print axioms rawActualBasicCurvatureUnique
#print axioms rawActualPhasePotentialNorthSouth
end CannasHarness.RawChapter29LiteralBookAuthorNativeConnection
