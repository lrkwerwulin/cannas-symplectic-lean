import CannasHarness.Chapter29LiteralBookAuthorFixedTimeCurvaturePullback

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Function Complex
open scoped ContDiff Manifold
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet
open CannasHarness.Chapter29LiteralBookSphereFixedRotationNativeArea
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorHorizontalTimeDiffeomorphism
open CannasHarness.Chapter29LiteralBookAuthorFixedTimeCurvaturePullback

local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawLiteralClockSpatial (t : ℝ) (p : BookRoundSphere) (u : TangentSpace IS p) :
    (show ℂ from mfderiv IS IS (bookSphereRealRotation t) p u) =
      bookSpherePoleCharacter (bookSphereChartKind p) t * (show ℂ from u) := by
  rw [bookSphereRealRotation_fixed_mfderiv]
  exact bookSpherePoleRotationLinear_eval _ _ _

theorem rawLiteralSphereArea (t : ℝ) (p : BookRoundSphere) (u v : TangentSpace IS p) :
    bookSphereNativeAuthorArea (bookSphereRealRotation t p)
      ![mfderiv IS IS (bookSphereRealRotation t) p u, mfderiv IS IS (bookSphereRealRotation t) p v] =
    bookSphereNativeAuthorArea p ![u,v] :=
  bookSphereRealRotation_author_area_eval t p u v

theorem rawLiteralHorizontalDiffeomorph (t : ℝ) (w : BookAuthorIntervalLevel) :
    (bookAuthorFullHorizontalTimeDiffeomorph t).symm (bookAuthorFullHorizontalAct t w) = w :=
  (bookAuthorFullHorizontalTimeDiffeomorph t).symm_apply_apply w

theorem rawLiteralProjectedJet (t : ℝ) (w : BookAuthorIntervalLevel) (u : TangentSpace IZ w) :
    mfderiv IZ IS bookAuthorNativeProjection (bookAuthorFullHorizontalAct t w)
      (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w u) =
    mfderiv IS IS (bookSphereRealRotation t) (bookAuthorNativeProjection w)
      (mfderiv IZ IS bookAuthorNativeProjection w u) :=
  congrArg (fun L : BookAuthorLevelModel →L[ℝ] ℂ => L u) (bookAuthorFullHorizontalAct_project_mfderiv t w)

theorem rawLiteralHorizontalCurvature (t : ℝ) (w : BookAuthorIntervalLevel)
    (u v : TangentSpace IZ w) :
    bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalAct t w)
      ![mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w u,
        mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v] =
      (1/2 : ℝ) * bookAuthorAmbientArea (bookLevelInclusionJet w u) (bookLevelInclusionJet w v) := by
  rw [bookAuthorFullHorizontalAct_curvature_eval, bookAuthorNativeConnectionCurvature_ambient]

theorem rawLiteralCurvatureViaDiffeomorph (t : ℝ) (w : BookAuthorIntervalLevel) :
    (bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalTimeDiffeomorph t w)).compContinuousLinearMap
      (mfderiv IZ IZ (bookAuthorFullHorizontalTimeDiffeomorph t) w) =
    bookAuthorNativeConnectionCurvature w :=
  congrFun (bookAuthorFullHorizontalAct_preserves_curvature t) w

theorem rawLiteralRestrictedArea (t : ℝ) (w : BookAuthorIntervalLevel)
    (u v : TangentSpace IZ w) :
    bookAuthorAmbientArea
      (bookLevelInclusionJet (bookAuthorFullHorizontalAct t w) (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w u))
      (bookLevelInclusionJet (bookAuthorFullHorizontalAct t w) (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v)) =
    bookAuthorAmbientArea (bookLevelInclusionJet w u) (bookLevelInclusionJet w v) :=
  bookAuthorFullHorizontalAct_restricted_ambient_area t w u v

theorem rawLiteralExteriorDerivative (t : ℝ) (b k : Bool)
    (x u v : BookAuthorLevelModel) (hx : x ∈ (bookLevelActualChart b k).target) :
    let e := (bookLevelActualChart b k).symm
    bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalAct t (e x))
      ![mfderiv IZ IZ (bookAuthorFullHorizontalAct t ∘ e) x u,
        mfderiv IZ IZ (bookAuthorFullHorizontalAct t ∘ e) x v] =
      fderiv ℝ (bookAuthorConnectionChart b k) x u v -
        fderiv ℝ (bookAuthorConnectionChart b k) x v u :=
  bookAuthorFullHorizontalAct_curvature_actual_chart t b k x u v hx

#print axioms rawLiteralClockSpatial
#print axioms rawLiteralSphereArea
#print axioms rawLiteralHorizontalDiffeomorph
#print axioms rawLiteralProjectedJet
#print axioms rawLiteralHorizontalCurvature
#print axioms rawLiteralCurvatureViaDiffeomorph
#print axioms rawLiteralRestrictedArea
#print axioms rawLiteralExteriorDerivative
