import CannasHarness.Chapter29LiteralBookSphereFixedRotationNativeArea
import CannasHarness.Chapter29LiteralBookAuthorHorizontalTimeDiffeomorphism
import CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFixedTimeCurvaturePullback
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionCurvature
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
open CannasHarness.Chapter29LiteralBookSphereFixedRotationNativeArea
open CannasHarness.Chapter29LiteralBookAuthorHorizontalTimeDiffeomorphism

local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold
local instance : IsManifold IZ 1 BookAuthorIntervalLevel :=
  IsManifold.of_le (m := 1) (n := ∞) (by simp)

def bookAuthorFullHorizontalCurvaturePullback (t : ℝ) : BookAuthorNativeLevelTwoForm :=
  fun w => (bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalAct t w)).compContinuousLinearMap
    (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w)

/-- The actual fixed-time pullback of the chart-verified exterior
derivative of Θ equals that same two-form everywhere. The coefficient
one half in dΘ = Π*Ω/2 is unchanged. No abstract exterior naturality
or unit-period replacement of the actual maps is used. -/
theorem bookAuthorFullHorizontalAct_preserves_curvature (t : ℝ) :
    bookAuthorFullHorizontalCurvaturePullback t = bookAuthorNativeConnectionCurvature := by
  funext w
  ext v
  change bookAuthorNativeBasicCurvature (bookAuthorNativeProjection (bookAuthorFullHorizontalAct t w))
      (((mfderiv IZ IS bookAuthorNativeProjection (bookAuthorFullHorizontalAct t w)).comp
        (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w)) ∘ v) =
    bookAuthorNativeBasicCurvature (bookAuthorNativeProjection w)
      (mfderiv IZ IS bookAuthorNativeProjection w ∘ v)
  rw [bookAuthorFullHorizontalAct_project_mfderiv, bookAuthorFullHorizontalAct_project]
  let p := bookAuthorNativeProjection w
  let D := mfderiv IZ IS bookAuthorNativeProjection w
  have h := congrFun (bookSphereRealRotation_preserves_author_area t) p
  have h₀ := congrArg (fun σ : (TangentSpace IS p) [⋀^Fin 2]→L[ℝ] ℝ => σ (D ∘ v)) h
  change (1/2 : ℝ) * bookSphereNativeAuthorArea (bookSphereRealRotation t p)
      (mfderiv IS IS (bookSphereRealRotation t) p ∘ D ∘ v) =
    (1/2 : ℝ) * bookSphereNativeAuthorArea p (D ∘ v)
  exact congrArg (fun x : ℝ => (1/2 : ℝ) * x) h₀

theorem bookAuthorFullHorizontalAct_curvature_eval (t : ℝ) (w : BookAuthorIntervalLevel)
    (u v : TangentSpace IZ w) :
    bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalAct t w)
      ![mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w u,
        mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v] =
      bookAuthorNativeConnectionCurvature w ![u,v] := by
  have h := congrFun (bookAuthorFullHorizontalAct_preserves_curvature t) w
  have hv := congrArg (fun σ : (TangentSpace IZ w) [⋀^Fin 2]→L[ℝ] ℝ => σ ![u,v]) h
  change bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalAct t w)
      (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w ∘ ![u,v]) =
    bookAuthorNativeConnectionCurvature w ![u,v] at hv
  rwa [show mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w ∘ ![u,v] =
    ![mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w u,
      mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v]
    from by ext j; fin_cases j <;> rfl] at hv

/-- Equivalently, the literal w-ambient form restricted by the
actual level inclusion is preserved on the whole zero level. This
statement makes no assertion about extending F outside that level. -/
theorem bookAuthorFullHorizontalAct_restricted_ambient_area (t : ℝ) (w : BookAuthorIntervalLevel)
    (u v : TangentSpace IZ w) :
    bookAuthorAmbientArea
      (bookLevelInclusionJet (bookAuthorFullHorizontalAct t w) (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w u))
      (bookLevelInclusionJet (bookAuthorFullHorizontalAct t w) (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v)) =
    bookAuthorAmbientArea (bookLevelInclusionJet w u) (bookLevelInclusionJet w v) := by
  have h := bookAuthorFullHorizontalAct_curvature_eval t w u v
  rw [bookAuthorNativeConnectionCurvature_ambient, bookAuthorNativeConnectionCurvature_ambient] at h
  exact mul_left_cancel₀ (by norm_num : (1/2 : ℝ) ≠ 0) h

/-- Literal chart interpretation: the preserved scalar is the true
skew derivative of the original covector in the same level chart,
not an assigned or merely proportional two-form. -/
theorem bookAuthorFullHorizontalAct_curvature_actual_chart (t : ℝ) (b k : Bool)
    (x u v : BookAuthorLevelModel) (hx : x ∈ (bookLevelActualChart b k).target) :
    let e := (bookLevelActualChart b k).symm
    bookAuthorNativeConnectionCurvature (bookAuthorFullHorizontalAct t (e x))
      ![mfderiv IZ IZ (bookAuthorFullHorizontalAct t ∘ e) x u,
        mfderiv IZ IZ (bookAuthorFullHorizontalAct t ∘ e) x v] =
      bookAuthorConnectionExteriorChart b k x u v := by
  intro e
  have he : MDifferentiableAt IZ IZ e x :=
    mdifferentiableAt_atlas_symm (bookLevelActualChart_mem_atlas b k) hx
  have hF : MDifferentiableAt IZ IZ (bookAuthorFullHorizontalAct t) (e x) :=
    (bookAuthorFullHorizontalAct_fixed_contMDiff t).mdifferentiableAt (by simp)
  rw [(hF.hasMFDerivAt.comp x he.hasMFDerivAt).mfderiv]
  exact (bookAuthorFullHorizontalAct_curvature_eval t (e x)
    (mfderiv IZ IZ e x u) (mfderiv IZ IZ e x v)).trans
      (bookAuthorConnectionExteriorChart_eq_native b k x u v hx).symm

#print axioms bookAuthorFullHorizontalCurvaturePullback
#print axioms bookAuthorFullHorizontalAct_preserves_curvature
#print axioms bookAuthorFullHorizontalAct_curvature_eval
#print axioms bookAuthorFullHorizontalAct_restricted_ambient_area
#print axioms bookAuthorFullHorizontalAct_curvature_actual_chart
end CannasHarness.Chapter29LiteralBookAuthorFixedTimeCurvaturePullback
