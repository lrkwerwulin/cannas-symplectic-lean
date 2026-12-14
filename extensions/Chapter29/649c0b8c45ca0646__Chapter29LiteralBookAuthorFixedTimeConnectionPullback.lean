import CannasHarness.Chapter29LiteralBookAuthorResidualConnectionInvariant
import CannasHarness.Chapter29LiteralBookAuthorNativeHeightPhaseGauge
import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionPullback
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
open CannasHarness.Chapter29LiteralBookAuthorResidualConnectionInvariant
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightPhaseGauge
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The unchanged full horizontal time map literally factors as
the old residual representative (1,P(t)) followed by a varying
common phase determined by its true physical height. -/
theorem bookAuthorFullHorizontalAct_factor_residual_gauge (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct t w =
      bookAuthorNativeDiagonalAct (bookAuthorFixedTimeGauge t w)
        (bookAuthorResidualRotation (bookSpherePeriodPhase t) w) := by
  have hr : bookAuthorFixedTimeGaugeArgument t w = bookAuthorFullHorizontalWeight w.val 0*t := by
    rw [bookAuthorFixedTimeGaugeArgument_eval,(bookAuthorFullHorizontalWeight_reads_height w).1]
    ring
  have h1 : bookAuthorFullHorizontalWeight w.val 1*t = bookAuthorFullHorizontalWeight w.val 0*t+t := by
    have h := bookAuthorFullHorizontalWeight_difference w
    calc
      bookAuthorFullHorizontalWeight w.val 1*t = (bookAuthorFullHorizontalWeight w.val 0+1)*t := by
        have h' : bookAuthorFullHorizontalWeight w.val 1 = bookAuthorFullHorizontalWeight w.val 0+1 := by linarith
        rw [h']
      _ = _ := by rw [add_mul,one_mul]
  apply Subtype.ext
  funext j
  fin_cases j
  · change P (bookAuthorFullHorizontalWeight w.val 0*t)*w.val 0 =
      P (bookAuthorFixedTimeGaugeArgument t w)*w.val 0
    rw [hr]
  · change P (bookAuthorFullHorizontalWeight w.val 1*t)*w.val 1 =
      P (bookAuthorFixedTimeGaugeArgument t w)*(P t*w.val 1)
    rw [hr,h1,phaseClock_add,mul_assoc]

theorem bookAuthorFullHorizontalAct_connection_eval (t : ℝ) (w : BookAuthorIntervalLevel)
    (v : TangentSpace IZ w) :
    bookAuthorNativeConnection (bookAuthorFullHorizontalAct t w)
      (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w v) =
      bookAuthorNativeConnection w v + (t/2)*(show ℝ from mfderiv IZ IR bookAuthorPhysicalHeight w v) := by
  let a := bookAuthorFixedTimeGauge t
  let s := bookAuthorResidualRotation (bookSpherePeriodPhase t)
  have he : bookAuthorFullHorizontalAct t = fun q => bookAuthorNativeDiagonalAct (a q) (s q) :=
    funext (bookAuthorFullHorizontalAct_factor_residual_gauge t)
  rw [he]
  have ha : MDifferentiableAt IZ IR a w := ((bookAuthorFixedTimeGauge_contMDiff t).mdifferentiable (by simp)) w
  have hs : MDifferentiableAt IZ IZ s w :=
    ((bookAuthorResidualRotation_fixed_contMDiff (bookSpherePeriodPhase t)).mdifferentiable (by simp)) w
  calc
    _ = bookAuthorNativeConnection (s w) (mfderiv IZ IZ s w v) +
      bookNativePhasePeriodCovector (a w) (mfderiv IZ IR a w v) :=
        bookAuthorNativeConnection_variable_phase IZ a s w ha hs v
    _ = _ :=
      congrArg₂ (· + ·) (bookAuthorResidualRotation_native_connection (bookSpherePeriodPhase t) w v)
        (bookAuthorFixedTimeGauge_angular_pullback t w v)

/-- Actual covector pullback in the original native total space. -/
def bookAuthorFullHorizontalConnectionPullback (t : ℝ) (w : BookAuthorIntervalLevel) :
    TangentSpace IZ w →L[ℝ] ℝ :=
  (bookAuthorNativeConnection (bookAuthorFullHorizontalAct t w)).comp
    (mfderiv IZ IZ (bookAuthorFullHorizontalAct t) w)

def bookAuthorPhysicalHeightOneForm (w : BookAuthorIntervalLevel) : TangentSpace IZ w →L[ℝ] ℝ :=
  mfderiv IZ IR bookAuthorPhysicalHeight w

def bookAuthorPulledBackBaseHeightOneForm (w : BookAuthorIntervalLevel) : TangentSpace IZ w →L[ℝ] ℝ :=
  (mfderiv IS IR bookSphereHeight (bookAuthorNativeProjection w)).comp
    (mfderiv IZ IS bookAuthorNativeProjection w)

theorem bookAuthorFullHorizontalAct_connection (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalConnectionPullback t w =
      bookAuthorNativeConnection w + (t/2) • bookAuthorPhysicalHeightOneForm w := by
  apply ContinuousLinearMap.ext
  intro v
  exact bookAuthorFullHorizontalAct_connection_eval t w v

/-- Identifies dh with the pullback of the literal physical base
height differential. Positive time gives the plus sign. -/
theorem bookAuthorFullHorizontalAct_connection_base_dh (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalConnectionPullback t w = bookAuthorNativeConnection w +
      (t/2) • bookAuthorPulledBackBaseHeightOneForm w := by
  apply ContinuousLinearMap.ext
  intro v
  have H := bookAuthorFullHorizontalAct_connection_eval t w v
  rw [bookAuthorPhysicalHeight_mfderiv w v] at H
  exact H

#print axioms bookAuthorFullHorizontalAct_factor_residual_gauge
#print axioms bookAuthorFullHorizontalAct_connection_eval
#print axioms bookAuthorFullHorizontalConnectionPullback
#print axioms bookAuthorFullHorizontalAct_connection
#print axioms bookAuthorFullHorizontalAct_connection_base_dh
end CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionPullback
