import CannasHarness.Chapter29LiteralBookNativePhaseClockCovectorJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeHeightPhaseGauge
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalHeightJets
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
open CannasHarness.Chapter29LiteralBookNativePhaseClockCovectorJet

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The height whose differential appears in the formula is the
physical height pulled back by the actual native projection. -/
def bookAuthorPhysicalHeight : BookAuthorIntervalLevel → ℝ :=
  bookSphereHeight ∘ bookAuthorNativeProjection

theorem bookAuthorPhysicalHeight_contMDiff :
    ContMDiff IZ IR ∞ bookAuthorPhysicalHeight :=
  ContMDiff.comp (I := IZ) (I' := IS) (I'' := IR)
    bookPhysicalHeight_contMDiff bookAuthorNativeProjection_contMDiff

theorem bookAuthorPhysicalHeight_mfderiv (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    mfderiv IZ IR bookAuthorPhysicalHeight w v =
      mfderiv IS IR bookSphereHeight (bookAuthorNativeProjection w)
        (mfderiv IZ IS bookAuthorNativeProjection w v) := by
  exact mfderiv_comp_apply (x := w)
    ((bookPhysicalHeight_contMDiff.mdifferentiable (by simp)) (bookAuthorNativeProjection w))
    ((bookAuthorNativeProjection_contMDiff.mdifferentiable (by simp)) w) v

private def fixedTimeHeightAffine (t x : ℝ) : ℝ := (t/2)*(x-1)

private theorem fixedTimeHeightAffine_contDiff (t : ℝ) : ContDiff ℝ ∞ (fixedTimeHeightAffine t) :=
  contDiff_const.mul (contDiff_id.sub contDiff_const)

private theorem fixedTimeHeightAffine_hasFDerivAt (t x : ℝ) :
    HasFDerivAt (fixedTimeHeightAffine t) (ContinuousLinearMap.toSpanSingleton ℝ (t/2)) x := by
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (t/2)
  have he : fixedTimeHeightAffine t = fun y : ℝ => L y - (t/2) := by
    funext y
    change (t/2)*(y-1) = y*(t/2)-(t/2)
    ring
  rw [he]
  exact (L.hasFDerivAt (x := x)).sub_const (t/2)

def bookAuthorFixedTimeGaugeArgument (t : ℝ) : BookAuthorIntervalLevel → ℝ :=
  fixedTimeHeightAffine t ∘ bookAuthorPhysicalHeight

theorem bookAuthorFixedTimeGaugeArgument_eval (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorFixedTimeGaugeArgument t w =
      (t/2)*(bookSphereHeight (bookAuthorNativeProjection w)-1) := rfl

theorem bookAuthorFixedTimeGaugeArgument_contMDiff (t : ℝ) :
    ContMDiff IZ IR ∞ (bookAuthorFixedTimeGaugeArgument t) :=
  ContMDiff.comp (I := IZ) (I' := IR) (I'' := IR) (fixedTimeHeightAffine_contDiff t).contMDiff
    bookAuthorPhysicalHeight_contMDiff

theorem bookAuthorFixedTimeGaugeArgument_mfderiv (t : ℝ) (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    mfderiv IZ IR (bookAuthorFixedTimeGaugeArgument t) w v =
      (t/2)*(show ℝ from mfderiv IZ IR bookAuthorPhysicalHeight w v) := by
  have hj := ((bookAuthorPhysicalHeight_contMDiff.mdifferentiable (by simp)) w).hasMFDerivAt
  have ha := ((fixedTimeHeightAffine_hasFDerivAt t (bookAuthorPhysicalHeight w)).hasMFDerivAt).comp w hj
  change HasMFDerivAt IZ IR (bookAuthorFixedTimeGaugeArgument t) w _ at ha
  rw [ha.mfderiv]
  change (show ℝ from mfderiv IZ IR bookAuthorPhysicalHeight w v)* (t/2) = _
  exact mul_comm _ _

/-- The common variable phase is globally defined even when a pivot is
zero. No branch of a real angle is used or chosen. -/
def bookAuthorFixedTimeGauge (t : ℝ) : BookAuthorIntervalLevel → BookUnitPhase :=
  bookSpherePeriodPhase ∘ bookAuthorFixedTimeGaugeArgument t

theorem bookAuthorFixedTimeGauge_contMDiff (t : ℝ) :
    ContMDiff IZ IR ∞ (bookAuthorFixedTimeGauge t) :=
  ContMDiff.comp (I := IZ) (I' := IR) (I'' := IR) bookAuthorNativePhysicalPeriodClock_contMDiff
    (bookAuthorFixedTimeGaugeArgument_contMDiff t)

theorem bookAuthorFixedTimeGauge_angular_pullback (t : ℝ) (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    bookNativePhasePeriodCovector (bookAuthorFixedTimeGauge t w)
      (mfderiv IZ IR (bookAuthorFixedTimeGauge t) w v) =
      (t/2)*(show ℝ from mfderiv IZ IR bookAuthorPhysicalHeight w v) := by
  let r := bookAuthorFixedTimeGaugeArgument t
  have hp : MDifferentiableAt IR IR bookSpherePeriodPhase (r w) :=
    (bookAuthorNativePhysicalPeriodClock_contMDiff.mdifferentiable (by simp)) (r w)
  have hr : MDifferentiableAt IZ IR r w := ((bookAuthorFixedTimeGaugeArgument_contMDiff t).mdifferentiable (by simp)) w
  have he := mfderiv_comp_apply (x := w) hp hr v
  change mfderiv IZ IR (bookAuthorFixedTimeGauge t) w v = _ at he
  rw [he]
  change bookNativePhasePeriodCovector (bookSpherePeriodPhase (r w))
    (mfderiv IR IR bookSpherePeriodPhase (r w) (mfderiv IZ IR r w v)) = _
  rw [bookNativePhasePeriodCovector_clock]
  exact bookAuthorFixedTimeGaugeArgument_mfderiv t w v

#print axioms bookAuthorPhysicalHeight
#print axioms bookAuthorPhysicalHeight_contMDiff
#print axioms bookAuthorPhysicalHeight_mfderiv
#print axioms bookAuthorFixedTimeGaugeArgument_eval
#print axioms bookAuthorFixedTimeGaugeArgument_contMDiff
#print axioms bookAuthorFixedTimeGaugeArgument_mfderiv
#print axioms bookAuthorFixedTimeGauge_contMDiff
#print axioms bookAuthorFixedTimeGauge_angular_pullback
end CannasHarness.Chapter29LiteralBookAuthorNativeHeightPhaseGauge
