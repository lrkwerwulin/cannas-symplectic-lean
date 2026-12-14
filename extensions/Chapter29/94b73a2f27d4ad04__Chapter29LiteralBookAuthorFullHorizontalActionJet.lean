import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth
import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
import CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
import CannasHarness.Chapter29LiteralBookAuthorNativeConnection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionJet
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

def bookAuthorFullHorizontalVelocity (z : C2) : C2 :=
  fun j => ((bookAuthorFullHorizontalWeight z j : ℂ)*bookSpherePeriodRate)*z j

/-- An exact time derivative on all of the ambient product; its rates
at the target agree with the initial rates by exact norm preservation. -/
theorem bookAuthorFullHorizontalAmbient_time_hasFDerivAt (z : C2) (t : ℝ) :
    HasFDerivAt (fun s : ℝ => bookAuthorFullHorizontalAmbient s z)
      (ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorFullHorizontalVelocity (bookAuthorFullHorizontalAmbient t z))) t := by
  let v := bookAuthorFullHorizontalVelocity (bookAuthorFullHorizontalAmbient t z)
  apply hasFDerivAt_pi'.mpr
  intro j
  have hj : (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.toSpanSingleton ℝ v) =
      ContinuousLinearMap.toSpanSingleton ℝ (v j) := by
    apply ContinuousLinearMap.ext
    intro s
    rfl
  rw [hj]
  change HasFDerivAt (fun s : ℝ => P (bookAuthorFullHorizontalWeight z j*s)*z j)
    (ContinuousLinearMap.toSpanSingleton ℝ (((bookAuthorFullHorizontalWeight (bookAuthorFullHorizontalAmbient t z) j : ℂ)*
      bookSpherePeriodRate)*(P (bookAuthorFullHorizontalWeight z j*t)*z j))) t
  rw [bookAuthorFullHorizontalAmbient_weights,← mul_assoc]
  exact ((bookAuthorScaledLatitudeClock_hasDerivAt (bookAuthorFullHorizontalWeight z j) t).mul_const (z j)).hasFDerivAt

theorem bookAuthorFullHorizontalAct_time_native_jet (w : BookAuthorIntervalLevel) (t : ℝ) :
    bookLevelInclusionJet (bookAuthorFullHorizontalAct t w)
      (mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t (1 : ℝ)) =
    bookAuthorFullHorizontalVelocity (bookAuthorFullHorizontalAct t w).val := by
  have hi := ((bookLevelInclusion_hasMFDerivAt (bookAuthorFullHorizontalAct t w)).comp t
    ((bookAuthorFullHorizontalTime_contMDiff w).mdifferentiable (by simp) t).hasMFDerivAt).mfderiv
  have ha := (bookAuthorFullHorizontalAmbient_time_hasFDerivAt w.val t).hasMFDerivAt.mfderiv
  change mfderiv IR IW (fun s : ℝ => bookAuthorFullHorizontalAmbient s w.val) t = _ at hi
  have H := congrArg (fun L : ℝ →L[ℝ] C2 => L 1) (hi.symm.trans ha)
  change bookLevelInclusionJet (bookAuthorFullHorizontalAct t w)
    (mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t (1 : ℝ)) =
    (1 : ℝ) • bookAuthorFullHorizontalVelocity (bookAuthorFullHorizontalAct t w).val at H
  simpa only [one_smul] using H

/-- The actual intrinsic generator of the new action, not an
assigned ambient vector. -/
def bookAuthorFullHorizontalField (w : BookAuthorIntervalLevel) : TangentSpace IZ w :=
  (show ℝ →L[ℝ] BookAuthorLevelModel from mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) 0) 1

theorem bookAuthorFullHorizontalField_inclusion (w : BookAuthorIntervalLevel) :
    bookLevelInclusionJet w (bookAuthorFullHorizontalField w) = bookAuthorFullHorizontalVelocity w.val := by
  have h := bookAuthorFullHorizontalAct_time_native_jet w 0
  rw [bookAuthorFullHorizontalAct_zero w] at h
  exact h

theorem bookAuthorFullHorizontalAct_time_isField (w : BookAuthorIntervalLevel) (t : ℝ) :
    mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t (1 : ℝ) =
      bookAuthorFullHorizontalField (bookAuthorFullHorizontalAct t w) := by
  apply bookLevelInclusionJet_injective (bookAuthorFullHorizontalAct t w)
  rw [bookAuthorFullHorizontalAct_time_native_jet,bookAuthorFullHorizontalField_inclusion]

/-- True native all-real-time orbit derivatives of the full action. -/
theorem bookAuthorFullHorizontalAct_time_hasMFDerivAt (w : BookAuthorIntervalLevel) (t : ℝ) :
    HasMFDerivAt IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t
      (ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorFullHorizontalField (bookAuthorFullHorizontalAct t w))) := by
  let L : ℝ →L[ℝ] BookAuthorLevelModel := mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t
  have H : L = (ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorFullHorizontalField (bookAuthorFullHorizontalAct t w)) :
      ℝ →L[ℝ] BookAuthorLevelModel) := by
    apply ContinuousLinearMap.ext
    intro s
    change L s = s • bookAuthorFullHorizontalField (bookAuthorFullHorizontalAct t w)
    rw [← bookAuthorFullHorizontalAct_time_isField w t]
    change L s = s • L 1
    calc
      L s = L (s • (1 : ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = s • L 1 := map_smul L s 1
  exact ((bookAuthorFullHorizontalTime_contMDiff w).mdifferentiable (by simp) t).hasMFDerivAt.congr_mfderiv H

/-- Cancellation is valid even for a zero pivot: no inverse radius or
open-density argument is involved. -/
theorem bookAuthorFullHorizontalVelocity_connection_zero (z : C2) :
    bookAuthorAmbientConnection z (bookAuthorFullHorizontalVelocity z) = 0 := by
  rw [bookAuthorAmbientConnection_eval,bookAuthorAmbientArea_standard]
  simp [bookAuthorFullHorizontalVelocity,bookAuthorFullHorizontalWeight_zero,bookAuthorFullHorizontalWeight_one,
    bookSpherePeriodRate,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
  ring

theorem bookAuthorFullHorizontalField_horizontal (w : BookAuthorIntervalLevel) :
    bookAuthorNativeConnection w (bookAuthorFullHorizontalField w) = 0 := by
  rw [bookAuthorNativeConnection,ContinuousLinearMap.comp_apply,bookAuthorFullHorizontalField_inclusion]
  exact bookAuthorFullHorizontalVelocity_connection_zero w.val

theorem bookAuthorFullHorizontalAct_time_horizontal (w : BookAuthorIntervalLevel) (t : ℝ) :
    bookAuthorNativeConnection (bookAuthorFullHorizontalAct t w)
      (mfderiv IR IZ (fun s : ℝ => bookAuthorFullHorizontalAct s w) t (1 : ℝ)) = 0 := by
  rw [bookAuthorFullHorizontalAct_time_isField]
  exact bookAuthorFullHorizontalField_horizontal _

#print axioms bookAuthorFullHorizontalAmbient_time_hasFDerivAt
#print axioms bookAuthorFullHorizontalAct_time_native_jet
#print axioms bookAuthorFullHorizontalField_inclusion
#print axioms bookAuthorFullHorizontalAct_time_isField
#print axioms bookAuthorFullHorizontalAct_time_hasMFDerivAt
#print axioms bookAuthorFullHorizontalVelocity_connection_zero
#print axioms bookAuthorFullHorizontalField_horizontal
#print axioms bookAuthorFullHorizontalAct_time_horizontal
end CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionJet
