import CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
import CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
open CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
open CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem bookAuthorScaledLatitudeClock_hasDerivAt (a t : ℝ) :
    HasDerivAt (fun s : ℝ => P (a*s)) (((a : ℂ)*bookSpherePeriodRate)*P (a*t)) t := by
  have hlin : HasDerivAt (fun s : ℝ => a*s) a t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul a
  have H := (bookSpherePoleCharacter_hasDerivAt false (a*t)).scomp t hlin
  have hv : a • (bookSpherePoleCharacter false (a*t) * bookSphereRateInPoleChart false) =
      ((a : ℂ)*bookSpherePeriodRate)*P (a*t) := by
    change (a : ℂ)*(P (a*t)*bookSpherePeriodRate) = _
    ring
  rw [← hv]
  exact H

/-- The two literal ambient slots of the chosen path rotate with
calibrated rates (h−1)/2 and (1+h)/2 about the same initial point. -/
theorem bookAuthorLatitudeLiftNorth_ambient_slots (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    let w := (bookAuthorNativePhaseHeightCollar false q).val
    let z := bookAuthorLatitudeLiftInChart false q t
    z.val 0 = P (bookAuthorLatitudePivotSpeed false q.2.2.val*t)*w.val 0 ∧
    z.val 1 = P (bookAuthorLatitudePivotSpeed true q.2.2.val*t)*w.val 1 := by
  intro w z
  have H := bookAuthorNativePhaseHeightCollar_ambientNorth (bookAuthorLatitudeClockInput false q t)
  have H₀ := bookAuthorNativePhaseHeightCollar_ambientNorth q
  let r₀ := Real.sqrt ((1+q.2.2.val)/Real.pi)
  let r₁ := Real.sqrt ((1-q.2.2.val)/Real.pi)
  refine ⟨?_,?_⟩
  · rw [show z.val 0 = _ from H.1,H₀.1]
    change (P _ * q.1.val) * (r₀ : ℂ) = P _ * (q.1.val * (r₀ : ℂ))
    exact mul_assoc _ _ _
  · rw [show z.val 1 = _ from H.2,H₀.2]
    have h₁ : P (bookAuthorLatitudePivotSpeed true q.2.2.val*t) =
        P (bookAuthorLatitudePivotSpeed false q.2.2.val*t) * P t := by
      rw [← bookAuthorLatitudePivotSpeed_south_north,add_mul,one_mul,phaseClock_add]
    rw [h₁]
    change (P _ * q.1.val) * (P t * q.2.1.val) * (r₁ : ℂ) =
      (P _ * P t) * (q.1.val*q.2.1.val*(r₁ : ℂ))
    ring

def bookAuthorLatitudeVelocity (h : ℝ) (z : C2) : C2 :=
  fun j => (((bookAuthorLatitudePivotSpeed (decide (j = (1 : Fin 2))) h : ℝ) : ℂ) * bookSpherePeriodRate) * z j

theorem bookAuthorLatitudeVelocity_zero (h : ℝ) (z : C2) :
    bookAuthorLatitudeVelocity h z 0 =
      ((bookAuthorLatitudePivotSpeed false h : ℂ)*bookSpherePeriodRate)*z 0 := by
  simp [bookAuthorLatitudeVelocity]

theorem bookAuthorLatitudeVelocity_one (h : ℝ) (z : C2) :
    bookAuthorLatitudeVelocity h z 1 =
      ((bookAuthorLatitudePivotSpeed true h : ℂ)*bookSpherePeriodRate)*z 1 := by
  simp [bookAuthorLatitudeVelocity]

theorem bookAuthorLatitudeLiftNorth_hasFDerivAt (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    HasFDerivAt (fun s : ℝ => (bookAuthorLatitudeLiftInChart false q s).val)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (bookAuthorLatitudeVelocity q.2.2.val (bookAuthorLatitudeLiftInChart false q t).val)) t := by
  let w := (bookAuthorNativePhaseHeightCollar false q).val
  apply hasFDerivAt_pi'.mpr
  intro j
  fin_cases j
  · have hf : (fun s : ℝ => (bookAuthorLatitudeLiftInChart false q s).val 0) =
        fun s => P (bookAuthorLatitudePivotSpeed false q.2.2.val*s)*w.val 0 :=
      funext fun s => (bookAuthorLatitudeLiftNorth_ambient_slots q s).1
    change HasFDerivAt (fun x : ℝ => (bookAuthorLatitudeLiftInChart false q x).val 0)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (bookAuthorLatitudeVelocity q.2.2.val (bookAuthorLatitudeLiftInChart false q t).val 0)) t
    rw [hf,bookAuthorLatitudeVelocity_zero,(bookAuthorLatitudeLiftNorth_ambient_slots q t).1,← mul_assoc]
    exact ((bookAuthorScaledLatitudeClock_hasDerivAt _ t).mul_const _).hasFDerivAt
  · have hf : (fun s : ℝ => (bookAuthorLatitudeLiftInChart false q s).val 1) =
        fun s => P (bookAuthorLatitudePivotSpeed true q.2.2.val*s)*w.val 1 :=
      funext fun s => (bookAuthorLatitudeLiftNorth_ambient_slots q s).2
    change HasFDerivAt (fun x : ℝ => (bookAuthorLatitudeLiftInChart false q x).val 1)
      (ContinuousLinearMap.toSpanSingleton ℝ
        (bookAuthorLatitudeVelocity q.2.2.val (bookAuthorLatitudeLiftInChart false q t).val 1)) t
    rw [hf,bookAuthorLatitudeVelocity_one,(bookAuthorLatitudeLiftNorth_ambient_slots q t).2,← mul_assoc]
    exact ((bookAuthorScaledLatitudeClock_hasDerivAt _ t).mul_const _).hasFDerivAt

/-- Compare the genuine native derivative of the original level curve
with the literal differentiated ambient slots at every real time. -/
theorem bookAuthorLatitudeLiftNorth_native_jet (q : BookAuthorPhaseHeightCollar) (t : ℝ) :
    bookLevelInclusionJet (bookAuthorLatitudeLiftInChart false q t)
      (mfderiv IR IZ (bookAuthorLatitudeLiftInChart false q) t (1 : ℝ)) =
    bookAuthorLatitudeVelocity q.2.2.val (bookAuthorLatitudeLiftInChart false q t).val := by
  have hi := ((bookLevelInclusion_hasMFDerivAt (bookAuthorLatitudeLiftInChart false q t)).comp t
    ((bookAuthorLatitudeLiftInChart_contMDiff false q).mdifferentiable (by simp) t).hasMFDerivAt).mfderiv
  have ha := (bookAuthorLatitudeLiftNorth_hasFDerivAt q t).hasMFDerivAt.mfderiv
  change mfderiv IR IW (fun s : ℝ => (bookAuthorLatitudeLiftInChart false q s).val) t = _ at hi
  have H := congrArg (fun L : ℝ →L[ℝ] C2 => L 1) (hi.symm.trans ha)
  change bookLevelInclusionJet (bookAuthorLatitudeLiftInChart false q t)
    (mfderiv IR IZ (bookAuthorLatitudeLiftInChart false q) t (1 : ℝ)) =
    (1 : ℝ) • bookAuthorLatitudeVelocity q.2.2.val (bookAuthorLatitudeLiftInChart false q t).val at H
  simpa only [one_smul] using H

#print axioms bookAuthorScaledLatitudeClock_hasDerivAt
#print axioms bookAuthorLatitudeLiftNorth_ambient_slots
#print axioms bookAuthorLatitudeVelocity_zero
#print axioms bookAuthorLatitudeVelocity_one
#print axioms bookAuthorLatitudeLiftNorth_hasFDerivAt
#print axioms bookAuthorLatitudeLiftNorth_native_jet
end CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
