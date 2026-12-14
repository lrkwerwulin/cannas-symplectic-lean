import CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
import CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint
import CannasHarness.Chapter29LiteralBookAuthorNativeConnection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2350000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorActualHorizontalLatitudeLift
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
open CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
open CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint
open CannasHarness.Chapter29LiteralBookAuthorAmbientConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

private theorem oneSlotClockArea (a : ℝ) (z : ℂ) :
    (conj z*(((a : ℂ)*bookSpherePeriodRate)*z)).im = (2*Real.pi*a)*Complex.normSq z := by
  have E : conj z*(((a : ℂ)*bookSpherePeriodRate)*z) =
      (Complex.normSq z : ℂ)*((a : ℂ)*bookSpherePeriodRate) := by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  have hR : ((a : ℂ)*bookSpherePeriodRate).im = a*(2*Real.pi) := by
    simp [bookSpherePeriodRate,Complex.mul_im,Complex.mul_re]
  rw [E,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hR]
  ring

/-- The original radii give the exact (1±h)/π square masses,
so the two opposed physical angular velocities cancel in Θ. -/
theorem bookAuthorLatitudeVelocity_connection_zero (w : bookAuthorNativeOpenBand) :
    let h := bookSphereHeight (bookAuthorNativeProjection w.val)
    bookAuthorAmbientConnection w.val.val (bookAuthorLatitudeVelocity h w.val.val) = 0 := by
  intro h
  have hh : h ∈ Ioo (-1 : ℝ) 1 := (bookAuthorNativeOpenBand_height_iff w.val).mp w.property
  have h₀ := bookAuthorCollarAmbientRadius_reads_actual_norm false w.val
  have h₁ := bookAuthorCollarAmbientRadius_reads_actual_norm true w.val
  change ‖w.val.val 0‖ = Real.sqrt ((1+h)/Real.pi) at h₀
  change ‖w.val.val 1‖ = Real.sqrt ((1-h)/Real.pi) at h₁
  have n₀ : Complex.normSq (w.val.val 0) = (1+h)/Real.pi := by
    rw [Complex.normSq_eq_norm_sq,h₀,Real.sq_sqrt (div_nonneg (by linarith [hh.1]) Real.pi_pos.le)]
  have n₁ : Complex.normSq (w.val.val 1) = (1-h)/Real.pi := by
    rw [Complex.normSq_eq_norm_sq,h₁,Real.sq_sqrt (div_nonneg (by linarith [hh.2]) Real.pi_pos.le)]
  rw [bookAuthorAmbientConnection_eval,bookAuthorAmbientArea,bookAuthorHermitian,Complex.add_im,
    bookAuthorLatitudeVelocity_zero,bookAuthorLatitudeVelocity_one,oneSlotClockArea,oneSlotClockArea,n₀,n₁]
  change (1/4 : ℝ)*((2*Real.pi*((h-1)/2))*((1+h)/Real.pi) +
    (2*Real.pi*((1+h)/2))*((1-h)/Real.pi)) = 0
  field_simp [Real.pi_ne_zero]
  ring

/-- Actual native horizontality at *every real time* of the lifted
original latitude, tested by the unchanged original period-one connection. -/
theorem bookAuthorLatitudeLiftAt_horizontal (w : bookAuthorNativeOpenBand) (t : ℝ) :
    bookAuthorNativeConnection (bookAuthorLatitudeLiftAt w t).val
      (mfderiv IR IZ (fun s : ℝ => (bookAuthorLatitudeLiftAt w s).val) t (1 : ℝ)) = 0 := by
  let q := (bookAuthorNativePhaseHeightCollar false).symm w
  let W := bookAuthorNativePhaseHeightCollar false (bookAuthorLatitudeClockInput false q t)
  have ht : bookSphereHeight (bookAuthorNativeProjection W.val) = q.2.2.val :=
    bookAuthorNativePhaseHeightCollar_height false (bookAuthorLatitudeClockInput false q t)
  change bookAuthorNativeConnection (bookAuthorLatitudeLiftInChart false q t)
    (mfderiv IR IZ (bookAuthorLatitudeLiftInChart false q) t (1 : ℝ)) = 0
  rw [bookAuthorNativeConnection,ContinuousLinearMap.comp_apply,bookAuthorLatitudeLiftNorth_native_jet q t]
  change bookAuthorAmbientConnection W.val.val (bookAuthorLatitudeVelocity q.2.2.val W.val.val) = 0
  rw [← ht]
  exact bookAuthorLatitudeVelocity_connection_zero W

/-- A smooth lift of the true physical period-one latitude through
each actual initial point over the open band, with its genuine θ=0 jet. -/
theorem bookAuthorActualHorizontalLatitudeLift (w : bookAuthorNativeOpenBand) :
    ∃ g : ℝ → BookAuthorIntervalLevel, g 0 = w.val ∧ ContMDiff IR IZ ∞ g ∧
      (∀ t : ℝ, bookAuthorNativeProjection (g t) =
        bookSphereRealRotation t (bookAuthorNativeProjection w.val)) ∧
      ∀ t : ℝ, bookAuthorNativeConnection (g t) (mfderiv IR IZ g t (1 : ℝ)) = 0 :=
  ⟨fun t => (bookAuthorLatitudeLiftAt w t).val,
    congrArg Subtype.val (bookAuthorLatitudeLiftAt_start w),bookAuthorLatitudeLiftAt_contMDiff_original w,
    bookAuthorLatitudeLiftAt_actual_rotation w,bookAuthorLatitudeLiftAt_horizontal w⟩

#print axioms bookAuthorLatitudeVelocity_connection_zero
#print axioms bookAuthorLatitudeLiftAt_horizontal
#print axioms bookAuthorActualHorizontalLatitudeLift
end CannasHarness.Chapter29LiteralBookAuthorActualHorizontalLatitudeLift
