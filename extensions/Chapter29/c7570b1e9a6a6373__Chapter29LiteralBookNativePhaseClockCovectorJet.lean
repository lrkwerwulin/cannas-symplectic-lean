import CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2050000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookNativePhaseClockCovectorJet
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace

/-- Actual native clock derivative followed by the unchanged inclusion
in ℂ, at every real clock origin, not only at the identity. -/
theorem bookNativePhaseClock_inclusion_jet (t s : ℝ) :
    (show ℂ from mfderiv IR IC (Subtype.val : BookUnitPhase → ℂ) (bookSpherePeriodPhase t)
      (mfderiv IR IR bookSpherePeriodPhase t s)) = (s : ℂ)*(P t*bookSpherePeriodRate) := by
  have hp := ((bookAuthorNativePhysicalPeriodClock_contMDiff.mdifferentiable (by simp)) t).hasMFDerivAt
  have hv := ((bookNativeUnitPhase_val_contMDiff.mdifferentiable (by simp))
    (bookSpherePeriodPhase t)).hasMFDerivAt
  have H := (hv.comp t hp).mfderiv
  have D := (bookSpherePoleCharacter_hasDerivAt false t).hasFDerivAt.hasMFDerivAt.mfderiv
  change mfderiv IR IC ((Subtype.val : BookUnitPhase → ℂ) ∘ bookSpherePeriodPhase) t = _ at D
  have h := congrArg (fun L : ℝ →L[ℝ] ℂ => L s) (H.symm.trans D)
  change _ = s • (P t*bookSpherePeriodRate) at h
  exact h

/-- The literal native angular covector pulls back to the differential
of the actual period-one real clock with coefficient +1 everywhere. -/
theorem bookNativePhasePeriodCovector_clock (t s : ℝ) :
    bookNativePhasePeriodCovector (bookSpherePeriodPhase t)
      (mfderiv IR IR bookSpherePeriodPhase t s) = s := by
  rw [bookNativePhasePeriodCovector_eval,bookNativePhaseClock_inclusion_jet]
  have hU : conj (P t)*P t = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,bookPhase_normSq,Complex.ofReal_one]
  have hP : conj (P t)*((s : ℂ)*(P t*bookSpherePeriodRate)) = (s : ℂ)*bookSpherePeriodRate := by
    calc
      _ = (conj (P t)*P t)*((s : ℂ)*bookSpherePeriodRate) := by ring
      _ = _ := by rw [hU,one_mul]
  have hR : ((s : ℂ)*bookSpherePeriodRate).im = s*(2*Real.pi) := by
    simp [bookSpherePeriodRate,Complex.mul_im,Complex.mul_re]
  change (2*Real.pi)⁻¹*(conj (P t)*((s : ℂ)*(P t*bookSpherePeriodRate))).im = s
  rw [hP,hR]
  field_simp [Real.pi_ne_zero]

#print axioms bookNativePhaseClock_inclusion_jet
#print axioms bookNativePhasePeriodCovector_clock
end CannasHarness.Chapter29LiteralBookNativePhaseClockCovectorJet
