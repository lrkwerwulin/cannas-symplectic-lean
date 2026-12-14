import CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeOrbitPhaseDerivative
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

private theorem authorIdentityPhaseTurn (u : BookUnitPhase) : phaseChartTurn false u = u := by
  apply Subtype.ext
  change (1 : ℂ) * u.val = u.val
  exact one_mul _

/-- The differentiated period-one clock is exactly the identity in
the actual phase atlas at phase 1, not an arbitrary tangent rescaling. -/
theorem bookAuthorNativePhysicalPeriodClock_mfderiv_zero :
    mfderiv IR IR bookSpherePeriodPhase (0 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
  classical
  let e := bookPhaseClockChart false
  have hs : bookSpherePeriodPhase 0 ∈ e.source := by
    change (phaseChartTurn false (bookSpherePeriodPhase 0)).val ≠ -1
    rw [authorIdentityPhaseTurn]
    change bookSpherePoleCharacter false 0 ≠ -1
    rw [bookSpherePoleCharacter_zero]
    norm_num
  have hchart : chartAt ℝ (bookSpherePeriodPhase 0) = e := by
    change (if bookSpherePeriodPhase 0 ∈ e.source then e else bookPhaseClockChart true) = e
    rw [if_pos hs]
  have hloc : (fun t : ℝ => e (bookSpherePeriodPhase t)) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1/2)]
      with t ht
    change phaseClockReadout (phaseChartTurn false (bookSpherePeriodPhase t)) = t
    rw [authorIdentityPhaseTurn]
    exact phaseClockReadout_inverse t ht
  have hD := (bookAuthorNativePhysicalPeriodClock_contMDiff.mdifferentiable (by simp)) (0 : ℝ)
  rw [mfderiv,if_pos hD]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe,hchart,
    modelWithCornersSelf_coe,PartialEquiv.refl_coe,Function.id_comp,range_id,fderivWithin_univ]
  change fderiv ℝ (fun t : ℝ => e (bookSpherePeriodPhase t)) 0 = _
  rw [hloc.fderiv_eq,fderiv_id]

def bookAuthorNativeDiagonalPhaseDerivative (w : BookAuthorIntervalLevel) :
    TangentSpace IR (bookSpherePeriodPhase 0) →L[ℝ] TangentSpace IZ w :=
  mfderiv IR IZ (fun u : BookUnitPhase => bookAuthorNativeDiagonalAct u w) (bookSpherePeriodPhase 0)

/-- The real native differential of the phase orbit map through the
point is exactly the period-one generator with its actual clock. -/
theorem bookAuthorNativeDiagonalPhaseDerivative_eq (w : BookAuthorIntervalLevel) :
    bookAuthorNativeDiagonalPhaseDerivative w =
      ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorIntrinsicDiagonalGenerator w) := by
  have hP := (bookAuthorNativePhysicalPeriodClock_contMDiff.mdifferentiable (by simp)) (0 : ℝ)
  have hO := ((bookAuthorNativeDiagonalOrbitMap_contMDiff w).mdifferentiable (by simp)) (bookSpherePeriodPhase 0)
  have h := mfderiv_comp (0 : ℝ) hO hP
  let T : ℝ →L[ℝ] BookAuthorLevelModel := mfderiv IR IZ (bookAuthorNativeDiagonalTimeOrbit w) 0
  let D : ℝ →L[ℝ] BookAuthorLevelModel := bookAuthorNativeDiagonalPhaseDerivative w
  let P₀ : ℝ →L[ℝ] ℝ := mfderiv IR IR bookSpherePeriodPhase 0
  have hTD : T = D.comp P₀ := h
  have hP₀ : P₀ = ContinuousLinearMap.id ℝ ℝ := bookAuthorNativePhysicalPeriodClock_mfderiv_zero
  rw [hP₀,ContinuousLinearMap.comp_id] at hTD
  exact hTD.symm.trans (bookAuthorNativeDiagonalTimeOrbit_mfderiv_zero w)

theorem bookAuthorNativeDiagonalPhaseDerivative_eval (w : BookAuthorIntervalLevel) (t : ℝ) :
    bookAuthorNativeDiagonalPhaseDerivative w t = t • bookAuthorIntrinsicDiagonalGenerator w := by
  rw [bookAuthorNativeDiagonalPhaseDerivative_eq]
  rfl

theorem bookAuthorNativeDiagonalPhaseDerivative_injective (w : BookAuthorIntervalLevel) :
    Injective (bookAuthorNativeDiagonalPhaseDerivative w) := by
  intro t s h
  apply smul_left_injective ℝ (bookAuthorIntrinsicDiagonalGenerator_ne_zero w)
  simpa only [bookAuthorNativeDiagonalPhaseDerivative_eval] using h

theorem bookAuthorNativeDiagonalPhaseDerivative_range (w : BookAuthorIntervalLevel) :
    (bookAuthorNativeDiagonalPhaseDerivative w).range =
      (mfderiv IZ IS bookAuthorNativeProjection w).ker := by
  ext v
  change (∃ t : ℝ, bookAuthorNativeDiagonalPhaseDerivative w t = v) ↔
    mfderiv IZ IS bookAuthorNativeProjection w v = 0
  rw [bookAuthorNativeProjection_kernel_iff_intrinsic_action]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,ht.symm.trans (bookAuthorNativeDiagonalPhaseDerivative_eval w t)⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,(bookAuthorNativeDiagonalPhaseDerivative_eval w t).trans ht.symm⟩

#print axioms bookAuthorNativePhysicalPeriodClock_mfderiv_zero
#print axioms bookAuthorNativeDiagonalPhaseDerivative_eq
#print axioms bookAuthorNativeDiagonalPhaseDerivative_eval
#print axioms bookAuthorNativeDiagonalPhaseDerivative_injective
#print axioms bookAuthorNativeDiagonalPhaseDerivative_range
end CannasHarness.Chapter29LiteralBookAuthorNativeOrbitPhaseDerivative
