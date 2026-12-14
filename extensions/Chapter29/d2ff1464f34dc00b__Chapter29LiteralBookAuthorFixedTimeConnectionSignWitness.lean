import CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionPullback
import CannasHarness.Chapter29LiteralBookSphereBandClockJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionSignWitness
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph
open CannasHarness.Chapter29LiteralBookSphereBandClockJets
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightPhaseGauge
open CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionPullback

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IE" => 𝓘(ℝ,ℝ × ℝ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- At each actual interior level point there is an original native
direction of precisely unit increasing physical height. -/
theorem bookAuthorPhysicalHeight_has_unit_tangent (w : BookAuthorIntervalLevel)
    (hw : bookAuthorPhysicalHeight w ∈ Ioo (-1 : ℝ) 1) :
    ∃ v : TangentSpace IZ w, bookAuthorPhysicalHeightOneForm w v = (1 : ℝ) := by
  let p : BookOpenSphereBand := ⟨bookAuthorNativeProjection w,hw⟩
  obtain ⟨⟨u,h⟩,hU⟩ := bookOpenSphereBandDiffeomorph.surjective p
  obtain ⟨t,rfl⟩ := phaseClock_surjective u
  let q : ℝ × ℝ := (t,h.val)
  have hq : q ∈ bookLiteralClockDomain := h.property
  have hp : bookLiteralSphereClock q = bookAuthorNativeProjection w :=
    (bookLiteralSphereClock_original q hq).trans (congrArg Subtype.val hU)
  let b : TangentSpace IS (bookAuthorNativeProjection w) :=
    mfderiv IE IS bookLiteralSphereClock q ((0,1) : ℝ × ℝ)
  obtain ⟨v,hv⟩ := bookAuthorNativeProjection_mfderiv_surjective w b
  refine ⟨v,?_⟩
  have H : (mfderiv IS IR bookSphereHeight (bookAuthorNativeProjection w)
      (mfderiv IZ IS bookAuthorNativeProjection w v) : ℝ) = (1 : ℝ) := by
    rw [hv,← hp]
    exact bookLiteralSphereClock_heightJet q hq ((0,1) : ℝ × ℝ)
  exact (bookAuthorPhysicalHeight_mfderiv w v).trans H

/-- A genuine physical direction certifies the sign, not simply
a hypothetical tangent on a proxy product. -/
theorem bookAuthorFullHorizontalAct_connection_unit_height (t : ℝ) (w : BookAuthorIntervalLevel)
    (hw : bookAuthorPhysicalHeight w ∈ Ioo (-1 : ℝ) 1) :
    ∃ v : TangentSpace IZ w, bookAuthorPhysicalHeightOneForm w v = (1 : ℝ) ∧
      bookAuthorFullHorizontalConnectionPullback t w v - bookAuthorNativeConnection w v = t/2 := by
  obtain ⟨v,hv⟩ := bookAuthorPhysicalHeight_has_unit_tangent w hw
  refine ⟨v,hv,?_⟩
  have H := bookAuthorFullHorizontalAct_connection_eval t w v
  change _ = bookAuthorNativeConnection w v + (t/2)*bookAuthorPhysicalHeightOneForm w v at H
  rw [hv,mul_one] at H
  change bookAuthorNativeConnection _ (mfderiv IZ IZ _ w v) - bookAuthorNativeConnection w v = _
  rw [H,add_sub_cancel_left]

/-- In the regular band the genuine fixed-time transport preserves
Θ at a point exactly for zero time, despite each trajectory being
Θ-horizontal. -/
theorem bookAuthorFullHorizontalAct_connection_fixed_iff_regular (t : ℝ) (w : BookAuthorIntervalLevel)
    (hw : bookAuthorPhysicalHeight w ∈ Ioo (-1 : ℝ) 1) :
    bookAuthorFullHorizontalConnectionPullback t w = bookAuthorNativeConnection w ↔ t = 0 := by
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := bookAuthorFullHorizontalAct_connection_unit_height t w hw
    rw [h,sub_self] at hv
    linarith
  · rintro rfl
    rw [bookAuthorFullHorizontalAct_connection,zero_div,zero_smul,add_zero]

#print axioms bookAuthorPhysicalHeight_has_unit_tangent
#print axioms bookAuthorFullHorizontalAct_connection_unit_height
#print axioms bookAuthorFullHorizontalAct_connection_fixed_iff_regular
end CannasHarness.Chapter29LiteralBookAuthorFixedTimeConnectionSignWitness
