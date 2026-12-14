import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 220000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local notation "IT" => ModelWithCorners.prod IR IZ
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

theorem bookAuthorFullHorizontalWeight_contDiff (j : Fin 2) :
    ContDiff ℝ ∞ (fun z : C2 => bookAuthorFullHorizontalWeight z j) := by
  by_cases hj : j = 0
  · simp only [bookAuthorFullHorizontalWeight,hj,if_true]
    exact contDiff_const.mul (bookComplexNormSq_contDiff.comp (bookAuthorSlot 1).contDiff)
  · simp only [bookAuthorFullHorizontalWeight,hj,if_false]
    exact contDiff_const.mul (bookComplexNormSq_contDiff.comp (bookAuthorSlot 0).contDiff)

theorem bookAuthorFullHorizontalAmbient_joint_contDiff :
    ContDiff ℝ ∞ (fun q : ℝ × C2 => bookAuthorFullHorizontalAmbient q.1 q.2) := by
  apply contDiff_pi.mpr
  intro j
  have ha : ContDiff ℝ ∞ (fun q : ℝ × C2 => bookAuthorFullHorizontalWeight q.2 j*q.1) :=
    ((bookAuthorFullHorizontalWeight_contDiff j).comp contDiff_snd).mul contDiff_fst
  change ContDiff ℝ ∞ (fun q : ℝ × C2 =>
    P (bookAuthorFullHorizontalWeight q.2 j*q.1)*q.2 j)
  exact ((bookSpherePoleCharacter_contDiff false).comp ha).mul ((bookAuthorSlot j).contDiff.comp contDiff_snd)

private theorem fullHorizontalInput_contMDiff :
    ContMDiff IT 𝓘(ℝ,ℝ × C2) ∞ (fun q : ℝ × BookAuthorIntervalLevel => (q.1,q.2.val)) := by
  have h₀ : ContMDiff IT IR ∞ (Prod.fst : ℝ × BookAuthorIntervalLevel → ℝ) := contMDiff_fst
  have h₁ : ContMDiff IT IW ∞ (fun q : ℝ × BookAuthorIntervalLevel => q.2.val) :=
    bookAuthorLevel_inclusion_contMDiff.comp contMDiff_snd
  exact h₀.prodMk_space h₁

private theorem fullHorizontalAmbient_contMDiff :
    ContMDiff 𝓘(ℝ,ℝ × C2) IW ∞ (fun q : ℝ × C2 => bookAuthorFullHorizontalAmbient q.1 q.2) :=
  bookAuthorFullHorizontalAmbient_joint_contDiff.contMDiff

private theorem fullHorizontalAmbientLift_contMDiff :
    ContMDiff IT IW ∞ (fun q : ℝ × BookAuthorIntervalLevel => bookAuthorFullHorizontalAmbient q.1 q.2.val) := by
  change ContMDiff IT IW ∞ ((fun q : ℝ × C2 => bookAuthorFullHorizontalAmbient q.1 q.2) ∘
    (fun q : ℝ × BookAuthorIntervalLevel => (q.1,q.2.val)))
  exact ContMDiff.comp (I := IT) (I' := 𝓘(ℝ,ℝ × C2)) (I'' := IW)
    fullHorizontalAmbient_contMDiff fullHorizontalInput_contMDiff

/-- Joint smoothness on the entire original native author level,
using its unchanged regular-level atlas and no open-band hypothesis. -/
theorem bookAuthorFullHorizontalAct_joint_contMDiff :
    ContMDiff IT IZ ∞ (fun q : ℝ × BookAuthorIntervalLevel => bookAuthorFullHorizontalAct q.1 q.2) := by
  intro q
  refine (bookAuthorLevel_corestrict_contMDiffAt IT
    (fun x : ℝ × BookAuthorIntervalLevel => bookAuthorFullHorizontalAct x.1 x.2) q).mpr ?_
  change ContMDiffAt IT IW ∞ (fun x : ℝ × BookAuthorIntervalLevel =>
    bookAuthorFullHorizontalAmbient x.1 x.2.val) q
  exact fullHorizontalAmbientLift_contMDiff.contMDiffAt

theorem bookAuthorFullHorizontalTime_contMDiff (w : BookAuthorIntervalLevel) :
    ContMDiff IR IZ ∞ (fun t : ℝ => bookAuthorFullHorizontalAct t w) := by
  have H : ContMDiff IR IT ∞ (fun t : ℝ => (t,w)) := contMDiff_id.prodMk contMDiff_const
  change ContMDiff IR IZ ∞ ((fun q : ℝ × BookAuthorIntervalLevel => bookAuthorFullHorizontalAct q.1 q.2) ∘
    (fun t : ℝ => (t,w)))
  exact ContMDiff.comp (I := IR) (I' := IT) (I'' := IZ) bookAuthorFullHorizontalAct_joint_contMDiff H

#print axioms bookAuthorFullHorizontalWeight_contDiff
#print axioms bookAuthorFullHorizontalAmbient_joint_contDiff
#print axioms bookAuthorFullHorizontalAct_joint_contMDiff
#print axioms bookAuthorFullHorizontalTime_contMDiff
end CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionSmooth
