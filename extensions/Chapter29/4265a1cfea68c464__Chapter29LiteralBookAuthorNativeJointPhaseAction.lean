import CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
import CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2050000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IW" => 𝓘(ℝ,C2)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IPZ" => ModelWithCorners.prod IR IZ
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- Joint C∞ regularity on the actual phase and level manifolds,
by the ambient scalar multiplication and the actual level charts. -/
theorem bookAuthorNativeDiagonalAct_joint_contMDiff :
    ContMDiff IPZ IZ ∞ (fun q : BookUnitPhase × BookAuthorIntervalLevel => bookAuthorNativeDiagonalAct q.1 q.2) := by
  have hu : ContMDiff IPZ IC ∞ (fun q : BookUnitPhase × BookAuthorIntervalLevel => q.1.val) :=
    bookNativeUnitPhase_val_contMDiff.comp contMDiff_fst
  have hw : ContMDiff IPZ IW ∞ (fun q : BookUnitPhase × BookAuthorIntervalLevel => q.2.val) :=
    bookAuthorLevel_inclusion_contMDiff.comp contMDiff_snd
  have hs : ContDiff ℝ ∞ (fun q : ℂ × C2 => q.1 • q.2) := contDiff_fst.smul contDiff_snd
  have hF : ContMDiff IPZ IW ∞ (fun q : BookUnitPhase × BookAuthorIntervalLevel => q.1.val • q.2.val) :=
    hs.contMDiff.comp (hu.prodMk_space hw)
  intro q
  exact (bookAuthorLevel_corestrict_contMDiffAt IPZ
    (fun p : BookUnitPhase × BookAuthorIntervalLevel => bookAuthorNativeDiagonalAct p.1 p.2) q).mpr
      hF.contMDiffAt

theorem bookAuthorNativeDiagonalOrbitMap_contMDiff (w : BookAuthorIntervalLevel) :
    ContMDiff IR IZ ∞ (fun u : BookUnitPhase => bookAuthorNativeDiagonalAct u w) :=
  bookAuthorNativeDiagonalAct_joint_contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

theorem bookAuthorNativePhysicalPeriodClock_contMDiff : ContMDiff IR IR ∞ bookSpherePeriodPhase := by
  have h : bookSpherePeriodPhase = bookUnitize ∘ bookSpherePoleCharacter false :=
    funext (fun t => (bookUnitize_of_unit (bookSpherePeriodPhase t)).symm)
  rw [h]
  intro t
  exact (bookNativeUnitize_contMDiffAt (bookSpherePoleCharacter false t) (phaseClock_ne_zero t)).comp t
    (bookSpherePoleCharacter_contDiff false).contMDiff.contMDiffAt

def bookAuthorNativeDiagonalTimeOrbit (w : BookAuthorIntervalLevel) (t : ℝ) : BookAuthorIntervalLevel :=
  bookAuthorNativeDiagonalAct (bookSpherePeriodPhase t) w

theorem bookAuthorNativeDiagonalTimeOrbit_contMDiff (w : BookAuthorIntervalLevel) :
    ContMDiff IR IZ ∞ (bookAuthorNativeDiagonalTimeOrbit w) :=
  (bookAuthorNativeDiagonalOrbitMap_contMDiff w).comp bookAuthorNativePhysicalPeriodClock_contMDiff

theorem bookAuthorNativeDiagonalTimeOrbit_zero (w : BookAuthorIntervalLevel) :
    bookAuthorNativeDiagonalTimeOrbit w 0 = w :=
  bookAuthorNativeDiagonalAct_one w

#print axioms bookAuthorNativeDiagonalAct_joint_contMDiff
#print axioms bookAuthorNativeDiagonalOrbitMap_contMDiff
#print axioms bookAuthorNativePhysicalPeriodClock_contMDiff
#print axioms bookAuthorNativeDiagonalTimeOrbit_contMDiff
#print axioms bookAuthorNativeDiagonalTimeOrbit_zero
end CannasHarness.Chapter29LiteralBookAuthorNativeJointPhaseAction
