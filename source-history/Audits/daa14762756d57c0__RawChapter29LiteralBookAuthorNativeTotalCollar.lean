import CannasHarness.Chapter29LiteralBookAuthorCollarMatchesDiskSeam

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.RawChapter29LiteralBookAuthorNativeTotalCollar
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching
open CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
open CannasHarness.Chapter29LiteralBookAuthorCollarMatchesDiskSeam

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IRR" => ModelWithCorners.prod IR IR
local notation "IP" => ModelWithCorners.prod IR IRR
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem rawActualBandPivots (w : BookAuthorIntervalLevel) :
    w ∈ bookAuthorNativeOpenBand ↔ w.val 0 ≠ 0 ∧ w.val 1 ≠ 0 :=
  bookAuthorNativeOpenBand_mem_iff w

theorem rawOriginalCollarBothDirections (b : Bool) :
    ContMDiff IP IZ ∞ (bookAuthorNativePhaseHeightCollar b) ∧
      ContMDiff IZ IP ∞ (bookAuthorNativePhaseHeightCollar b).symm :=
  ⟨(bookAuthorNativePhaseHeightCollar b).contMDiff,(bookAuthorNativePhaseHeightCollar b).symm.contMDiff⟩

theorem rawActualProjectionAndHeight (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorNativeProjection (bookAuthorNativePhaseHeightCollar b q).val = (bookOpenBandLatitude q.2).val ∧
      bookSphereHeight (bookAuthorNativeProjection (bookAuthorNativePhaseHeightCollar b q).val) = q.2.2.val :=
  ⟨bookAuthorNativePhaseHeightCollar_projection b q,bookAuthorNativePhaseHeightCollar_height b q⟩

theorem rawNorthernOriginalSlots (v u : BookUnitPhase) (h : BookOpenHeight) :
    (bookAuthorNativePhaseHeightCollar false (v,u,h)).val.val 0 =
      v.val * (Real.sqrt ((1+h.val)/Real.pi) : ℂ) ∧
    (bookAuthorNativePhaseHeightCollar false (v,u,h)).val.val 1 =
      v.val * u.val * (Real.sqrt ((1-h.val)/Real.pi) : ℂ) :=
  bookAuthorNativePhaseHeightCollar_ambientNorth (v,u,h)

theorem rawSouthernOriginalSlots (v u : BookUnitPhase) (h : BookOpenHeight) :
    (bookAuthorNativePhaseHeightCollar true (v,u,h)).val.val 0 =
      v.val * conj u.val * (Real.sqrt ((1+h.val)/Real.pi) : ℂ) ∧
    (bookAuthorNativePhaseHeightCollar true (v,u,h)).val.val 1 =
      v.val * (Real.sqrt ((1-h.val)/Real.pi) : ℂ) :=
  bookAuthorNativePhaseHeightCollar_ambientSouth (v,u,h)

theorem rawFullHeightPeriodOneSwitch (b : Bool) (v : BookUnitPhase) (t : ℝ) (h : BookOpenHeight) :
    bookAuthorNativePhaseHeightCollar (!b)
      (bookGeometricPhaseProduct v (bookSpherePeriodPhase (if b then -t else t)),bookSpherePeriodPhase t,h) =
      bookAuthorNativePhaseHeightCollar b (v,bookSpherePeriodPhase t,h) := by
  rw [← bookAuthorCollarSignedPhase_clock b t]
  exact bookAuthorNativeCollarChange_same_original b (v,bookSpherePeriodPhase t,h)

theorem rawSwitchSmoothInverse (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    ContMDiff IP IP ∞ (bookAuthorNativeCollarChange b) ∧
      ContMDiff IP IP ∞ (bookAuthorNativeCollarChange (!b)) ∧
      (bookAuthorNativeCollarOverlapDiffeomorph b).symm q = bookAuthorNativeCollarChange (!b) q :=
  ⟨bookAuthorNativeCollarChange_contMDiff b,bookAuthorNativeCollarChange_contMDiff (!b),
    bookAuthorNativeCollarOverlapDiffeomorph_inverse_formula b q⟩

theorem rawActualDiskSeamGluing (q : BookAuthorPhaseHeightCollar) (hzero : q.2.2.val = 0) :
    bookAuthorCollarDiskClass false q hzero.ge =
      bookAuthorCollarDiskClass true (bookAuthorNativeCollarChange false q) hzero.le :=
  bookAuthorNativeCollar_agreesOnDiskSeam q hzero

theorem rawOriginalDiagonalPeriod (b : Bool) (v u : BookUnitPhase) (t : ℝ) (h : BookOpenHeight) :
    (bookAuthorNativePhaseHeightCollar b (bookGeometricPhaseProduct (bookSpherePeriodPhase t) v,u,h)).val =
      bookAuthorDiagonalPeriodOrbit (bookAuthorNativePhaseHeightCollar b (v,u,h)).val t :=
  bookAuthorNativePhaseHeightCollar_diagonalPeriod b t (v,u,h)

theorem rawOppositeStereographicRatio (u : BookUnitPhase) (h : BookOpenHeight) :
    bookAuthorSphereOverlapRatio true (bookAuthorPhysicalCollarPoint (u,h)) =
      (((literalBandNorthRadius h.val)⁻¹ : ℝ) : ℂ) * conj u.val :=
  bookAuthorCollarStereographic_south (u,h)

#print axioms rawActualBandPivots
#print axioms rawOriginalCollarBothDirections
#print axioms rawActualProjectionAndHeight
#print axioms rawNorthernOriginalSlots
#print axioms rawSouthernOriginalSlots
#print axioms rawFullHeightPeriodOneSwitch
#print axioms rawSwitchSmoothInverse
#print axioms rawActualDiskSeamGluing
#print axioms rawOriginalDiagonalPeriod
#print axioms rawOppositeStereographicRatio
end CannasHarness.RawChapter29LiteralBookAuthorNativeTotalCollar
