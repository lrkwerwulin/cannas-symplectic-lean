import CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge
import CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeConnectionOverlap
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeConnection
open CannasHarness.Chapter29LiteralBookAuthorNativeConnectionGauge

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IS ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

def bookAuthorPositiveSectionOnOverlap (b : Bool) (p : bookAuthorSphereChartOverlap) :
    BookAuthorIntervalLevel :=
  bookAuthorNativeProjectionSection b (bookSpherePeriodPhase 0) (bookAuthorSphereOverlapPoint b p)

theorem bookAuthorPositiveSectionOnOverlap_contMDiff (b : Bool) :
    ContMDiff IS IZ ∞ (bookAuthorPositiveSectionOnOverlap b) :=
  (bookAuthorNativeProjectionSection_contMDiff b (bookSpherePeriodPhase 0)).comp
    (bookAuthorSphereOverlapPoint_contMDiff b)

/-- The same actual w represented by the positive source section is
the positive opposite section acted on by the genuine clutching phase.
This fixes the direction in the gauge change formula. -/
theorem bookAuthorPositiveSectionOnOverlap_phase (b : Bool) (p : bookAuthorSphereChartOverlap) :
    bookAuthorPositiveSectionOnOverlap b p =
      bookAuthorNativeDiagonalAct (bookAuthorSphereClutchingCoefficient b p)
        (bookAuthorPositiveSectionOnOverlap (!b) p) := by
  let E := bookAuthorSpherePhaseProductDiffeomorph (!b)
  let q : BookAuthorSphereClutchingProduct := (bookSpherePeriodPhase 0,p)
  have h := congrArg E (bookAuthorSphereActualClutching b q)
  have hinv := E.apply_symm_apply (bookAuthorSphereClutchingActualLevelPoint b q)
  have ht := congrArg Subtype.val (hinv.symm.trans h)
  have hF : (bookAuthorSphereClutchingDiffeomorph b q).1 =
      bookGeometricPhaseProduct (bookAuthorSphereClutchingCoefficient b p) (bookSpherePeriodPhase 0) := by
    apply Subtype.ext
    change (bookSpherePeriodPhase 0).val * (bookAuthorSphereClutchingCoefficient b p).val =
      (bookAuthorSphereClutchingCoefficient b p).val * (bookSpherePeriodPhase 0).val
    exact mul_comm _ _
  change bookAuthorPositiveSectionOnOverlap b p =
      (E ((bookAuthorSphereClutchingDiffeomorph b q).1,bookAuthorSphereOverlapPoint (!b) q.2)).val at ht
  rw [hF] at ht
  exact ht.trans (bookAuthorNativeSphereProduct_equivariant (!b)
    (bookAuthorSphereClutchingCoefficient b p) (bookSpherePeriodPhase 0,bookAuthorSphereOverlapPoint (!b) p))

def bookAuthorConnectionSectionPotential (b : Bool) (p : bookAuthorSphereChartOverlap) :
    TangentSpace IS p →L[ℝ] ℝ :=
  (bookAuthorNativeConnection (bookAuthorPositiveSectionOnOverlap b p)).comp
    (mfderiv IS IZ (bookAuthorPositiveSectionOnOverlap b) p)

/-- The derivative of the actual overlap determines the exact
difference of the two true potentials, with the period-one sign. -/
theorem bookAuthorConnectionSectionPotential_clutching (b : Bool) (p : bookAuthorSphereChartOverlap)
    (v : TangentSpace IS p) :
    bookAuthorConnectionSectionPotential b p v =
      bookAuthorConnectionSectionPotential (!b) p v +
        bookNativePhasePeriodCovector (bookAuthorSphereClutchingCoefficient b p)
          (mfderiv IS IP (bookAuthorSphereClutchingCoefficient b) p v) := by
  have hw : bookAuthorPositiveSectionOnOverlap b =
      fun q => bookAuthorNativeDiagonalAct (bookAuthorSphereClutchingCoefficient b q)
        (bookAuthorPositiveSectionOnOverlap (!b) q) :=
    funext (bookAuthorPositiveSectionOnOverlap_phase b)
  change bookAuthorNativeConnection (bookAuthorPositiveSectionOnOverlap b p)
    (mfderiv IS IZ (bookAuthorPositiveSectionOnOverlap b) p v) =
    bookAuthorNativeConnection (bookAuthorPositiveSectionOnOverlap (!b) p)
      (mfderiv IS IZ (bookAuthorPositiveSectionOnOverlap (!b)) p v) + _
  rw [hw]
  exact bookAuthorNativeConnection_variable_phase IS _ _ p
    ((bookAuthorSphereClutchingCoefficient_contMDiff b).mdifferentiable (by simp) p)
    ((bookAuthorPositiveSectionOnOverlap_contMDiff (!b)).mdifferentiable (by simp) p) v

#print axioms bookAuthorPositiveSectionOnOverlap
#print axioms bookAuthorPositiveSectionOnOverlap_contMDiff
#print axioms bookAuthorPositiveSectionOnOverlap_phase
#print axioms bookAuthorConnectionSectionPotential_clutching
end CannasHarness.Chapter29LiteralBookAuthorNativeConnectionOverlap
