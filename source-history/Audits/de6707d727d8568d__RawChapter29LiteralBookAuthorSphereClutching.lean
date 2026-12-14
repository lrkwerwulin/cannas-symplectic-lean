import CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookAuthorSphereClutching
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IPC" => ModelWithCorners.prod IP IC
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel
    CannasHarness.Chapter29LiteralBookAuthorLevelSphere.BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

theorem actual_north_to_south_same_point (q : BookAuthorSphereClutchingProduct) :
    (bookAuthorSpherePhaseProductDiffeomorph true).symm (bookAuthorSphereClutchingActualLevelPoint false q) =
      (bookGeometricPhaseProduct q.1 (bookUnitize (bookNorthSphereChart q.2.val)),
        bookAuthorSphereOverlapPoint true q.2) :=
  bookAuthorSphereActualClutching false q

theorem actual_south_to_north_same_point (q : BookAuthorSphereClutchingProduct) :
    (bookAuthorSpherePhaseProductDiffeomorph false).symm (bookAuthorSphereClutchingActualLevelPoint true q) =
      (bookGeometricPhaseProduct q.1 (bookUnitize (bookSouthSphereChart q.2.val)),
        bookAuthorSphereOverlapPoint false q.2) :=
  bookAuthorSphereActualClutching true q

theorem actual_north_scalar_phase_ratio (p : bookAuthorSphereChartOverlap) :
    (bookAuthorSphereClutchingCoefficient false p).val =
      bookNorthSphereChart p.val / (‖bookNorthSphereChart p.val‖ : ℂ) :=
  bookAuthorSphereClutchingCoefficient_val false p

theorem actual_overlap_south_is_inverse_north (p : bookAuthorSphereChartOverlap) :
    bookSouthSphereChart p.val = (bookNorthSphereChart p.val)⁻¹ :=
  bookAuthorSphereOverlapRatio_reverse false p

def actual_native_overlap_diffeomorph (b : Bool) :
    (BookUnitPhase × bookAuthorSphereChartOverlap) ≃ₘ⟮IPC,IPC⟯
      (BookUnitPhase × bookAuthorSphereChartOverlap) :=
  bookAuthorSphereClutchingDiffeomorph b

theorem actual_height_zero_equator_range :
    range (fun u : BookUnitPhase => (bookAuthorSphereEquatorOverOverlap u).val) =
      {p : BookRoundSphere | bookSphereHeight p = 0} :=
  bookAuthorSphereEquator_range

theorem actual_equator_chart_readouts (u : BookUnitPhase) :
    bookNorthSphereChart (bookAuthorSphereEquatorOverOverlap u).val = u.val ∧
    bookSouthSphereChart (bookAuthorSphereEquatorOverOverlap u).val = conj u.val :=
  ⟨bookAuthorSphereEquator_north_ratio u,bookAuthorSphereEquator_south_ratio u⟩

theorem actual_equator_forward_product (u v : BookUnitPhase) :
    actual_native_overlap_diffeomorph false (v,bookAuthorSphereEquatorOverOverlap u) =
      (bookGeometricPhaseProduct v u,bookAuthorSphereEquatorOverOverlap u) :=
  bookAuthorSphereEquator_clutching_gauge u v

theorem actual_equator_reverse_multiplier (u : BookUnitPhase) :
    (bookAuthorSphereClutchingCoefficient true (bookAuthorSphereEquatorOverOverlap u)).val = conj u.val :=
  bookAuthorSphereEquator_clutching_reverse_val u

theorem actual_equator_clutching_clock_sign (t : ℝ) :
    bookAuthorSphereClutchingCoefficient false (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t)) =
      bookSpherePeriodPhase t ∧
    bookAuthorSphereClutchingCoefficient true (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t)) =
      bookSpherePeriodPhase (-t) :=
  ⟨bookAuthorSphereEquator_forward_clock t,bookAuthorSphereEquator_reverse_clock t⟩

#print axioms actual_north_to_south_same_point
#print axioms actual_south_to_north_same_point
#print axioms actual_north_scalar_phase_ratio
#print axioms actual_overlap_south_is_inverse_north
#print axioms actual_native_overlap_diffeomorph
#print axioms actual_height_zero_equator_range
#print axioms actual_equator_chart_readouts
#print axioms actual_equator_forward_product
#print axioms actual_equator_reverse_multiplier
#print axioms actual_equator_clutching_clock_sign
end RawChapter29LiteralBookAuthorSphereClutching
