import CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
import CannasHarness.Chapter29LiteralBookSphereNativeLatitude

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1850000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeLatitude
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

theorem bookAuthorEquator_zero_mem : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num

def bookAuthorSphereEquatorOverOverlap (u : BookUnitPhase) : bookAuthorSphereChartOverlap :=
  ⟨(bookPhysicalLatitudeMap bookAuthorEquator_zero_mem u).val,
    (bookAuthorSphereChartOverlap_height_iff _).mpr (by
      rw [(bookPhysicalLatitudeMap bookAuthorEquator_zero_mem u).property]
      norm_num)⟩

theorem bookAuthorSphereEquator_height (u : BookUnitPhase) :
    bookSphereHeight (bookAuthorSphereEquatorOverOverlap u).val = 0 :=
  (bookPhysicalLatitudeMap bookAuthorEquator_zero_mem u).property

theorem bookAuthorSphereEquator_range :
    range (fun u : BookUnitPhase => (bookAuthorSphereEquatorOverOverlap u).val) =
      {p : BookRoundSphere | bookSphereHeight p = 0} := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    exact bookAuthorSphereEquator_height u
  · intro hp
    obtain ⟨u,hu⟩ := (bookPhysicalLatitudeHomeomorph bookAuthorEquator_zero_mem).surjective
      (⟨p,hp⟩ : BookPhysicalLatitude 0)
    exact ⟨u,congrArg Subtype.val hu⟩

theorem bookAuthorSphereEquatorOverOverlap_contMDiff :
    ContMDiff IP IC ∞ bookAuthorSphereEquatorOverOverlap := by
  apply (ContMDiff.subtypeVal_comp_iff bookAuthorSphereChartOverlap _).mp
  exact bookPhysicalLatitude_embeddingParam_contMDiff bookAuthorEquator_zero_mem

theorem bookAuthorSphereEquator_horizontal (u : BookUnitPhase) :
    bookSphereHorizontal (bookAuthorSphereEquatorOverOverlap u).val = u.val := by
  have hr : bookPhysicalLatitudeRadius 0 bookAuthorEquator_zero_mem = 1 := by
    change Real.sqrt (1 - (0 : ℝ)^2) = 1
    norm_num
  have h := bookPhysicalLatitudeMap_horizontal bookAuthorEquator_zero_mem u
  rw [hr,Complex.ofReal_one,one_mul] at h
  exact h

theorem bookAuthorSphereEquator_north_ratio (u : BookUnitPhase) :
    bookAuthorSphereOverlapRatio false (bookAuthorSphereEquatorOverOverlap u) = u.val := by
  change bookNorthSphereChart (bookAuthorSphereEquatorOverOverlap u).val = _
  rw [bookNorthSphereChart_apply,bookAuthorSphereEquator_height,bookAuthorSphereEquator_horizontal]
  norm_num

theorem bookAuthorSphereEquator_south_ratio (u : BookUnitPhase) :
    bookAuthorSphereOverlapRatio true (bookAuthorSphereEquatorOverOverlap u) = conj u.val := by
  change bookSouthSphereChart (bookAuthorSphereEquatorOverOverlap u).val = _
  rw [bookSouthSphereChart_apply,bookAuthorSphereEquator_height,bookAuthorSphereEquator_horizontal]
  norm_num

/-- On the true unit equator, the north-to-south phase multiplier is
literally the original geometric phase itself. -/
theorem bookAuthorSphereEquator_clutching_forward (u : BookUnitPhase) :
    bookAuthorSphereClutchingCoefficient false (bookAuthorSphereEquatorOverOverlap u) = u := by
  rw [bookAuthorSphereClutchingCoefficient,bookAuthorSphereEquator_north_ratio]
  exact bookUnitize_of_unit u

theorem bookAuthorSphereEquator_clutching_reverse_val (u : BookUnitPhase) :
    (bookAuthorSphereClutchingCoefficient true (bookAuthorSphereEquatorOverOverlap u)).val = conj u.val := by
  let v := bookPhasePoint (conj u.val) (by rw [Complex.norm_conj,bookPhase_norm u])
  have hv : bookAuthorSphereClutchingCoefficient true (bookAuthorSphereEquatorOverOverlap u) = v := by
    rw [bookAuthorSphereClutchingCoefficient,bookAuthorSphereEquator_south_ratio]
    exact bookUnitize_of_unit v
  exact congrArg Subtype.val hv

theorem bookAuthorSphereEquator_clutching_gauge (u v : BookUnitPhase) :
    bookAuthorSphereClutchingDiffeomorph false (v,bookAuthorSphereEquatorOverOverlap u) =
      (bookGeometricPhaseProduct v u,bookAuthorSphereEquatorOverOverlap u) := by
  change (bookGeometricPhaseProduct v
    (bookAuthorSphereClutchingCoefficient false (bookAuthorSphereEquatorOverOverlap u)),
    bookAuthorSphereEquatorOverOverlap u) = _
  rw [bookAuthorSphereEquator_clutching_forward]

theorem bookAuthorSphereEquator_forward_clock (t : ℝ) :
    bookAuthorSphereClutchingCoefficient false (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t)) =
      bookSpherePeriodPhase t :=
  bookAuthorSphereEquator_clutching_forward (bookSpherePeriodPhase t)

theorem bookAuthorSphereEquator_reverse_clock (t : ℝ) :
    bookAuthorSphereClutchingCoefficient true (bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t)) =
      bookSpherePeriodPhase (-t) := by
  apply Subtype.ext
  let p := bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t)
  have h₀ := bookAuthorSphereClutchingCoefficient_product true p
  change (bookAuthorSphereClutchingCoefficient true p).val *
    (bookAuthorSphereClutchingCoefficient false p).val = 1 at h₀
  rw [show bookAuthorSphereClutchingCoefficient false p = bookSpherePeriodPhase t from
    bookAuthorSphereEquator_forward_clock t] at h₀
  have h₁ : P (-t) * P t = 1 := by
    rw [← phaseClock_add,neg_add_cancel]
    exact bookSpherePoleCharacter_zero false
  exact mul_right_cancel₀ (phaseClock_ne_zero t) (h₀.trans h₁.symm)

#print axioms bookAuthorSphereEquator_range
#print axioms bookAuthorSphereEquatorOverOverlap_contMDiff
#print axioms bookAuthorSphereEquator_horizontal
#print axioms bookAuthorSphereEquator_north_ratio
#print axioms bookAuthorSphereEquator_south_ratio
#print axioms bookAuthorSphereEquator_clutching_forward
#print axioms bookAuthorSphereEquator_clutching_reverse_val
#print axioms bookAuthorSphereEquator_clutching_gauge
#print axioms bookAuthorSphereEquator_forward_clock
#print axioms bookAuthorSphereEquator_reverse_clock
end CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
