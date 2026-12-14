import CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
import CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold

def bookAuthorSphereChartOverlap : TopologicalSpace.Opens BookRoundSphere :=
  bookAuthorSphereChartOpen false ⊓ bookAuthorSphereChartOpen true

theorem bookAuthorSphereChartOverlap_height_iff (p : BookRoundSphere) :
    p ∈ bookAuthorSphereChartOverlap ↔ -1 < bookSphereHeight p ∧ bookSphereHeight p < 1 := by
  change (-1 < bookSphereHeight p ∧ p ∈ bookSouthSphereChart.source) ↔ _
  rw [bookSouthSphereChart_source]
  rfl

def bookAuthorSphereOverlapPoint (b : Bool) (p : bookAuthorSphereChartOverlap) :
    bookAuthorSphereChartOpen b :=
  ⟨p.val,by
    have hp := p.property
    change p.val ∈ bookAuthorSphereChartOpen false ∧ p.val ∈ bookAuthorSphereChartOpen true at hp
    cases b
    · exact hp.1
    · exact hp.2⟩

theorem bookAuthorSphereOverlapPoint_contMDiff (b : Bool) :
    ContMDiff IC IC ∞ (bookAuthorSphereOverlapPoint b) := by
  apply (ContMDiff.subtypeVal_comp_iff (bookAuthorSphereChartOpen b) _).mp
  exact contMDiff_subtype_val (U := bookAuthorSphereChartOverlap)

def bookAuthorSphereOverlapRatio (b : Bool) (p : bookAuthorSphereChartOverlap) : ℂ :=
  bookSphereTwoCharts b p.val

theorem bookAuthorSphereOverlapRatio_contMDiff (b : Bool) :
    ContMDiff IC IC ∞ (bookAuthorSphereOverlapRatio b) :=
  (bookAuthorSphereChartOpen_coord_contMDiff b).comp (bookAuthorSphereOverlapPoint_contMDiff b)

theorem bookAuthorSphereOverlapRatio_product (b : Bool) (p : bookAuthorSphereChartOverlap) :
    bookAuthorSphereOverlapRatio b p * bookAuthorSphereOverlapRatio (!b) p = 1 := by
  have hn : p.val ∈ bookNorthSphereChart.source := (bookAuthorSphereOverlapPoint false p).property
  have hs : p.val ∈ bookSouthSphereChart.source := (bookAuthorSphereOverlapPoint true p).property
  have hp := bookSphere_oppositeCharts_product hn hs
  cases b
  · exact hp
  · change bookSouthSphereChart p.val * bookNorthSphereChart p.val = 1
    rw [mul_comm]
    exact hp

theorem bookAuthorSphereOverlapRatio_ne (b : Bool) (p : bookAuthorSphereChartOverlap) :
    bookAuthorSphereOverlapRatio b p ≠ 0 := by
  intro h
  have hp := bookAuthorSphereOverlapRatio_product b p
  rw [h,zero_mul] at hp
  exact zero_ne_one hp

theorem bookAuthorSphereOverlapRatio_reverse (b : Bool) (p : bookAuthorSphereChartOverlap) :
    bookAuthorSphereOverlapRatio (!b) p = (bookAuthorSphereOverlapRatio b p)⁻¹ := by
  let x := bookAuthorSphereOverlapRatio b p
  let y := bookAuthorSphereOverlapRatio (!b) p
  have hx : x ≠ 0 := bookAuthorSphereOverlapRatio_ne b p
  have hxy : x*y = 1 := bookAuthorSphereOverlapRatio_product b p
  change y = x⁻¹
  calc
    y = 1*y := (one_mul y).symm
    _ = (x⁻¹*x)*y := by rw [inv_mul_cancel₀ hx]
    _ = x⁻¹ := by rw [mul_assoc,hxy,mul_one]

/-- For direction b→!b the physical clutching phase is precisely the
unit normalization of the original source chart's complex ratio. -/
def bookAuthorSphereClutchingCoefficient (b : Bool) (p : bookAuthorSphereChartOverlap) : BookUnitPhase :=
  bookUnitize (bookAuthorSphereOverlapRatio b p)

theorem bookAuthorSphereClutchingCoefficient_val (b : Bool) (p : bookAuthorSphereChartOverlap) :
    (bookAuthorSphereClutchingCoefficient b p).val =
      bookAuthorSphereOverlapRatio b p / (‖bookAuthorSphereOverlapRatio b p‖ : ℂ) :=
  bookUnitizeValue_of_ne (bookAuthorSphereOverlapRatio_ne b p)

theorem bookAuthorSphereClutchingCoefficient_contMDiff (b : Bool) :
    ContMDiff IC IP ∞ (bookAuthorSphereClutchingCoefficient b) := by
  intro p
  exact (bookNativeUnitize_contMDiffAt (bookAuthorSphereOverlapRatio b p)
    (bookAuthorSphereOverlapRatio_ne b p)).comp p (bookAuthorSphereOverlapRatio_contMDiff b).contMDiffAt

theorem bookAuthorSphereClutchingCoefficient_product (b : Bool) (p : bookAuthorSphereChartOverlap) :
    (bookAuthorSphereClutchingCoefficient b p).val * (bookAuthorSphereClutchingCoefficient (!b) p).val = 1 := by
  have h := congrArg Subtype.val (bookUnitize_multiplicative
    (bookAuthorSphereOverlapRatio_ne b p) (bookAuthorSphereOverlapRatio_ne (!b) p)).symm
  change (bookAuthorSphereClutchingCoefficient b p).val *
    (bookAuthorSphereClutchingCoefficient (!b) p).val =
      bookUnitizeValue (bookAuthorSphereOverlapRatio b p * bookAuthorSphereOverlapRatio (!b) p) at h
  rwa [bookAuthorSphereOverlapRatio_product,bookUnitizeValue_one] at h

#print axioms bookAuthorSphereChartOverlap_height_iff
#print axioms bookAuthorSphereOverlapPoint_contMDiff
#print axioms bookAuthorSphereOverlapRatio_product
#print axioms bookAuthorSphereOverlapRatio_ne
#print axioms bookAuthorSphereOverlapRatio_reverse
#print axioms bookAuthorSphereClutchingCoefficient_val
#print axioms bookAuthorSphereClutchingCoefficient_contMDiff
#print axioms bookAuthorSphereClutchingCoefficient_product
end CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
