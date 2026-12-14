import CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
import CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IRC" => ModelWithCorners.prod IR IC
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The true joint nonzero-pivot open in the unchanged author
level, with its actual existing manifold restricted to this open. -/
def bookAuthorNativeOpenBand : TopologicalSpace.Opens BookAuthorIntervalLevel :=
  ⟨bookAuthorNativeProjection ⁻¹' (bookAuthorSphereChartOverlap : Set BookRoundSphere),
    bookAuthorSphereChartOverlap.isOpen.preimage bookAuthorNativeProjection_contMDiff.continuous⟩

theorem bookAuthorNativeOpenBand_mem_iff (w : BookAuthorIntervalLevel) :
    w ∈ bookAuthorNativeOpenBand ↔ w.val 0 ≠ 0 ∧ w.val 1 ≠ 0 := by
  change (bookAuthorNativeProjection w ∈ bookAuthorSphereChartOpen false ∧
    bookAuthorNativeProjection w ∈ bookAuthorSphereChartOpen true) ↔ _
  change (bookAuthorNativeProjection w ∈ bookAuthorSphereChartOpen false ∧
    bookAuthorNativeProjection w ∈ bookAuthorSphereChartOpen true) ↔
      (w ∈ bookLevelWindow false ∧ w ∈ bookLevelWindow true)
  simp only [bookAuthorNativeProjection_in_chart_iff]

theorem bookAuthorNativeOpenBand_height_iff (w : BookAuthorIntervalLevel) :
    w ∈ bookAuthorNativeOpenBand ↔
      -1 < bookSphereHeight (bookAuthorNativeProjection w) ∧ bookSphereHeight (bookAuthorNativeProjection w) < 1 :=
  bookAuthorSphereChartOverlap_height_iff (bookAuthorNativeProjection w)

def bookAuthorNativeOpenBandBase (w : bookAuthorNativeOpenBand) : bookAuthorSphereChartOverlap :=
  ⟨bookAuthorNativeProjection w.val,w.property⟩

theorem bookAuthorNativeOpenBandBase_contMDiff :
    ContMDiff IZ IC ∞ bookAuthorNativeOpenBandBase := by
  apply (ContMDiff.subtypeVal_comp_iff bookAuthorSphereChartOverlap _).mp
  exact bookAuthorNativeProjection_contMDiff.comp contMDiff_subtype_val

def bookAuthorNativeOpenBandWindow (b : Bool) (w : bookAuthorNativeOpenBand) : bookAuthorLevelPhaseOpen b :=
  ⟨w.val,(bookAuthorNativeProjection_in_chart_iff b w.val).mp
    (bookAuthorSphereOverlapPoint b (bookAuthorNativeOpenBandBase w)).property⟩

theorem bookAuthorNativeOpenBandWindow_contMDiff (b : Bool) :
    ContMDiff IZ IZ ∞ (bookAuthorNativeOpenBandWindow b) := by
  apply (ContMDiff.subtypeVal_comp_iff (bookAuthorLevelPhaseOpen b) _).mp
  exact contMDiff_subtype_val

def bookAuthorNativeBandInput (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    BookAuthorPhaseSphereProduct b :=
  (q.1,bookAuthorSphereOverlapPoint b q.2)

def bookAuthorNativeBandParam (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    bookAuthorNativeOpenBand :=
  ⟨(bookAuthorSpherePhaseProductDiffeomorph b (bookAuthorNativeBandInput b q)).val,by
    change bookAuthorNativeProjection _ ∈ bookAuthorSphereChartOverlap
    rw [bookAuthorSpherePhaseProductDiffeomorph_actual_base]
    exact q.2.property⟩

def bookAuthorNativeBandReadout (b : Bool) (w : bookAuthorNativeOpenBand) :
    BookAuthorSphereClutchingProduct :=
  (bookUnitize (w.val.val (bookLevelBase b)),bookAuthorNativeOpenBandBase w)

theorem bookAuthorNativeBandParam_base (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    bookAuthorNativeOpenBandBase (bookAuthorNativeBandParam b q) = q.2 :=
  Subtype.ext (bookAuthorSpherePhaseProductDiffeomorph_actual_base b (bookAuthorNativeBandInput b q))

theorem bookAuthorNativeBandReadout_left_inv (b : Bool) :
    LeftInverse (bookAuthorNativeBandReadout b) (bookAuthorNativeBandParam b) := by
  intro q
  refine Prod.ext ?_ (bookAuthorNativeBandParam_base b q)
  exact congrArg (Prod.fst : BookAuthorPhaseSphereProduct b → BookUnitPhase)
    ((bookAuthorSpherePhaseProductDiffeomorph b).toEquiv.left_inv (bookAuthorNativeBandInput b q))

theorem bookAuthorNativeBandReadout_right_inv (b : Bool) :
    RightInverse (bookAuthorNativeBandReadout b) (bookAuthorNativeBandParam b) := by
  intro w
  let W := bookAuthorNativeOpenBandWindow b w
  have hq : bookAuthorNativeBandInput b (bookAuthorNativeBandReadout b w) =
      (bookAuthorSpherePhaseProductDiffeomorph b).symm W :=
    Prod.ext rfl (Subtype.ext rfl)
  apply Subtype.ext
  change (bookAuthorSpherePhaseProductDiffeomorph b
    (bookAuthorNativeBandInput b (bookAuthorNativeBandReadout b w))).val = w.val
  rw [hq]
  exact congrArg Subtype.val ((bookAuthorSpherePhaseProductDiffeomorph b).toEquiv.apply_symm_apply W)

theorem bookAuthorNativeBandParam_contMDiff (b : Bool) :
    ContMDiff IRC IZ ∞ (bookAuthorNativeBandParam b) := by
  have hI : ContMDiff IRC IRC ∞ (bookAuthorNativeBandInput b) :=
    contMDiff_fst.prodMk ((bookAuthorSphereOverlapPoint_contMDiff b).comp contMDiff_snd)
  have hF := (bookAuthorSpherePhaseProduct_parameter_contMDiff b).comp hI
  apply (ContMDiff.subtypeVal_comp_iff bookAuthorNativeOpenBand _).mp
  exact (contMDiff_subtype_val (U := bookAuthorLevelPhaseOpen b)).comp hF

theorem bookAuthorNativeBandReadout_contMDiff (b : Bool) :
    ContMDiff IZ IRC ∞ (bookAuthorNativeBandReadout b) :=
  ((bookAuthorLevelPhaseReadout_contMDiff b).comp (bookAuthorNativeOpenBandWindow_contMDiff b)).prodMk
    bookAuthorNativeOpenBandBase_contMDiff

/-- Both genuine local phase products restrict smoothly, in both
directions, to the same open submanifold of the original level. -/
def bookAuthorNativeBandDiffeomorph (b : Bool) :
    BookAuthorSphereClutchingProduct ≃ₘ⟮IRC,IZ⟯ bookAuthorNativeOpenBand where
  toEquiv := {
    toFun := bookAuthorNativeBandParam b
    invFun := bookAuthorNativeBandReadout b
    left_inv := bookAuthorNativeBandReadout_left_inv b
    right_inv := bookAuthorNativeBandReadout_right_inv b
  }
  contMDiff_toFun := bookAuthorNativeBandParam_contMDiff b
  contMDiff_invFun := bookAuthorNativeBandReadout_contMDiff b

theorem bookAuthorNativeBandParam_switch (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    bookAuthorNativeBandParam (!b) (bookAuthorSphereClutchingChange b q) = bookAuthorNativeBandParam b q := by
  let W := bookAuthorSphereClutchingActualLevelPoint b q
  have h := bookAuthorSphereActualClutching b q
  have hh := congrArg (fun x : BookAuthorPhaseSphereProduct (!b) =>
    (bookAuthorSpherePhaseProductDiffeomorph (!b) x).val) h
  have he : bookAuthorSpherePhaseProductDiffeomorph (!b)
      ((bookAuthorSpherePhaseProductDiffeomorph (!b)).symm W) = W :=
    (bookAuthorSpherePhaseProductDiffeomorph (!b)).toEquiv.apply_symm_apply W
  change (bookAuthorSpherePhaseProductDiffeomorph (!b)
    ((bookAuthorSpherePhaseProductDiffeomorph (!b)).symm W)).val = _ at hh
  rw [he] at hh
  exact Subtype.ext hh.symm

theorem bookAuthorNativeBandParam_period (b : Bool) (t : ℝ) (q : BookAuthorSphereClutchingProduct) :
    (bookAuthorNativeBandParam b (bookGeometricPhaseProduct (bookSpherePeriodPhase t) q.1,q.2)).val =
      bookAuthorDiagonalPeriodOrbit (bookAuthorNativeBandParam b q).val t :=
  bookAuthorSpherePhaseProductDiffeomorph_period_one b t (bookAuthorNativeBandInput b q)

#print axioms bookAuthorNativeOpenBand_mem_iff
#print axioms bookAuthorNativeOpenBand_height_iff
#print axioms bookAuthorNativeOpenBandBase_contMDiff
#print axioms bookAuthorNativeBandParam_base
#print axioms bookAuthorNativeBandReadout_left_inv
#print axioms bookAuthorNativeBandReadout_right_inv
#print axioms bookAuthorNativeBandDiffeomorph
#print axioms bookAuthorNativeBandParam_switch
#print axioms bookAuthorNativeBandParam_period
end CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
