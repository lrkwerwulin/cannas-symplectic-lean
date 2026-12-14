import CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
import CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookSphereNativeBandDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IRR" => ModelWithCorners.prod IR IR
local notation "IRC" => ModelWithCorners.prod IR IC
local notation "IRRR" => ModelWithCorners.prod IR IRR
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

def bookAuthorPhysicalBandToOverlap (p : BookOpenSphereBand) : bookAuthorSphereChartOverlap :=
  ⟨p.val,(bookAuthorSphereChartOverlap_height_iff p.val).mpr p.property⟩

def bookAuthorOverlapToPhysicalBand (p : bookAuthorSphereChartOverlap) : BookOpenSphereBand :=
  ⟨p.val,(bookAuthorSphereChartOverlap_height_iff p.val).mp p.property⟩

/-- The simultaneous nonzero-pivot overlap is exactly the previously
constructed physical sphere band, with the same original smooth inclusion. -/
def bookAuthorPhysicalBandOverlapDiffeomorph :
    BookOpenSphereBand ≃ₘ⟮IC,IC⟯ bookAuthorSphereChartOverlap where
  toEquiv := {
    toFun := bookAuthorPhysicalBandToOverlap
    invFun := bookAuthorOverlapToPhysicalBand
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl
  }
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff bookAuthorSphereChartOverlap _).mp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff bookSphereOpenBand _).mp contMDiff_subtype_val

def bookAuthorPhysicalCollarPoint : BookPhaseHeight ≃ₘ⟮IRR,IC⟯ bookAuthorSphereChartOverlap :=
  bookOpenSphereBandDiffeomorph.trans bookAuthorPhysicalBandOverlapDiffeomorph

theorem bookAuthorPhysicalCollarPoint_original (p : BookPhaseHeight) :
    (bookAuthorPhysicalCollarPoint p).val = (bookOpenBandLatitude p).val := rfl

abbrev BookAuthorPhaseHeightCollar := BookUnitPhase × BookPhaseHeight

/-- Genuine native phase/physical-phase/height coordinates on the
actual open w-level. No smooth structure is postulated on a new quotient. -/
def bookAuthorNativePhaseHeightCollar (b : Bool) :
    BookAuthorPhaseHeightCollar ≃ₘ⟮IRRR,IZ⟯ bookAuthorNativeOpenBand := by
  let G : BookAuthorPhaseHeightCollar → BookAuthorSphereClutchingProduct :=
    fun q => (q.1,bookAuthorPhysicalCollarPoint q.2)
  let H : BookAuthorSphereClutchingProduct → BookAuthorPhaseHeightCollar :=
    fun q => (q.1,bookAuthorPhysicalCollarPoint.symm q.2)
  have h₀ : ContMDiff IRRR IR ∞ (Prod.fst : BookAuthorPhaseHeightCollar → BookUnitPhase) :=
    contMDiff_fst
  have h₁ : ContMDiff IRRR IRR ∞ (Prod.snd : BookAuthorPhaseHeightCollar → BookPhaseHeight) :=
    contMDiff_snd
  have hg : ContMDiff IRRR IRC ∞ G :=
    h₀.prodMk (bookAuthorPhysicalCollarPoint.contMDiff.comp h₁)
  have h₂ : ContMDiff IRC IR ∞ (Prod.fst : BookAuthorSphereClutchingProduct → BookUnitPhase) :=
    contMDiff_fst
  have h₃ : ContMDiff IRC IC ∞ (Prod.snd : BookAuthorSphereClutchingProduct → bookAuthorSphereChartOverlap) :=
    contMDiff_snd
  have hh : ContMDiff IRC IRRR ∞ H :=
    h₂.prodMk (bookAuthorPhysicalCollarPoint.symm.contMDiff.comp h₃)
  let d : BookAuthorPhaseHeightCollar ≃ₘ⟮IRRR,IRC⟯ BookAuthorSphereClutchingProduct := {
    toEquiv := {
      toFun := G
      invFun := H
      left_inv := fun q => Prod.ext rfl (bookAuthorPhysicalCollarPoint.toEquiv.left_inv q.2)
      right_inv := fun q => Prod.ext rfl (bookAuthorPhysicalCollarPoint.toEquiv.right_inv q.2)
    }
    contMDiff_toFun := hg
    contMDiff_invFun := hh
  }
  exact d.trans (bookAuthorNativeBandDiffeomorph b)

theorem bookAuthorNativePhaseHeightCollar_eval (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorNativePhaseHeightCollar b q =
      bookAuthorNativeBandParam b (q.1,bookAuthorPhysicalCollarPoint q.2) := rfl

theorem bookAuthorNativePhaseHeightCollar_pivot (b : Bool) (w : bookAuthorNativeOpenBand) :
    ((bookAuthorNativePhaseHeightCollar b).symm w).1 =
      bookUnitize (w.val.val (bookLevelBase b)) := rfl

theorem bookAuthorNativePhaseHeightCollar_physicalPhase (b : Bool) (w : bookAuthorNativeOpenBand) :
    ((bookAuthorNativePhaseHeightCollar b).symm w).2.1 =
      bookOpenBandPhase (bookAuthorOverlapToPhysicalBand (bookAuthorNativeOpenBandBase w)) := rfl

theorem bookAuthorNativePhaseHeightCollar_inverse_height (b : Bool) (w : bookAuthorNativeOpenBand) :
    ((bookAuthorNativePhaseHeightCollar b).symm w).2.2.val =
      bookSphereHeight (bookAuthorNativeProjection w.val) := rfl

theorem bookAuthorNativePhaseHeightCollar_projection (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorNativeProjection (bookAuthorNativePhaseHeightCollar b q).val =
      (bookOpenBandLatitude q.2).val :=
  congrArg Subtype.val (bookAuthorNativeBandParam_base b (q.1,bookAuthorPhysicalCollarPoint q.2))

theorem bookAuthorNativePhaseHeightCollar_height (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookSphereHeight (bookAuthorNativeProjection (bookAuthorNativePhaseHeightCollar b q).val) = q.2.2.val :=
  (congrArg bookSphereHeight (bookAuthorNativePhaseHeightCollar_projection b q)).trans
    (bookOpenBandLatitude_height q.2)

theorem bookAuthorNativePhaseHeightCollar_diagonalPeriod (b : Bool) (t : ℝ) (q : BookAuthorPhaseHeightCollar) :
    (bookAuthorNativePhaseHeightCollar b (bookGeometricPhaseProduct (bookSpherePeriodPhase t) q.1,q.2)).val =
      bookAuthorDiagonalPeriodOrbit (bookAuthorNativePhaseHeightCollar b q).val t :=
  bookAuthorNativeBandParam_period b t (q.1,bookAuthorPhysicalCollarPoint q.2)

#print axioms bookAuthorPhysicalBandOverlapDiffeomorph
#print axioms bookAuthorPhysicalCollarPoint_original
#print axioms bookAuthorNativePhaseHeightCollar
#print axioms bookAuthorNativePhaseHeightCollar_eval
#print axioms bookAuthorNativePhaseHeightCollar_pivot
#print axioms bookAuthorNativePhaseHeightCollar_physicalPhase
#print axioms bookAuthorNativePhaseHeightCollar_inverse_height
#print axioms bookAuthorNativePhaseHeightCollar_projection
#print axioms bookAuthorNativePhaseHeightCollar_height
#print axioms bookAuthorNativePhaseHeightCollar_diagonalPeriod
end CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
