import CannasHarness.Chapter29LiteralBookAuthorNativeCollarAmbientCoordinates
import CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorCollarMatchesDiskSeam
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
open CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingParameters
open CannasHarness.Chapter29LiteralBookAuthorDiskClutchingQuotient
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

def BookAuthorCollarOnDiskSide (b : Bool) (q : BookAuthorPhaseHeightCollar) : Prop :=
  if b then q.2.2.val ≤ 0 else 0 ≤ q.2.2.val

def bookAuthorCollarHemispherePoint (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (hq : BookAuthorCollarOnDiskSide b q) : BookPhysicalHemisphere b :=
  ⟨(bookOpenBandLatitude q.2).val,by
    change (if b then bookSphereHeight (bookOpenBandLatitude q.2).val ≤ 0
      else 0 ≤ bookSphereHeight (bookOpenBandLatitude q.2).val)
    rw [bookOpenBandLatitude_height]
    exact hq⟩

def bookAuthorCollarDiskPoint (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (hq : BookAuthorCollarOnDiskSide b q) : BookClosedComplexDisk :=
  bookPhysicalHemisphereDiskHomeomorph b (bookAuthorCollarHemispherePoint b q hq)

theorem bookAuthorCollarDiskPoint_literal (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (hq : BookAuthorCollarOnDiskSide b q) :
    (bookAuthorCollarDiskPoint b q hq).val =
      bookSphereTwoCharts b (bookOpenBandLatitude q.2).val :=
  bookPhysicalHemisphereDiskHomeomorph_apply b (bookAuthorCollarHemispherePoint b q hq)

/-- Restrict the native total-space collar to either closed half.
It then gives exactly the disk representative of the same original w. -/
theorem bookAuthorCollarDiskEval_original (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (hq : BookAuthorCollarOnDiskSide b q) :
    bookAuthorDiskEval b (q.1,bookAuthorCollarDiskPoint b q hq) =
      (bookAuthorNativePhaseHeightCollar b q).val := by
  let p := bookAuthorCollarHemispherePoint b q hq
  change (bookAuthorSpherePhaseProductDiffeomorph b
      (q.1,bookPhysicalHemisphereChartPoint b ((bookPhysicalHemisphereDiskHomeomorph b).symm
        (bookPhysicalHemisphereDiskHomeomorph b p)))).val =
    (bookAuthorSpherePhaseProductDiffeomorph b
      (q.1,bookAuthorSphereOverlapPoint b (bookAuthorPhysicalCollarPoint q.2))).val
  rw [Homeomorph.symm_apply_apply]
  rfl

def bookAuthorCollarDiskClass (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (hq : BookAuthorCollarOnDiskSide b q) : BookAuthorClutchedDisks :=
  bookAuthorClutchedDiskMk (if b then Sum.inr (q.1,bookAuthorCollarDiskPoint b q hq)
    else Sum.inl (q.1,bookAuthorCollarDiskPoint b q hq))

theorem bookAuthorCollarDiskClass_original (b : Bool) (q : BookAuthorPhaseHeightCollar)
    (hq : BookAuthorCollarOnDiskSide b q) :
    bookAuthorClutchedDiskHomeomorph (bookAuthorCollarDiskClass b q hq) =
      (bookAuthorNativePhaseHeightCollar b q).val := by
  cases b
  · exact bookAuthorCollarDiskEval_original false q hq
  · exact bookAuthorCollarDiskEval_original true q hq

/-- At the common physical seam, the two collar descriptions give
the same class in the already constructed literal topological gluing. -/
theorem bookAuthorNativeCollar_agreesOnDiskSeam (q : BookAuthorPhaseHeightCollar)
    (hzero : q.2.2.val = 0) :
    bookAuthorCollarDiskClass false q hzero.ge =
      bookAuthorCollarDiskClass true (bookAuthorNativeCollarChange false q) hzero.le := by
  apply bookAuthorClutchedDiskHomeomorph.injective
  rw [bookAuthorCollarDiskClass_original,bookAuthorCollarDiskClass_original]
  exact congrArg Subtype.val (bookAuthorNativeCollarChange_same_original false q).symm

#print axioms bookAuthorCollarDiskPoint_literal
#print axioms bookAuthorCollarDiskEval_original
#print axioms bookAuthorCollarDiskClass_original
#print axioms bookAuthorNativeCollar_agreesOnDiskSeam
end CannasHarness.Chapter29LiteralBookAuthorCollarMatchesDiskSeam
