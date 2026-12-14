import CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
import CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookSphereClutchingUnitPhase
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IPC" => ModelWithCorners.prod IP IC
local notation "IPP" => ModelWithCorners.prod IP IP
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

abbrev BookAuthorSphereClutchingProduct := BookUnitPhase × (bookAuthorSphereChartOverlap)

theorem bookLevelBase_reverse (b : Bool) : bookLevelBase (!b) = bookLevelOther b := by cases b <;> rfl

theorem bookAuthorOriginalSlot_ratio (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) :
    w.val (bookLevelBase (!b)) = w.val (bookLevelBase b) * bookLevelRatio b w.val := by
  rw [bookLevelBase_reverse]
  change w.val (bookLevelOther b) =
    w.val (bookLevelBase b) * (w.val (bookLevelOther b) / w.val (bookLevelBase b))
  exact (mul_div_cancel₀ _ hw).symm

theorem bookAuthorOriginalPhase_swap (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) (hv : w ∈ bookLevelWindow (!b)) :
    bookUnitize (w.val (bookLevelBase (!b))) =
      bookGeometricPhaseProduct (bookUnitize (w.val (bookLevelBase b))) (bookUnitize (bookLevelRatio b w.val)) := by
  have hn : w.val (bookLevelOther b) ≠ 0 := by
    rw [← bookLevelBase_reverse b]
    exact hv
  have hr : bookLevelRatio b w.val ≠ 0 := div_ne_zero hn hw
  rw [bookAuthorOriginalSlot_ratio b w hw]
  exact bookUnitize_multiplicative hw hr

def bookAuthorSphereClutchingChange (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    BookAuthorSphereClutchingProduct :=
  (bookGeometricPhaseProduct q.1 (bookAuthorSphereClutchingCoefficient b q.2),q.2)

theorem bookAuthorSphereClutchingChange_left_inverse (b : Bool) :
    LeftInverse (bookAuthorSphereClutchingChange (!b)) (bookAuthorSphereClutchingChange b) := by
  intro q
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  change (q.1.val * (bookAuthorSphereClutchingCoefficient b q.2).val) *
      (bookAuthorSphereClutchingCoefficient (!b) q.2).val = q.1.val
  rw [mul_assoc,bookAuthorSphereClutchingCoefficient_product,mul_one]

theorem bookAuthorSphereClutchingChange_contMDiff (b : Bool) :
    ContMDiff IPC IPC ∞ (bookAuthorSphereClutchingChange b) := by
  have hc : ContMDiff IPC IP ∞ (fun q : BookAuthorSphereClutchingProduct =>
      bookAuthorSphereClutchingCoefficient b q.2) :=
    (bookAuthorSphereClutchingCoefficient_contMDiff b).comp contMDiff_snd
  have hp := bookNativeGeometricPhaseProduct_contMDiff.comp (contMDiff_fst.prodMk hc)
  exact hp.prodMk contMDiff_snd

def bookAuthorSphereClutchingDiffeomorph (b : Bool) :
    BookAuthorSphereClutchingProduct ≃ₘ⟮IPC,IPC⟯ BookAuthorSphereClutchingProduct where
  toEquiv := {
    toFun := bookAuthorSphereClutchingChange b
    invFun := bookAuthorSphereClutchingChange (!b)
    left_inv := bookAuthorSphereClutchingChange_left_inverse b
    right_inv := by
      intro q
      simpa only [Bool.not_not] using bookAuthorSphereClutchingChange_left_inverse (!b) q
  }
  contMDiff_toFun := bookAuthorSphereClutchingChange_contMDiff b
  contMDiff_invFun := bookAuthorSphereClutchingChange_contMDiff (!b)

/-- The original w from the source product remains literally the same
w when regarded in the opposite open preimage. -/
def bookAuthorSphereClutchingActualLevelPoint (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    bookAuthorLevelPhaseOpen (!b) := by
  let x : BookAuthorPhaseSphereProduct b := (q.1,bookAuthorSphereOverlapPoint b q.2)
  let w := (bookAuthorSpherePhaseProductDiffeomorph b x).val
  refine ⟨w,(bookAuthorNativeProjection_in_chart_iff (!b) w).mp ?_⟩
  rw [show bookAuthorNativeProjection w = q.2.val from
    bookAuthorSpherePhaseProductDiffeomorph_actual_base b x]
  exact (bookAuthorSphereOverlapPoint (!b) q.2).property

/-- The displayed smooth map is the true north/south chart
transition: take the source product's original point, then actually
read it in the opposite product. The physical p is unchanged. -/
theorem bookAuthorSphereActualClutching (b : Bool) (q : BookAuthorSphereClutchingProduct) :
    (bookAuthorSpherePhaseProductDiffeomorph (!b)).symm (bookAuthorSphereClutchingActualLevelPoint b q) =
      ((bookAuthorSphereClutchingDiffeomorph b q).1,bookAuthorSphereOverlapPoint (!b) q.2) := by
  let x : BookAuthorPhaseSphereProduct b := (q.1,bookAuthorSphereOverlapPoint b q.2)
  let W := bookAuthorSpherePhaseProductDiffeomorph b x
  have hp : bookAuthorNativeProjection W.val = q.2.val :=
    bookAuthorSpherePhaseProductDiffeomorph_actual_base b x
  have hu : bookUnitize (W.val.val (bookLevelBase b)) = q.1 :=
    congrArg (Prod.fst : BookAuthorPhaseSphereProduct b → BookUnitPhase)
      ((bookAuthorSpherePhaseProductDiffeomorph b).toEquiv.left_inv x)
  have H := bookAuthorOriginalPhase_swap b W.val W.property
    (bookAuthorSphereClutchingActualLevelPoint b q).property
  refine Prod.ext ?_ (Subtype.ext hp)
  change bookUnitize (W.val.val (bookLevelBase (!b))) =
    bookGeometricPhaseProduct q.1 (bookUnitize (bookSphereTwoCharts b q.2.val))
  rw [H,hu,← bookAuthorNativeProjection_chartRatio b W.val W.property,hp]

#print axioms bookAuthorOriginalSlot_ratio
#print axioms bookAuthorOriginalPhase_swap
#print axioms bookAuthorSphereClutchingChange_left_inverse
#print axioms bookAuthorSphereClutchingChange_contMDiff
#print axioms bookAuthorSphereClutchingDiffeomorph
#print axioms bookAuthorSphereClutchingActualLevelPoint
#print axioms bookAuthorSphereActualClutching
end CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
