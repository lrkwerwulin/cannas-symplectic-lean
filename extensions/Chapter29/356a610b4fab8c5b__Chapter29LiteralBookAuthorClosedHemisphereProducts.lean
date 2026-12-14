import CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
import CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1950000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorClosedHemisphereProducts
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
open CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

abbrev BookAuthorClosedHemisphereLevel (b : Bool) :=
  ↥(bookAuthorNativeProjection ⁻¹' bookPhysicalHemisphereSet b)

abbrev BookAuthorClosedHemisphereProduct (b : Bool) := BookUnitPhase × BookPhysicalHemisphere b

def bookAuthorClosedHemisphereOpenInput (b : Bool) (q : BookAuthorClosedHemisphereProduct b) :
    BookAuthorPhaseSphereProduct b :=
  (q.1,bookPhysicalHemisphereChartPoint b q.2)

def bookAuthorClosedHemisphereParameter (b : Bool) (q : BookAuthorClosedHemisphereProduct b) :
    BookAuthorClosedHemisphereLevel b :=
  ⟨(bookAuthorSpherePhaseProductDiffeomorph b (bookAuthorClosedHemisphereOpenInput b q)).val,by
    change bookAuthorNativeProjection _ ∈ bookPhysicalHemisphereSet b
    rw [bookAuthorSpherePhaseProductDiffeomorph_actual_base]
    exact q.2.property⟩

theorem bookAuthorClosedHemisphereParameter_base (b : Bool) (q : BookAuthorClosedHemisphereProduct b) :
    bookAuthorNativeProjection (bookAuthorClosedHemisphereParameter b q).val = q.2.val :=
  bookAuthorSpherePhaseProductDiffeomorph_actual_base b (bookAuthorClosedHemisphereOpenInput b q)

def bookAuthorClosedHemisphereBase (b : Bool) (w : BookAuthorClosedHemisphereLevel b) :
    BookPhysicalHemisphere b :=
  ⟨bookAuthorNativeProjection w.val,w.property⟩

def bookAuthorClosedHemisphereLevelOpenPoint (b : Bool) (w : BookAuthorClosedHemisphereLevel b) :
    bookAuthorLevelPhaseOpen b :=
  ⟨w.val,(bookAuthorNativeProjection_in_chart_iff b w.val).mp
    (bookPhysicalHemisphere_mem_chart b (bookAuthorClosedHemisphereBase b w))⟩

def bookAuthorClosedHemisphereReadout (b : Bool) (w : BookAuthorClosedHemisphereLevel b) :
    BookAuthorClosedHemisphereProduct b :=
  (bookUnitize (w.val.val (bookLevelBase b)),bookAuthorClosedHemisphereBase b w)

theorem bookAuthorClosedHemisphereReadout_left_inv (b : Bool) :
    LeftInverse (bookAuthorClosedHemisphereReadout b) (bookAuthorClosedHemisphereParameter b) := by
  intro q
  refine Prod.ext ?_ (Subtype.ext (bookAuthorClosedHemisphereParameter_base b q))
  exact congrArg (Prod.fst : BookAuthorPhaseSphereProduct b → BookUnitPhase)
    ((bookAuthorSpherePhaseProductDiffeomorph b).toEquiv.left_inv (bookAuthorClosedHemisphereOpenInput b q))

theorem bookAuthorClosedHemisphereReadout_right_inv (b : Bool) :
    RightInverse (bookAuthorClosedHemisphereReadout b) (bookAuthorClosedHemisphereParameter b) := by
  intro w
  let W := bookAuthorClosedHemisphereLevelOpenPoint b w
  have hq : bookAuthorClosedHemisphereOpenInput b (bookAuthorClosedHemisphereReadout b w) =
      (bookAuthorSpherePhaseProductDiffeomorph b).symm W :=
    Prod.ext rfl (Subtype.ext rfl)
  apply Subtype.ext
  change (bookAuthorSpherePhaseProductDiffeomorph b
    (bookAuthorClosedHemisphereOpenInput b (bookAuthorClosedHemisphereReadout b w))).val = w.val
  rw [hq]
  exact congrArg Subtype.val ((bookAuthorSpherePhaseProductDiffeomorph b).toEquiv.apply_symm_apply W)

theorem bookAuthorClosedHemisphereParameter_continuous (b : Bool) :
    Continuous (bookAuthorClosedHemisphereParameter b) := by
  have hI : Continuous (bookAuthorClosedHemisphereOpenInput b) :=
    continuous_fst.prodMk ((bookPhysicalHemisphereChartPoint_continuous b).comp continuous_snd)
  have hF := (bookAuthorSpherePhaseProduct_parameter_contMDiff b).continuous.comp hI
  exact (continuous_subtype_val.comp hF).subtype_mk _

theorem bookAuthorClosedHemisphereReadout_continuous (b : Bool) :
    Continuous (bookAuthorClosedHemisphereReadout b) := by
  have hW : Continuous (bookAuthorClosedHemisphereLevelOpenPoint b) := continuous_subtype_val.subtype_mk _
  have h₀ := (bookAuthorLevelPhaseReadout_contMDiff b).continuous.comp hW
  have h₁ : Continuous (bookAuthorClosedHemisphereBase b) :=
    (bookAuthorNativeProjection_contMDiff.continuous.comp continuous_subtype_val).subtype_mk _
  exact h₀.prodMk h₁

/-- The existing open phase product restricts to the actual closed
hemisphere preimage with its inherited topology. -/
def bookAuthorClosedHemisphereProductHomeomorph (b : Bool) :
    BookAuthorClosedHemisphereProduct b ≃ₜ BookAuthorClosedHemisphereLevel b where
  toFun := bookAuthorClosedHemisphereParameter b
  invFun := bookAuthorClosedHemisphereReadout b
  left_inv := bookAuthorClosedHemisphereReadout_left_inv b
  right_inv := bookAuthorClosedHemisphereReadout_right_inv b
  continuous_toFun := bookAuthorClosedHemisphereParameter_continuous b
  continuous_invFun := bookAuthorClosedHemisphereReadout_continuous b

theorem bookAuthorClosedHemisphereParameter_period (b : Bool) (t : ℝ)
    (q : BookAuthorClosedHemisphereProduct b) :
    (bookAuthorClosedHemisphereParameter b (bookGeometricPhaseProduct (bookSpherePeriodPhase t) q.1,q.2)).val =
      bookAuthorDiagonalPeriodOrbit (bookAuthorClosedHemisphereParameter b q).val t :=
  bookAuthorSpherePhaseProductDiffeomorph_period_one b t (bookAuthorClosedHemisphereOpenInput b q)

#print axioms bookAuthorClosedHemisphereParameter_base
#print axioms bookAuthorClosedHemisphereReadout_left_inv
#print axioms bookAuthorClosedHemisphereReadout_right_inv
#print axioms bookAuthorClosedHemisphereParameter_continuous
#print axioms bookAuthorClosedHemisphereReadout_continuous
#print axioms bookAuthorClosedHemisphereProductHomeomorph
#print axioms bookAuthorClosedHemisphereParameter_period
end CannasHarness.Chapter29LiteralBookAuthorClosedHemisphereProducts
