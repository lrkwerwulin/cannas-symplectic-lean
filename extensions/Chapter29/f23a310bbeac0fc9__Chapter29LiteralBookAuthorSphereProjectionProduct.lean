import CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
import CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1750000
noncomputable section

open Set Function Filter Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

def bookAuthorSphereChartOpen (b : Bool) : TopologicalSpace.Opens BookRoundSphere :=
  ⟨(bookSphereTwoCharts b).source,(bookSphereTwoCharts b).open_source⟩

theorem bookAuthorNativeProjection_in_chart_iff (b : Bool) (w : BookAuthorIntervalLevel) :
    bookAuthorNativeProjection w ∈ bookAuthorSphereChartOpen b ↔ w ∈ bookLevelWindow b := by
  cases b
  · exact bookAuthorSphereNorthChart_source_original w
  · exact bookAuthorSphereSouthChart_source_original w

theorem bookAuthorLevelPhaseOpen_saturated (b : Bool) :
    (bookAuthorLevelPhaseOpen b : Set BookAuthorIntervalLevel) =
      bookAuthorNativeProjection ⁻¹' (bookAuthorSphereChartOpen b : Set BookRoundSphere) := by
  ext w
  exact (bookAuthorNativeProjection_in_chart_iff b w).symm

theorem bookAuthorNativeProjection_chartRatio (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) :
    bookSphereTwoCharts b (bookAuthorNativeProjection w) = bookLevelRatio b w.val := by
  cases b
  · exact bookAuthorSphereNorthChart_ratio w hw
  · exact bookAuthorSphereSouthChart_ratio w hw

/-- Forgetting the *same* diagonal phase really projects onto the
given physical sphere chart under the original quotient map. -/
theorem bookAuthorNativeProjection_phaseRatioParameter (b : Bool) (q : BookUnitPhase × ℂ) :
    bookAuthorNativeProjection (bookLevelPhaseRatioParameter b q) =
      (bookSphereTwoCharts b).symm q.2 := by
  let e := bookSphereTwoCharts b
  let w := bookLevelPhaseRatioParameter b q
  have hw : w ∈ bookLevelWindow b := bookLevelPhaseRatioParameter_mem b q
  have hp : bookAuthorNativeProjection w ∈ e.source :=
    (bookAuthorNativeProjection_in_chart_iff b w).mpr hw
  have hζ : e (bookAuthorNativeProjection w) = q.2 := by
    rw [show e = bookSphereTwoCharts b from rfl,bookAuthorNativeProjection_chartRatio b w hw]
    exact congrArg Prod.snd (bookLevelPhaseRatioReadout_parameter b q)
  exact (e.left_inv hp).symm.trans (congrArg e.symm hζ)

def bookAuthorSphereProjectionWindow (b : Bool) (w : bookAuthorLevelPhaseOpen b) :
    bookAuthorSphereChartOpen b :=
  ⟨bookAuthorNativeProjection w.val,(bookAuthorNativeProjection_in_chart_iff b w.val).mpr w.property⟩

theorem bookAuthorSphereProjectionWindow_contMDiff (b : Bool) :
    ContMDiff IZ IC ∞ (bookAuthorSphereProjectionWindow b) := by
  apply (ContMDiff.subtypeVal_comp_iff (bookAuthorSphereChartOpen b) _).mp
  exact bookAuthorNativeProjection_contMDiff.comp
    (contMDiff_subtype_val (U := bookAuthorLevelPhaseOpen b))

theorem bookAuthorSphereChartOpen_coord_contMDiff (b : Bool) :
    ContMDiff IC IC ∞ (fun p : bookAuthorSphereChartOpen b => bookSphereTwoCharts b p.val) := by
  intro p
  have he := IsManifold.subset_maximalAtlas (I := IC) (n := ∞) (bookSphereTwoCharts_mem_atlas b)
  exact (contMDiffAt_of_mem_maximalAtlas he p.property).comp p
    (contMDiff_subtype_val (I := IC) (U := bookAuthorSphereChartOpen b)).contMDiffAt

abbrev BookAuthorPhaseSphereProduct (b : Bool) := BookUnitPhase × (bookAuthorSphereChartOpen b)

def bookAuthorSpherePhaseProductParameter (b : Bool) (q : BookAuthorPhaseSphereProduct b) :
    bookAuthorLevelPhaseOpen b :=
  ⟨bookLevelPhaseRatioParameter b (q.1,bookSphereTwoCharts b q.2.val),
    bookLevelPhaseRatioParameter_mem b (q.1,bookSphereTwoCharts b q.2.val)⟩

def bookAuthorSpherePhaseProductReadout (b : Bool) (w : bookAuthorLevelPhaseOpen b) :
    BookAuthorPhaseSphereProduct b :=
  (bookUnitize (w.val.val (bookLevelBase b)),bookAuthorSphereProjectionWindow b w)

theorem bookAuthorSpherePhaseProduct_project (b : Bool) (q : BookAuthorPhaseSphereProduct b) :
    bookAuthorSphereProjectionWindow b (bookAuthorSpherePhaseProductParameter b q) = q.2 := by
  apply Subtype.ext
  exact (bookAuthorNativeProjection_phaseRatioParameter b
    (q.1,bookSphereTwoCharts b q.2.val)).trans ((bookSphereTwoCharts b).left_inv q.2.property)

theorem bookAuthorSpherePhaseProduct_readout_parameter (b : Bool) (q : BookAuthorPhaseSphereProduct b) :
    bookAuthorSpherePhaseProductReadout b (bookAuthorSpherePhaseProductParameter b q) = q := by
  refine Prod.ext ?_ (bookAuthorSpherePhaseProduct_project b q)
  exact congrArg (Prod.fst : BookUnitPhase × ℂ → BookUnitPhase)
    (bookLevelPhaseRatioReadout_parameter b (q.1,bookSphereTwoCharts b q.2.val))

theorem bookAuthorSpherePhaseProduct_parameter_readout (b : Bool) (w : bookAuthorLevelPhaseOpen b) :
    bookAuthorSpherePhaseProductParameter b (bookAuthorSpherePhaseProductReadout b w) = w := by
  apply Subtype.ext
  change bookLevelPhaseRatioParameter b
    (bookUnitize (w.val.val (bookLevelBase b)),bookSphereTwoCharts b (bookAuthorNativeProjection w.val)) = w.val
  rw [bookAuthorNativeProjection_chartRatio b w.val w.property]
  exact bookLevelPhaseRatioParameter_readout b w.val w.property

/-- This is the actual inverse pair over the actual target open window,
not a produced product carrying a substitute projection. -/
def bookAuthorSpherePhaseProductEquiv (b : Bool) :
    BookAuthorPhaseSphereProduct b ≃ (bookAuthorLevelPhaseOpen b) where
  toFun := bookAuthorSpherePhaseProductParameter b
  invFun := bookAuthorSpherePhaseProductReadout b
  left_inv := bookAuthorSpherePhaseProduct_readout_parameter b
  right_inv := bookAuthorSpherePhaseProduct_parameter_readout b

#print axioms bookAuthorNativeProjection_in_chart_iff
#print axioms bookAuthorLevelPhaseOpen_saturated
#print axioms bookAuthorNativeProjection_chartRatio
#print axioms bookAuthorNativeProjection_phaseRatioParameter
#print axioms bookAuthorSphereProjectionWindow_contMDiff
#print axioms bookAuthorSphereChartOpen_coord_contMDiff
#print axioms bookAuthorSpherePhaseProduct_project
#print axioms bookAuthorSpherePhaseProductEquiv
end CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
