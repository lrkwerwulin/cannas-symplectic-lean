import CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
import Mathlib.Geometry.Manifold.Diffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1850000
noncomputable section

open Set Function Filter Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IPC" => ModelWithCorners.prod IP IC
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

theorem bookAuthorSpherePhaseProduct_parameter_contMDiff (b : Bool) :
    ContMDiff IPC IZ ∞ (bookAuthorSpherePhaseProductParameter b) := by
  apply (ContMDiff.subtypeVal_comp_iff (bookAuthorLevelPhaseOpen b) _).mp
  have hc : ContMDiff IPC IC ∞ (fun q : BookAuthorPhaseSphereProduct b => bookSphereTwoCharts b q.2.val) :=
    (bookAuthorSphereChartOpen_coord_contMDiff b).comp contMDiff_snd
  exact (bookAuthorPhaseRatioParameter_native_contMDiff b).comp (contMDiff_fst.prodMk hc)

theorem bookAuthorSpherePhaseProduct_readout_contMDiff (b : Bool) :
    ContMDiff IZ IPC ∞ (bookAuthorSpherePhaseProductReadout b) :=
  (bookAuthorLevelPhaseReadout_contMDiff b).prodMk (bookAuthorSphereProjectionWindow_contMDiff b)

/-- Over each genuine open sphere chart the actual original smooth
zero level is a product with the actual native geometric circle. -/
def bookAuthorSpherePhaseProductDiffeomorph (b : Bool) :
    BookAuthorPhaseSphereProduct b ≃ₘ⟮IPC,IZ⟯ (bookAuthorLevelPhaseOpen b) where
  toEquiv := bookAuthorSpherePhaseProductEquiv b
  contMDiff_toFun := bookAuthorSpherePhaseProduct_parameter_contMDiff b
  contMDiff_invFun := bookAuthorSpherePhaseProduct_readout_contMDiff b

theorem bookAuthorSpherePhaseProductDiffeomorph_second (b : Bool) :
    bookAuthorSphereProjectionWindow b ∘ bookAuthorSpherePhaseProductDiffeomorph b =
      (Prod.snd : BookAuthorPhaseSphereProduct b → bookAuthorSphereChartOpen b) :=
  funext (bookAuthorSpherePhaseProduct_project b)

theorem bookAuthorSpherePhaseProductDiffeomorph_actual_base (b : Bool) (q : BookAuthorPhaseSphereProduct b) :
    bookAuthorNativeProjection (bookAuthorSpherePhaseProductDiffeomorph b q).val = q.2.val :=
  congrArg Subtype.val (bookAuthorSpherePhaseProduct_project b q)

/-- On the physical chart choose any one phase, including the exact
phase of a given original w instead of always the positive section. -/
def bookAuthorNativeProjectionSection (b : Bool) (u : BookUnitPhase)
    (p : bookAuthorSphereChartOpen b) : BookAuthorIntervalLevel :=
  (bookAuthorSpherePhaseProductDiffeomorph b (u,p)).val

theorem bookAuthorNativeProjectionSection_contMDiff (b : Bool) (u : BookUnitPhase) :
    ContMDiff IC IZ ∞ (bookAuthorNativeProjectionSection b u) := by
  have h : ContMDiff IC IPC ∞ (fun p : bookAuthorSphereChartOpen b => (u,p)) :=
    contMDiff_const.prodMk contMDiff_id
  exact (contMDiff_subtype_val (U := bookAuthorLevelPhaseOpen b)).comp
    ((bookAuthorSpherePhaseProduct_parameter_contMDiff b).comp h)

theorem bookAuthorNativeProjectionSection_right_inv (b : Bool) (u : BookUnitPhase)
    (p : bookAuthorSphereChartOpen b) :
    bookAuthorNativeProjection (bookAuthorNativeProjectionSection b u p) = p.val :=
  bookAuthorSpherePhaseProductDiffeomorph_actual_base b (u,p)

theorem bookAuthorNativeProjectionSection_through (b : Bool) (w : bookAuthorLevelPhaseOpen b) :
    bookAuthorNativeProjectionSection b (bookUnitize (w.val.val (bookLevelBase b)))
      (bookAuthorSphereProjectionWindow b w) = w.val :=
  congrArg Subtype.val (bookAuthorSpherePhaseProduct_parameter_readout b w)

/-- Every original level point, at the poles as well as on the regular
height band, belongs to the image of an actual local smooth section
through that exact point on the unchanged sphere. -/
theorem bookAuthorNativeProjection_localSection_through_every (w : BookAuthorIntervalLevel) :
    ∃ b : Bool, ∃ hp : bookAuthorNativeProjection w ∈ bookAuthorSphereChartOpen b,
      ∃ s : (bookAuthorSphereChartOpen b) → BookAuthorIntervalLevel,
        ContMDiff IC IZ ∞ s ∧
        (∀ p : bookAuthorSphereChartOpen b, bookAuthorNativeProjection (s p) = p.val) ∧
        s ⟨bookAuthorNativeProjection w,hp⟩ = w := by
  obtain ⟨b,hw⟩ : ∃ b : Bool, w ∈ bookLevelWindow b := by
    rcases bookLevelWindow_cover w with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let W : bookAuthorLevelPhaseOpen b := ⟨w,hw⟩
  let u := bookUnitize (w.val (bookLevelBase b))
  refine ⟨b,(bookAuthorNativeProjection_in_chart_iff b w).mpr hw,bookAuthorNativeProjectionSection b u,
    bookAuthorNativeProjectionSection_contMDiff b u,bookAuthorNativeProjectionSection_right_inv b u,?_⟩
  exact bookAuthorNativeProjectionSection_through b W

#print axioms bookAuthorSpherePhaseProduct_parameter_contMDiff
#print axioms bookAuthorSpherePhaseProduct_readout_contMDiff
#print axioms bookAuthorSpherePhaseProductDiffeomorph
#print axioms bookAuthorSpherePhaseProductDiffeomorph_second
#print axioms bookAuthorSpherePhaseProductDiffeomorph_actual_base
#print axioms bookAuthorNativeProjectionSection_contMDiff
#print axioms bookAuthorNativeProjectionSection_right_inv
#print axioms bookAuthorNativeProjectionSection_through
#print axioms bookAuthorNativeProjection_localSection_through_every
end CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
