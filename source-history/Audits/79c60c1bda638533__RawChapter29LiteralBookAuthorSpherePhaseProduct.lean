import CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Complex
open scoped ContDiff Manifold
namespace RawChapter29LiteralBookAuthorSpherePhaseProduct
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,ℝ × ℂ)
local notation "IPC" => ModelWithCorners.prod IP IC
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold
local instance : ChartedSpace (ℝ × ℂ) BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

theorem actual_north_saturation (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) ∈ bookAuthorSphereChartOpen false ↔
      w.val 0 ≠ 0 := bookAuthorNativeProjection_in_chart_iff false w

theorem actual_south_saturation (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) ∈ bookAuthorSphereChartOpen true ↔
      w.val 1 ≠ 0 := bookAuthorNativeProjection_in_chart_iff true w

def actual_phase_sphere_product (b : Bool) :
    (BookUnitPhase × bookAuthorSphereChartOpen b) ≃ₘ⟮IPC,IZ⟯ bookAuthorLevelPhaseOpen b :=
  bookAuthorSpherePhaseProductDiffeomorph b

theorem actual_product_back_phase (b : Bool) (w : bookAuthorLevelPhaseOpen b) :
    ((bookAuthorSpherePhaseProductDiffeomorph b).symm w).1 =
      bookUnitize (w.val.val (bookLevelBase b)) := rfl

theorem actual_product_forgets_phase (b : Bool) (u : BookUnitPhase) (p : bookAuthorSphereChartOpen b) :
    bookAuthorDiagonalSphereHomeomorph
      (bookAuthorOrbitProjection (bookAuthorSpherePhaseProductDiffeomorph b (u,p)).val) = p.val :=
  bookAuthorSpherePhaseProductDiffeomorph_actual_base b (u,p)

theorem actual_product_projection_is_snd (b : Bool) :
    bookAuthorSphereProjectionWindow b ∘ bookAuthorSpherePhaseProductDiffeomorph b =
      (Prod.snd : BookAuthorPhaseSphereProduct b → bookAuthorSphereChartOpen b) :=
  bookAuthorSpherePhaseProductDiffeomorph_second b

theorem every_original_point_has_native_section (w : BookAuthorIntervalLevel) :
    ∃ b : Bool, ∃ hw : bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w) ∈
      bookAuthorSphereChartOpen b,
      ∃ s : (bookAuthorSphereChartOpen b) → BookAuthorIntervalLevel,
        ContMDiff IC IZ ∞ s ∧
        (∀ p : bookAuthorSphereChartOpen b,
          bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (s p)) = p.val) ∧
        s ⟨bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w),hw⟩ = w :=
  bookAuthorNativeProjection_localSection_through_every w

theorem actual_diagonal_multiplies_phase_only (b : Bool) (v : BookUnitPhase) (q : BookAuthorPhaseSphereProduct b) :
    (bookAuthorSpherePhaseProductDiffeomorph b (bookGeometricPhaseProduct v q.1,q.2)).val.val =
      v.val • (bookAuthorSpherePhaseProductDiffeomorph b q).val.val :=
  bookAuthorSpherePhaseProductDiffeomorph_diagonal b v q

theorem actual_diagonal_clock_keeps_chart_base (b : Bool) (t : ℝ) (q : BookAuthorPhaseSphereProduct b) :
    bookAuthorDiagonalPeriodOrbit (bookAuthorSpherePhaseProductDiffeomorph b q).val t =
      (bookAuthorSpherePhaseProductDiffeomorph b
        (bookGeometricPhaseProduct (bookSpherePeriodPhase t) q.1,q.2)).val :=
  (bookAuthorSpherePhaseProductDiffeomorph_period_one b t q).symm

#print axioms actual_north_saturation
#print axioms actual_south_saturation
#print axioms actual_phase_sphere_product
#print axioms actual_product_back_phase
#print axioms actual_product_forgets_phase
#print axioms actual_product_projection_is_snd
#print axioms every_original_point_has_native_section
#print axioms actual_diagonal_multiplies_phase_only
#print axioms actual_diagonal_clock_keeps_chart_base
end RawChapter29LiteralBookAuthorSpherePhaseProduct
