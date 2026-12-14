import CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
import CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereNoGlobalSection
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookSphereEquatorNoContinuousAngle
open CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk

local notation "IP" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : IsManifold IP ∞ BookUnitPhase := bookNativeUnitPhase_isManifold
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The local phase of the same section value under the original
phase/ratio product, in the true pivot slot of the chosen chart. -/
def bookAuthorSectionPhysicalPhase (σ : BookRoundSphere → BookAuthorIntervalLevel) (b : Bool)
    (p : bookAuthorSphereChartOpen b) : BookUnitPhase :=
  bookUnitize ((σ p.val).val (bookLevelBase b))

def bookAuthorSectionLevelWindow (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (hσ : RightInverse σ bookAuthorNativeProjection) (b : Bool) (p : bookAuthorSphereChartOpen b) :
    bookAuthorLevelPhaseOpen b :=
  ⟨σ p.val,(bookAuthorNativeProjection_in_chart_iff b _).mp (by rw [hσ p.val]; exact p.property)⟩

theorem bookAuthorSectionPhysicalPhase_readout (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (hσ : RightInverse σ bookAuthorNativeProjection) (b : Bool) (p : bookAuthorSphereChartOpen b) :
    ((bookAuthorSpherePhaseProductDiffeomorph b).symm (bookAuthorSectionLevelWindow σ hσ b p)).1 =
      bookAuthorSectionPhysicalPhase σ b p := rfl

theorem bookAuthorSectionPhysicalPhase_continuous (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (hc : Continuous σ) (hσ : RightInverse σ bookAuthorNativeProjection) (b : Bool) :
    Continuous (bookAuthorSectionPhysicalPhase σ b) := by
  have hw : Continuous (bookAuthorSectionLevelWindow σ hσ b) :=
    (hc.comp continuous_subtype_val).subtype_mk _
  exact (bookAuthorLevelPhaseReadout_contMDiff b).continuous.comp hw

/-- Both phases come from the same physical section value on the true
overlap; the quotient of its target and source phases is the actual
clutching multiplier. -/
theorem bookAuthorSectionPhysicalPhase_clutching (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (hσ : RightInverse σ bookAuthorNativeProjection) (b : Bool) (p : bookAuthorSphereChartOverlap) :
    bookAuthorSectionPhysicalPhase σ (!b) (bookAuthorSphereOverlapPoint (!b) p) =
      bookGeometricPhaseProduct (bookAuthorSectionPhysicalPhase σ b (bookAuthorSphereOverlapPoint b p))
        (bookAuthorSphereClutchingCoefficient b p) := by
  let w := σ p.val
  have hw (j : Bool) : w ∈ bookLevelWindow j :=
    (bookAuthorSectionLevelWindow σ hσ j (bookAuthorSphereOverlapPoint j p)).property
  change bookUnitize (w.val (bookLevelBase (!b))) = bookGeometricPhaseProduct
    (bookUnitize (w.val (bookLevelBase b))) (bookUnitize (bookSphereTwoCharts b p.val))
  rw [bookAuthorOriginalPhase_swap b w (hw b) (hw (!b)),
    ← bookAuthorNativeProjection_chartRatio b w (hw b),show bookAuthorNativeProjection w = p.val from hσ p.val]

def bookAuthorSectionHemispherePhase (σ : BookRoundSphere → BookAuthorIntervalLevel) (b : Bool) :
    BookPhysicalHemisphere b → BookUnitPhase :=
  bookAuthorSectionPhysicalPhase σ b ∘ bookPhysicalHemisphereChartPoint b

theorem bookAuthorSectionHemispherePhase_continuous (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (hc : Continuous σ) (hσ : RightInverse σ bookAuthorNativeProjection) (b : Bool) :
    Continuous (bookAuthorSectionHemispherePhase σ b) :=
  (bookAuthorSectionPhysicalPhase_continuous σ hc hσ b).comp (bookPhysicalHemisphereChartPoint_continuous b)

private theorem bookAuthorEquator_sectionPhase_match (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (b : Bool) (p : BookPhysicalLatitude 0) :
    bookAuthorSectionHemispherePhase σ b (bookPhysicalEquatorHemisphere b p) =
      bookAuthorSectionPhysicalPhase σ b (bookAuthorSphereOverlapPoint b (bookAuthorPhysicalEquatorIncl p)) := rfl

/-- The two real hemisphere lifts of a hypothetical original section,
subtracted in the actual direction of change, would give a single
continuous real angle for the true equatorial coefficient. -/
theorem bookAuthorSection_gives_equatorRealAngle (σ : BookRoundSphere → BookAuthorIntervalLevel)
    (hc : Continuous σ) (hσ : RightInverse σ bookAuthorNativeProjection) (b : Bool) :
    ∃ l : BookPhysicalLatitude 0 → ℝ, Continuous l ∧ ∀ p,
      bookSpherePeriodPhase (l p) = bookAuthorSphereClutchingCoefficient b (bookAuthorPhysicalEquatorIncl p) := by
  obtain ⟨l₀, hl₀, he₀⟩ := bookPhysicalHemisphere_has_continuous_realLift b
    (bookAuthorSectionHemispherePhase σ b) (bookAuthorSectionHemispherePhase_continuous σ hc hσ b)
  obtain ⟨l₁, hl₁, he₁⟩ := bookPhysicalHemisphere_has_continuous_realLift (!b)
    (bookAuthorSectionHemispherePhase σ (!b)) (bookAuthorSectionHemispherePhase_continuous σ hc hσ (!b))
  refine ⟨fun p => l₁ (bookPhysicalEquatorHemisphere (!b) p) - l₀ (bookPhysicalEquatorHemisphere b p),
    (hl₁.comp (bookPhysicalEquatorHemisphere_continuous (!b))).sub
      (hl₀.comp (bookPhysicalEquatorHemisphere_continuous b)),?_⟩
  intro p
  let t := l₀ (bookPhysicalEquatorHemisphere b p)
  let s := l₁ (bookPhysicalEquatorHemisphere (!b) p)
  have h₀ : bookSpherePeriodPhase t = bookAuthorSectionPhysicalPhase σ b
      (bookAuthorSphereOverlapPoint b (bookAuthorPhysicalEquatorIncl p)) :=
    (he₀ _).trans (bookAuthorEquator_sectionPhase_match σ b p)
  have h₁ : bookSpherePeriodPhase s = bookAuthorSectionPhysicalPhase σ (!b)
      (bookAuthorSphereOverlapPoint (!b) (bookAuthorPhysicalEquatorIncl p)) :=
    (he₁ _).trans (bookAuthorEquator_sectionPhase_match σ (!b) p)
  let c := bookAuthorSphereClutchingCoefficient b (bookAuthorPhysicalEquatorIncl p)
  have h : P s = P t * c.val := congrArg Subtype.val
    (h₁.trans ((bookAuthorSectionPhysicalPhase_clutching σ hσ b (bookAuthorPhysicalEquatorIncl p)).trans
      (congrArg (fun u => bookGeometricPhaseProduct u c) h₀.symm)))
  apply Subtype.ext
  change P (s - t) = c.val
  apply mul_left_cancel₀ (phaseClock_ne_zero t)
  rw [← phaseClock_add,show t+(s-t)=s by ring,h]

/-- On the original literal w zero level projected to the original
physical sphere, no continuous global right inverse exists. -/
theorem bookAuthorNativeProjection_no_continuous_section :
    ¬ ∃ σ : BookRoundSphere → BookAuthorIntervalLevel, Continuous σ ∧
      RightInverse σ bookAuthorNativeProjection := by
  rintro ⟨σ,hc,hσ⟩
  exact bookAuthorEquatorClutching_not_exists_continuousRealAngle false
    (bookAuthorSection_gives_equatorRealAngle σ hc hσ false)

/-- In particular the actual phase bundle has no product
homeomorphism over the identity of the physical sphere. -/
theorem bookAuthorNativeProjection_no_product_homeomorph :
    ¬ ∃ e : BookUnitPhase × BookRoundSphere ≃ₜ BookAuthorIntervalLevel,
      ∀ q, bookAuthorNativeProjection (e q) = q.2 := by
  rintro ⟨e,he⟩
  apply bookAuthorNativeProjection_no_continuous_section
  exact ⟨fun p => e (bookSpherePeriodPhase 0,p),
    e.continuous.comp (continuous_const.prodMk continuous_id), fun p => he (_,p)⟩

#print axioms bookAuthorSectionPhysicalPhase_readout
#print axioms bookAuthorSectionPhysicalPhase_continuous
#print axioms bookAuthorSectionPhysicalPhase_clutching
#print axioms bookAuthorSectionHemispherePhase_continuous
#print axioms bookAuthorSection_gives_equatorRealAngle
#print axioms bookAuthorNativeProjection_no_continuous_section
#print axioms bookAuthorNativeProjection_no_product_homeomorph
end CannasHarness.Chapter29LiteralBookAuthorSphereNoGlobalSection
