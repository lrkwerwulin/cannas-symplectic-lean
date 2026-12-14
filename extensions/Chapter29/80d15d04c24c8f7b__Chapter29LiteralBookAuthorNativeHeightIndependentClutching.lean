import CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
import CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2250000
noncomputable section

open Set Function Topology Complex ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookSphereScalarInverse
open CannasHarness.Chapter29LiteralBookSphereVariableBand
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereActualClutching
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IRR" => ModelWithCorners.prod IR IR
local notation "IRRR" => ModelWithCorners.prod IR IRR
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

private theorem authorCollarUnit_ne_zero (u : BookUnitPhase) : u.val ≠ 0 := by
  intro h
  simpa only [h,norm_zero,zero_ne_one] using bookPhase_norm u

private theorem authorCollarUnit_inv (u : BookUnitPhase) : u.val⁻¹ = conj u.val := by
  apply mul_left_cancel₀ (authorCollarUnit_ne_zero u)
  rw [mul_inv_cancel₀ (authorCollarUnit_ne_zero u),Complex.mul_conj,bookPhase_normSq,Complex.ofReal_one]

private theorem authorCollarUnitize_pos_scale (r : ℝ) (hr : 0 < r) (u : BookUnitPhase) :
    bookUnitize ((r : ℂ)*u.val) = u := by
  apply Subtype.ext
  change bookUnitizeValue ((r : ℂ)*u.val) = u.val
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [bookUnitizeValue_of_ne (mul_ne_zero hn (authorCollarUnit_ne_zero u)),norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hr.le,bookPhase_norm,mul_one]
  exact mul_div_cancel_left₀ _ hn

theorem bookAuthorCollarNorthRadius_pos (x : BookPhaseHeight) :
    0 < literalBandNorthRadius x.2.val := by
  apply div_pos (literalBandRadius_pos _ x.2.property)
  linarith [x.2.property.1]

/-- Exact stereographic radii through the entire physical collar;
the complex north and south directions are inverse unit phases. -/
theorem bookAuthorCollarStereographic_north (x : BookPhaseHeight) :
    bookAuthorSphereOverlapRatio false (bookAuthorPhysicalCollarPoint x) =
      (literalBandNorthRadius x.2.val : ℂ) * x.1.val :=
  bookOpenBandLatitude_north x

theorem bookAuthorCollarStereographic_south (x : BookPhaseHeight) :
    bookAuthorSphereOverlapRatio true (bookAuthorPhysicalCollarPoint x) =
      (((literalBandNorthRadius x.2.val)⁻¹ : ℝ) : ℂ) * conj x.1.val := by
  have h := bookAuthorSphereOverlapRatio_reverse false (bookAuthorPhysicalCollarPoint x)
  change bookAuthorSphereOverlapRatio true (bookAuthorPhysicalCollarPoint x) =
    (bookAuthorSphereOverlapRatio false (bookAuthorPhysicalCollarPoint x))⁻¹ at h
  rw [h,bookAuthorCollarStereographic_north,mul_inv_rev,authorCollarUnit_inv,← Complex.ofReal_inv,mul_comm]

def bookAuthorCollarSignedPhase (b : Bool) (u : BookUnitPhase) : BookUnitPhase :=
  if b then bookPhasePoint (conj u.val) (by rw [Complex.norm_conj,bookPhase_norm]) else u

/-- The actual smooth phase multiplier is independent of height,
not merely of this form after imposing height zero. -/
theorem bookAuthorCollarClutchingCoefficient (b : Bool) (x : BookPhaseHeight) :
    bookAuthorSphereClutchingCoefficient b (bookAuthorPhysicalCollarPoint x) =
      bookAuthorCollarSignedPhase b x.1 := by
  have hn : bookAuthorSphereClutchingCoefficient false (bookAuthorPhysicalCollarPoint x) = x.1 := by
    rw [bookAuthorSphereClutchingCoefficient,bookAuthorCollarStereographic_north]
    exact authorCollarUnitize_pos_scale _ (bookAuthorCollarNorthRadius_pos x) x.1
  cases b
  · exact hn
  · have hx : ‖conj x.1.val‖ = 1 := by rw [Complex.norm_conj,bookPhase_norm]
    change bookAuthorSphereClutchingCoefficient true (bookAuthorPhysicalCollarPoint x) =
      bookPhasePoint (conj x.1.val) hx
    apply Subtype.ext
    have hp := bookAuthorSphereClutchingCoefficient_product true (bookAuthorPhysicalCollarPoint x)
    change (bookAuthorSphereClutchingCoefficient true (bookAuthorPhysicalCollarPoint x)).val *
      (bookAuthorSphereClutchingCoefficient false (bookAuthorPhysicalCollarPoint x)).val = 1 at hp
    rw [hn] at hp
    have hc : (conj x.1.val)*x.1.val = 1 := by
      rw [mul_comm,Complex.mul_conj,bookPhase_normSq,Complex.ofReal_one]
    exact mul_right_cancel₀ (authorCollarUnit_ne_zero x.1) (hp.trans hc.symm)

theorem bookAuthorCollarSignedPhase_clock (b : Bool) (t : ℝ) :
    bookAuthorCollarSignedPhase b (bookSpherePeriodPhase t) =
      bookSpherePeriodPhase (if b then -t else t) := by
  let x : BookPhaseHeight := (bookSpherePeriodPhase t,⟨0,bookAuthorEquator_zero_mem⟩)
  have he : bookAuthorPhysicalCollarPoint x =
      bookAuthorSphereEquatorOverOverlap (bookSpherePeriodPhase t) := Subtype.ext rfl
  change bookAuthorCollarSignedPhase b x.1 = _
  rw [← bookAuthorCollarClutchingCoefficient b x, he]
  cases b
  · exact bookAuthorSphereEquator_forward_clock t
  · exact bookAuthorSphereEquator_reverse_clock t

def bookAuthorNativeCollarChange (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    BookAuthorPhaseHeightCollar :=
  (bookGeometricPhaseProduct q.1 (bookAuthorCollarSignedPhase b q.2.1),q.2)

/-- This real overlap transformation represents the original w itself,
as the physical equator and both sides of it are crossed. -/
theorem bookAuthorNativeCollarChange_same_original (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorNativePhaseHeightCollar (!b) (bookAuthorNativeCollarChange b q) =
      bookAuthorNativePhaseHeightCollar b q := by
  change bookAuthorNativeBandParam (!b)
    (bookGeometricPhaseProduct q.1 (bookAuthorCollarSignedPhase b q.2.1),bookAuthorPhysicalCollarPoint q.2) =
      bookAuthorNativeBandParam b (q.1,bookAuthorPhysicalCollarPoint q.2)
  rw [← bookAuthorCollarClutchingCoefficient b q.2]
  exact bookAuthorNativeBandParam_switch b (q.1,bookAuthorPhysicalCollarPoint q.2)

def bookAuthorNativeCollarOverlapDiffeomorph (b : Bool) :
    BookAuthorPhaseHeightCollar ≃ₘ⟮IRRR,IRRR⟯ BookAuthorPhaseHeightCollar :=
  (bookAuthorNativePhaseHeightCollar b).trans (bookAuthorNativePhaseHeightCollar (!b)).symm

theorem bookAuthorNativeCollarOverlapDiffeomorph_formula (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    bookAuthorNativeCollarOverlapDiffeomorph b q = bookAuthorNativeCollarChange b q := by
  let E := bookAuthorNativePhaseHeightCollar (!b)
  apply E.injective
  change E (E.symm (bookAuthorNativePhaseHeightCollar b q)) = E (bookAuthorNativeCollarChange b q)
  exact (E.toEquiv.apply_symm_apply _).trans (bookAuthorNativeCollarChange_same_original b q).symm

theorem bookAuthorNativeCollarOverlapDiffeomorph_inverse_formula (b : Bool) (q : BookAuthorPhaseHeightCollar) :
    (bookAuthorNativeCollarOverlapDiffeomorph b).symm q = bookAuthorNativeCollarChange (!b) q := by
  let E := bookAuthorNativePhaseHeightCollar b
  apply E.injective
  change E (E.symm (bookAuthorNativePhaseHeightCollar (!b) q)) = E (bookAuthorNativeCollarChange (!b) q)
  have h := bookAuthorNativeCollarChange_same_original (!b) q
  rw [Bool.not_not] at h
  exact (E.toEquiv.apply_symm_apply _).trans h.symm

theorem bookAuthorNativeCollarChange_contMDiff (b : Bool) :
    ContMDiff IRRR IRRR ∞ (bookAuthorNativeCollarChange b) := by
  rw [show bookAuthorNativeCollarChange b = bookAuthorNativeCollarOverlapDiffeomorph b from
    funext fun q => (bookAuthorNativeCollarOverlapDiffeomorph_formula b q).symm]
  exact (bookAuthorNativeCollarOverlapDiffeomorph b).contMDiff

#print axioms bookAuthorCollarNorthRadius_pos
#print axioms bookAuthorCollarStereographic_north
#print axioms bookAuthorCollarStereographic_south
#print axioms bookAuthorCollarClutchingCoefficient
#print axioms bookAuthorCollarSignedPhase_clock
#print axioms bookAuthorNativeCollarChange_same_original
#print axioms bookAuthorNativeCollarOverlapDiffeomorph_formula
#print axioms bookAuthorNativeCollarOverlapDiffeomorph_inverse_formula
#print axioms bookAuthorNativeCollarChange_contMDiff
end CannasHarness.Chapter29LiteralBookAuthorNativeHeightIndependentClutching
