import CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
import CannasHarness.Chapter29LiteralBookIntervalSphereComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology Complex ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookAuthorSphereRatios

open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts

local notation "F" => bookAuthorDiagonalSphereHomeomorph
local notation "q" => bookAuthorOrbitProjection

/-- These are the actual sphere charts pulled back along the checked
homeomorphism on the original author-coordinate diagonal quotient. -/
def bookAuthorSphereNorthChart : OpenPartialHomeomorph BookAuthorDiagonalQuotient ℂ :=
  Homeomorph.transOpenPartialHomeomorph F bookNorthSphereChart

def bookAuthorSphereSouthChart : OpenPartialHomeomorph BookAuthorDiagonalQuotient ℂ :=
  Homeomorph.transOpenPartialHomeomorph F bookSouthSphereChart

theorem bookAuthorSphereNorthChart_on_actual_point (p : BookAuthorDiagonalQuotient) :
    bookAuthorSphereNorthChart p = bookNorthSphereChart (F p) := rfl

theorem bookAuthorSphereSouthChart_on_actual_point (p : BookAuthorDiagonalQuotient) :
    bookAuthorSphereSouthChart p = bookSouthSphereChart (F p) := rfl

theorem bookAuthorHeight_north_denominator (w : BookAuthorIntervalLevel) :
    1 + bookAuthorLevelHeight w = Real.pi * Complex.normSq (w.val 0) := by
  unfold bookAuthorLevelHeight
  ring

theorem bookAuthorHeight_south_denominator (w : BookAuthorIntervalLevel) :
    1 - bookAuthorLevelHeight w = Real.pi * Complex.normSq (w.val 1) := by
  unfold bookAuthorLevelHeight
  linarith [bookAuthorLevel_energy w]

theorem bookAuthorSphereNorthChart_source_original (w : BookAuthorIntervalLevel) :
    q w ∈ bookAuthorSphereNorthChart.source ↔ w.val 0 ≠ 0 := by
  change -1 < bookSphereHeight (F (q w)) ↔ _
  rw [bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorLevelSphere_height]
  have he : -1 < bookAuthorLevelHeight w ↔ 0 < 1 + bookAuthorLevelHeight w := by
    constructor <;> intro h <;> linarith
  rw [he,bookAuthorHeight_north_denominator,mul_pos_iff_of_pos_left Real.pi_pos,Complex.normSq_pos]

theorem bookAuthorSphereSouthChart_source_original (w : BookAuthorIntervalLevel) :
    q w ∈ bookAuthorSphereSouthChart.source ↔ w.val 1 ≠ 0 := by
  change F (q w) ∈ bookSouthSphereChart.source ↔ _
  rw [bookSouthSphereChart_source]
  change bookSphereHeight (F (q w)) < 1 ↔ _
  rw [bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorLevelSphere_height]
  have he : bookAuthorLevelHeight w < 1 ↔ 0 < 1 - bookAuthorLevelHeight w := by
    constructor <;> intro h <;> linarith
  rw [he,bookAuthorHeight_south_denominator,mul_pos_iff_of_pos_left Real.pi_pos,Complex.normSq_pos]

theorem bookAuthorSphereNorthChart_ratio (w : BookAuthorIntervalLevel) (hw : w.val 0 ≠ 0) :
    bookAuthorSphereNorthChart (q w) = w.val 1 / w.val 0 := by
  rw [bookAuthorSphereNorthChart_on_actual_point,bookNorthSphereChart_apply,
    bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorLevelSphere_horizontal,
    bookAuthorLevelSphere_height,bookAuthorHeight_north_denominator]
  unfold bookAuthorLevelHorizontal
  rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
  have hc := (map_ne_zero (starRingEnd ℂ)).2 hw
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hw,hc]

theorem bookAuthorSphereSouthChart_ratio (w : BookAuthorIntervalLevel) (hw : w.val 1 ≠ 0) :
    bookAuthorSphereSouthChart (q w) = w.val 0 / w.val 1 := by
  rw [bookAuthorSphereSouthChart_on_actual_point,bookSouthSphereChart_apply,
    bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorLevelSphere_horizontal,
    bookAuthorLevelSphere_height,bookAuthorHeight_south_denominator]
  unfold bookAuthorLevelHorizontal
  rw [map_mul,map_mul,Complex.conj_conj,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self]
  have hc := (map_ne_zero (starRingEnd ℂ)).2 hw
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,hw,hc]

theorem bookAuthorScope_phase_ne_zero (u : BookUnitPhase) : u.val ≠ 0 := by
  intro h
  have hn := bookPhase_norm u
  rw [h,norm_zero] at hn
  norm_num at hn

/-- On the literal positive-radius lift, the first chart's angular
factor is the original phase, with precisely the author radii ratio. -/
theorem bookAuthorNorthChart_phaseRadius (x : BookCylinder) (hx : -1 < x.2.val) :
    bookAuthorSphereNorthChart (q (bookAuthorPolarRepresentative x)) =
      ((bookSecondAuthorRadius x.2 / bookFirstAuthorRadius x.2 : ℝ) : ℂ) * x.1.val := by
  have hn : bookFirstAuthorRadius x.2 ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by linarith) Real.pi_pos)).ne'
  have hnc : (bookFirstAuthorRadius x.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  rw [bookAuthorSphereNorthChart_ratio _ hnc]
  change (bookSecondAuthorRadius x.2 : ℂ) * x.1.val / (bookFirstAuthorRadius x.2 : ℂ) = _
  rw [Complex.ofReal_div]
  field_simp [hnc]

/-- The other actual chart reads the inverse phase and the reciprocal
author radii ratio, without changing the physical height. -/
theorem bookAuthorSouthChart_phaseRadius (x : BookCylinder) (hx : x.2.val < 1) :
    bookAuthorSphereSouthChart (q (bookAuthorPolarRepresentative x)) =
      ((bookFirstAuthorRadius x.2 / bookSecondAuthorRadius x.2 : ℝ) : ℂ) * x.1.val⁻¹ := by
  have hn : bookSecondAuthorRadius x.2 ≠ 0 :=
    (Real.sqrt_pos.mpr (div_pos (by linarith) Real.pi_pos)).ne'
  have hnc : (bookSecondAuthorRadius x.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  have hu := bookAuthorScope_phase_ne_zero x.1
  rw [bookAuthorSphereSouthChart_ratio _ (mul_ne_zero hnc hu)]
  change (bookFirstAuthorRadius x.2 : ℂ) / ((bookSecondAuthorRadius x.2 : ℂ) * x.1.val) = _
  rw [Complex.ofReal_div]
  field_simp [hnc,hu]

#print axioms bookAuthorSphereNorthChart
#print axioms bookAuthorSphereSouthChart
#print axioms bookAuthorSphereNorthChart_source_original
#print axioms bookAuthorSphereSouthChart_source_original
#print axioms bookAuthorSphereNorthChart_ratio
#print axioms bookAuthorSphereSouthChart_ratio
#print axioms bookAuthorNorthChart_phaseRadius
#print axioms bookAuthorSouthChart_phaseRadius
end CannasHarness.Chapter29LiteralBookAuthorSphereRatios
