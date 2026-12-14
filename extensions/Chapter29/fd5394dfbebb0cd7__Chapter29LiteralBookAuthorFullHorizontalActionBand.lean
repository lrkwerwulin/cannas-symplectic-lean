import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionJet
import CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2320000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionBand
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookAuthorNativeOpenBand
open CannasHarness.Chapter29LiteralBookAuthorNativePhaseHeightCollar
open CannasHarness.Chapter29LiteralBookAuthorSphereHorizontalLatitudeClocks
open CannasHarness.Chapter29LiteralBookAuthorNativeLatitudeLiftCurve
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftAmbientJet
open CannasHarness.Chapter29LiteralBookAuthorLatitudeLiftEndpoint
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- This is an actual extension of the previously verified lift, not
merely two horizontal maps with unspecified geometric comparison. -/
theorem bookAuthorFullHorizontalAct_matches_band (w : bookAuthorNativeOpenBand) (t : ℝ) :
    bookAuthorFullHorizontalAct t w.val = (bookAuthorLatitudeLiftAt w t).val := by
  let E := bookAuthorNativePhaseHeightCollar false
  let q := E.symm w
  have hw : (E q).val = w.val := congrArg Subtype.val (E.apply_symm_apply w)
  have hh : q.2.2.val = bookSphereHeight (bookAuthorNativeProjection w.val) :=
    bookAuthorNativePhaseHeightCollar_inverse_height false w
  have h₀ : bookAuthorFullHorizontalWeight w.val.val 0 = bookAuthorLatitudePivotSpeed false q.2.2.val := by
    change _ = (q.2.2.val-1)/2
    rw [hh]
    exact (bookAuthorFullHorizontalWeight_reads_height w.val).1
  have h₁ : bookAuthorFullHorizontalWeight w.val.val 1 = bookAuthorLatitudePivotSpeed true q.2.2.val := by
    change _ = (1+q.2.2.val)/2
    rw [hh]
    exact (bookAuthorFullHorizontalWeight_reads_height w.val).2
  have H₀ := (bookAuthorLatitudeLiftNorth_ambient_slots q t).1
  have H₁ := (bookAuthorLatitudeLiftNorth_ambient_slots q t).2
  change (bookAuthorLatitudeLiftAt w t).val.val 0 = P (bookAuthorLatitudePivotSpeed false q.2.2.val*t)*(E q).val.val 0 at H₀
  change (bookAuthorLatitudeLiftAt w t).val.val 1 = P (bookAuthorLatitudePivotSpeed true q.2.2.val*t)*(E q).val.val 1 at H₁
  rw [hw,← h₀] at H₀
  rw [hw,← h₁] at H₁
  apply Subtype.ext
  funext j
  fin_cases j
  · exact H₀.symm
  · exact H₁.symm

/-- The time-one global map is the actual diagonal action of the
height-dependent phase on every original point, also at the poles. -/
theorem bookAuthorFullHorizontalAct_one_diagonal (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct 1 w =
      bookAuthorNativeDiagonalAct (bookSpherePeriodPhase (bookAuthorFullHorizontalWeight w.val 0)) w := by
  have he : P (bookAuthorFullHorizontalWeight w.val 1) = P (bookAuthorFullHorizontalWeight w.val 0) :=
    (phaseClock_eq_iff_int _ _).mpr ⟨1,by
      push_cast
      linarith [bookAuthorFullHorizontalWeight_difference w]⟩
  apply Subtype.ext
  funext j
  fin_cases j
  · change P (bookAuthorFullHorizontalWeight w.val 0*1)*w.val 0 =
      P (bookAuthorFullHorizontalWeight w.val 0)*w.val 0
    rw [mul_one]
  · change P (bookAuthorFullHorizontalWeight w.val 1*1)*w.val 1 =
      P (bookAuthorFullHorizontalWeight w.val 0)*w.val 1
    rw [mul_one,he]

theorem bookAuthorFullHorizontalAct_time_one_fixed_iff (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalAct 1 w = w ↔
      bookSphereHeight (bookAuthorNativeProjection w) = -1 ∨
        bookSphereHeight (bookAuthorNativeProjection w) = 1 := by
  constructor
  · intro e
    let h := bookSphereHeight (bookAuthorNativeProjection w)
    have h0 : h = bookAuthorLevelHeight w :=
      (congrArg bookSphereHeight (bookAuthorDiagonalSphereHomeomorph_on_original w)).trans
        (bookAuthorLevelSphere_height w)
    have hh : h ∈ Icc (-1 : ℝ) 1 := by rw [h0]; exact bookAuthorLevelHeight_mem w
    by_contra H
    have hB : h ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hh.1 (fun q => H (Or.inl q.symm)),
        lt_of_le_of_ne hh.2 (fun q => H (Or.inr q))⟩
    let B : bookAuthorNativeOpenBand := ⟨w,(bookAuthorNativeOpenBand_height_iff w).mpr hB⟩
    exact bookAuthorLatitudeLiftAt_has_nontrivial_phase B
      ((bookAuthorFullHorizontalAct_matches_band B 1).symm.trans e)
  · intro h
    exact bookAuthorFullHorizontalAct_fixes_actual_poles w h 1

#print axioms bookAuthorFullHorizontalAct_matches_band
#print axioms bookAuthorFullHorizontalAct_one_diagonal
#print axioms bookAuthorFullHorizontalAct_time_one_fixed_iff
end CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionBand
