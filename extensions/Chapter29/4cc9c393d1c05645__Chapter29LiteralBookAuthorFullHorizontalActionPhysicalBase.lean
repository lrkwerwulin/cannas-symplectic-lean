import CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology ComplexConjugate
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorFullHorizontalAction

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

private theorem physicalClock_zero : P 0 = 1 := bookSpherePoleCharacter_zero false

private theorem physicalClock_relative (s t : ℝ) :
    conj (P s) * P t = P (t-s) := by
  have hc : conj (P s) = P (-s) := by
    apply mul_right_cancel₀ (phaseClock_ne_zero s)
    calc
      conj (P s) * P s = 1 := by
        rw [mul_comm,Complex.mul_conj,bookPhase_normSq,Complex.ofReal_one]
      _ = P (-s) * P s := by rw [← phaseClock_add,neg_add_cancel,physicalClock_zero]
  rw [hc,← phaseClock_add,show -s+t=t-s by ring]

/-- On the literal original zero level the two angular rates really
differ by one unit of the book clock. -/
theorem bookAuthorFullHorizontalWeight_difference (w : BookAuthorIntervalLevel) :
    bookAuthorFullHorizontalWeight w.val 1 - bookAuthorFullHorizontalWeight w.val 0 = 1 := by
  rw [bookAuthorFullHorizontalWeight_one,bookAuthorFullHorizontalWeight_zero]
  linarith [bookAuthorLevel_energy w]

theorem bookAuthorFullHorizontalWeight_reads_height (w : BookAuthorIntervalLevel) :
    let h := bookSphereHeight (bookAuthorNativeProjection w)
    bookAuthorFullHorizontalWeight w.val 0 = (h-1)/2 ∧
      bookAuthorFullHorizontalWeight w.val 1 = (1+h)/2 := by
  intro h
  have hh : h = bookAuthorLevelHeight w :=
    (congrArg bookSphereHeight (bookAuthorDiagonalSphereHomeomorph_on_original w)).trans
      (bookAuthorLevelSphere_height w)
  rw [hh,bookAuthorFullHorizontalWeight_zero,bookAuthorFullHorizontalWeight_one]
  exact ⟨by linarith [bookAuthorHeight_south_denominator w],
    by linarith [bookAuthorHeight_north_denominator w]⟩

/-- For all original points, including the two poles, the new motion
lifts the literal same physical S² rotation, not a conjugate model. -/
theorem bookAuthorFullHorizontalAct_project (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorNativeProjection (bookAuthorFullHorizontalAct t w) =
      bookSphereRealRotation t (bookAuthorNativeProjection w) := by
  change bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection (bookAuthorFullHorizontalAct t w)) =
    bookSphereRealRotation t (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w))
  rw [bookAuthorDiagonalSphereHomeomorph_on_original,bookAuthorDiagonalSphereHomeomorph_on_original]
  apply bookSpherePoint_eq_of_coordinates
  · rw [bookSphereRealRotation_horizontal,bookAuthorLevelSphere_horizontal,bookAuthorLevelSphere_horizontal]
    have hc : (conj (P (bookAuthorFullHorizontalWeight w.val 0*t))) *
        P (bookAuthorFullHorizontalWeight w.val 1*t) = P t := by
      rw [physicalClock_relative,← sub_mul,bookAuthorFullHorizontalWeight_difference,one_mul]
    change (Real.pi : ℂ) * conj ((bookAuthorFullHorizontalAct t w).val 0) *
      (bookAuthorFullHorizontalAct t w).val 1 =
        P t * ((Real.pi : ℂ)*conj (w.val 0)*w.val 1)
    rw [bookAuthorFullHorizontalAct_eval,bookAuthorFullHorizontalAct_eval,map_mul,← hc]
    ring
  · rw [bookSphereRealRotation_height,bookAuthorLevelSphere_height,bookAuthorLevelSphere_height]
    exact bookAuthorFullHorizontalAct_height t w

theorem bookAuthorFullHorizontalAct_fixed_if_axis (w : BookAuthorIntervalLevel)
    (hw : w.val 0 = 0 ∨ w.val 1 = 0) (t : ℝ) : bookAuthorFullHorizontalAct t w = w := by
  have h₀ : (bookAuthorFullHorizontalAct t w).val 0 = w.val 0 := by
    rw [bookAuthorFullHorizontalAct_eval]
    rcases hw with h|h
    · rw [h,mul_zero]
    · rw [bookAuthorFullHorizontalWeight_zero,h,map_zero,mul_zero,zero_mul,physicalClock_zero,one_mul]
  have h₁ : (bookAuthorFullHorizontalAct t w).val 1 = w.val 1 := by
    rw [bookAuthorFullHorizontalAct_eval]
    rcases hw with h|h
    · rw [bookAuthorFullHorizontalWeight_one,h,map_zero,mul_zero,zero_mul,physicalClock_zero,one_mul]
    · rw [h,mul_zero]
  apply Subtype.ext
  funext j
  fin_cases j
  · exact h₀
  · exact h₁

theorem bookAuthorFullHorizontalAct_fixes_actual_poles (w : BookAuthorIntervalLevel)
    (hw : bookSphereHeight (bookAuthorNativeProjection w) = -1 ∨
          bookSphereHeight (bookAuthorNativeProjection w) = 1)
    (t : ℝ) : bookAuthorFullHorizontalAct t w = w := by
  have hh : bookSphereHeight (bookAuthorNativeProjection w) = bookAuthorLevelHeight w :=
    (congrArg bookSphereHeight (bookAuthorDiagonalSphereHomeomorph_on_original w)).trans
      (bookAuthorLevelSphere_height w)
  rw [hh] at hw
  apply bookAuthorFullHorizontalAct_fixed_if_axis w _ t
  rcases hw with h|h
  · left
    have hp : Real.pi * Complex.normSq (w.val 0) = 0 := by
      rw [← bookAuthorHeight_north_denominator,h]
      norm_num
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left Real.pi_ne_zero)
  · right
    have hp : Real.pi * Complex.normSq (w.val 1) = 0 := by
      rw [← bookAuthorHeight_south_denominator,h]
      norm_num
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left Real.pi_ne_zero)

#print axioms bookAuthorFullHorizontalWeight_difference
#print axioms bookAuthorFullHorizontalWeight_reads_height
#print axioms bookAuthorFullHorizontalAct_project
#print axioms bookAuthorFullHorizontalAct_fixed_if_axis
#print axioms bookAuthorFullHorizontalAct_fixes_actual_poles
end CannasHarness.Chapter29LiteralBookAuthorFullHorizontalActionPhysicalBase
