import CannasHarness.Chapter24WeightedRealSliceQuotient
import Mathlib.Data.Fin.VecNotation

/-! Exact negative level of original weights (3,5,7), with literal real-circle
quotient and literal positive first-coordinate slice under the real 3-torsion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology

namespace CannasHarness.Chapter24WeightedRealSliceQuotient.Raw
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedNegativeLevelSlice

abbrev W : Fin 3 → ℕ := ![3,5,7]
abbrev level : ℝ := -(3 / 2 : ℝ)
abbrev RawSlice := {z : WeightedLevel W level // ∃ r : ℝ, 0 < r ∧ z.val 0 = (r : ℂ)}
abbrev RawSliceQuot := Quotient (@MulAction.orbitRel ((pivotPower 3).ker) RawSlice _
  (residualSliceAction W 0 level (by decide)))
abbrev RawRealPatch := {q : CircleReducedQuotient W level // ∃ z : WeightedLevel W level,
  z.val 0 ≠ 0 ∧ circleQuotientMk W level z = q}

def raw_real_quotient_chart : RawSliceQuot ≃ₜ RawRealPatch :=
  realSliceQuotientChart W 0 level (by decide)

theorem raw_open_in_original_quotient :
    IsOpen {q : CircleReducedQuotient W level | ∃ z : WeightedLevel W level,
      z.val 0 ≠ 0 ∧ circleQuotientMk W level z = q} :=
  realLevelPatch_isOpen W 0 level

theorem raw_chart_actual_representative (x : RawSlice) :
    (raw_real_quotient_chart (sliceQuotientMk W 0 level (by decide) x)).val =
      circleQuotientMk W level x.val := rfl

def rawNegativePivot : WeightedLevel W level := by
  refine ⟨![-1,0,0],?_⟩
  rw [momentValue,Fin.sum_univ_three]
  change -(1/2 : ℝ)*(3*‖(-1 : ℂ)‖^2 + 5*‖(0 : ℂ)‖^2 + 7*‖(0 : ℂ)‖^2) = -(3/2 : ℝ)
  norm_num

def rawNegativePatchDomain : RealPatchDomain W 0 level :=
  ⟨rawNegativePivot,(realLevelPatch_mk_iff W 0 level _).2 (by
    change (-1 : ℂ) ≠ 0
    norm_num)⟩

/-- The true normalizer is continuous locally at an actual original level
representative with negative real pivot, despite the principal branch cut. -/
theorem raw_at_negative_level_pivot :
    ContinuousAt (normalizeToPositivePivot W 0 level (by decide) (-1)) rawNegativePatchDomain :=
  normalizeToPositivePivot_continuousAt W 0 level (by decide) rawNegativePatchDomain

theorem raw_actual_new_positive_pivot :
    (normalizeToPositivePivot W 0 level (by decide) (-1) rawNegativePatchDomain).val.val 0 = 1 := by
  change weightedSMul W (centeredRotation W 0 (-1) rawNegativePivot.val) rawNegativePivot.val 0 = 1
  rw [centeredRotation_positive_pivot W 0 (by decide)]
  change ((‖(-1 : ℂ)‖ : ℝ) : ℂ) = 1
  norm_num

#print axioms raw_real_quotient_chart
#print axioms raw_open_in_original_quotient
#print axioms raw_chart_actual_representative
#print axioms raw_at_negative_level_pivot
#print axioms raw_actual_new_positive_pivot
end CannasHarness.Chapter24WeightedRealSliceQuotient.Raw
