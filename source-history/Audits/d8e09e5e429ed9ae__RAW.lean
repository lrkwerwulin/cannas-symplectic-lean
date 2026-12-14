import CannasHarness.Chapter24WeightedDirectChartCompatibility
import Mathlib.Data.Fin.VecNotation

/-! Literal three-coordinate real/affine chart compatibility, including an actual
axis point with positive pivot 8 whose positive weighted cube root is 2. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace CannasHarness.Chapter24WeightedDirectChartCompatibility.Raw
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24WeightedNegativeLevelSlice
  Chapter24WeightedRealSliceQuotient

abbrev weights : Fin 3 → ℕ := ![3,5,7]
abbrev level : ℝ := -96

theorem weights_pos : ∀ j, 0 < weights j := by decide

def actualAxisEight : PivotSlice weights 0 level := by
  refine ⟨⟨![8,0,0],?_⟩,8,by norm_num,rfl⟩
  rw [momentValue,Fin.sum_univ_three]
  change -(1/2 : ℝ)*(3*‖(8 : ℂ)‖^2 + 5*‖(0 : ℂ)‖^2 + 7*‖(0 : ℂ)‖^2) = -96
  have h8 : (8 : ℂ) = ((8 : ℝ) : ℂ) := by norm_cast
  rw [h8,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

theorem raw_literal_positive_root : positiveRoot 3 (actualAxisEight.val.val 0).re = 2 := by
  change positiveRoot 3 (Complex.re (8 : ℂ)) = 2
  rw [show Complex.re (8 : ℂ) = (2 : ℝ)^3 by norm_num]
  exact positiveRoot_pow_eq_self 3 (by decide) (by norm_num)

def raw_radian_residual_to_complex_roots : (pivotPower 3).ker ≃* rootsOfUnity 3 ℂ :=
  actualResidualPhaseEquiv weights 0 (by decide)

theorem raw_residual_is_actual_phase (g : (pivotPower 3).ker) :
    ((raw_radian_residual_to_complex_roots g).val : ℂ) =
      circlePhase (Multiplicative.toAdd g.val) := rfl

theorem raw_axis_affine_real_back :
    affineToRealSlice weights weights_pos 0 level (by norm_num)
      (realSliceToAffine weights 0 level actualAxisEight) = actualAxisEight :=
  affineToReal_after_realToAffine weights weights_pos 0 level (by norm_num) actualAxisEight

theorem raw_actual_quotient_square (q : ResidualQuotient weights 0) :
    (realSliceQuotientChart weights 0 level (by decide)
      (affineRealQuotientHomeomorph weights weights_pos 0 level (by norm_num) q)).val =
      weightedProjectivization_homeomorph_original_circle_reduction weights weights_pos level (by norm_num)
        ((weightedCoordinateChart weights 0 (by decide) q).val) :=
  direct_local_chart_square weights weights_pos 0 level (by norm_num) q

#print axioms raw_literal_positive_root
#print axioms raw_radian_residual_to_complex_roots
#print axioms raw_residual_is_actual_phase
#print axioms raw_axis_affine_real_back
#print axioms raw_actual_quotient_square
end CannasHarness.Chapter24WeightedDirectChartCompatibility.Raw
