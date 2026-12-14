import CannasHarness.Chapter24WeightedRadialNormalization

/-! Literal signed target and coordinatewise positive-real weights
in every original finite complex dimension, including dimension zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace CannasHarness.Chapter24WeightedRadialNormalizationRAW
open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization

theorem literal_weighted_complex_orbit_negative_level
    (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (z : Fin n → ℂ) (hz : z ≠ 0) (ξ : ℝ) (hξ : ξ < 0) :
    (∃! r : ℝ, 0 < r ∧ -(1/2 : ℝ) *
      (∑ i : Fin n, (w i : ℝ) * ‖(↑r : ℂ) ^ w i * z i‖ ^ 2) = ξ) ∧
    (∃! x : Fin n → ℂ, -(1/2 : ℝ) * (∑ i : Fin n, (w i : ℝ) * ‖x i‖ ^ 2) = ξ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ i : Fin n, (↑r : ℂ) ^ w i * z i = x i) := by
  refine ⟨original_weighted_unique_positive_radius w hw z hz hξ,?_⟩
  obtain ⟨x,hx,hux⟩ := original_weighted_positive_orbit_unique_level_point w hw z hz hξ
  obtain ⟨hlevel,r,hr,he⟩ := hx
  exact ⟨x,⟨hlevel,r,hr,congrFun he⟩,
    fun u ⟨hl,s,hs,hu⟩ ↦ hux u ⟨hl,s,hs,funext hu⟩⟩

theorem literal_zero_dimension_has_no_negative_level
    (w : Fin 0 → ℕ) (z : Fin 0 → ℂ) {ξ : ℝ} (hξ : ξ < 0) :
    ¬ (-(1/2 : ℝ) * (∑ i : Fin 0, (w i : ℝ) * ‖z i‖^2) = ξ) := by
  change momentValue w z ≠ ξ
  rw [signed_moment_zero_dim]
  exact hξ.ne'

#print axioms literal_weighted_complex_orbit_negative_level
#print axioms literal_zero_dimension_has_no_negative_level
end CannasHarness.Chapter24WeightedRadialNormalizationRAW
