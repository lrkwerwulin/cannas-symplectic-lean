import CannasHarness.Chapter20ActualStabilityRange

/- Literal coercive affine-tilt range and true unique minimizer. -/
set_option autoImplicit false
set_option warningAsError true

open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualStabilityRange

open CannasHarness.Chapter20ActualStabilityRange

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem raw_actual_gradient_image_is_literal_coercive_tilt_set
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    Set.range (fderiv ℝ F) =
      {l : V →L[ℝ] ℝ | ∀ A : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → A ≤ F x - l x} :=
  actual_momentum_image_eq_stableSet F hF hp

theorem raw_actual_stable_covector_unique_original_minimizing_point
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : V →L[ℝ] ℝ) (hl : ∀ A : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → A ≤ F x - l x) :
    ∃! p : V, fderiv ℝ F p = l ∧ ∀ x : V, x ≠ p → F p - l p < F x - l x := by
  obtain ⟨p,hp',hm,hu⟩ := actual_stable_covector_unique_momentum_and_minimum F hF hp l hl
  exact ⟨p,⟨hp',hm⟩,fun q hq => (hu q).mp hq.1⟩

#print axioms raw_actual_gradient_image_is_literal_coercive_tilt_set
#print axioms raw_actual_stable_covector_unique_original_minimizing_point

end CannasHarness.RAW.Chapter20ActualStabilityRange
