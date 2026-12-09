import CannasHarness.CodexAIGCChapter27LipschitzInverseBall
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27UnconditionalLipschitzSquare

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exists_lipschitz_square_inverse
    (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w) :
    ∃ e : OpenPartialHomeomorph V V, d ∈ e.source ∧ d ∈ e.target ∧
      (∀ x, e x = q x x) ∧
      ∀ x ∈ e.target, ∀ y ∈ e.target, ‖e.symm x - e.symm y‖ ≤ ‖x - y‖ := by
  have hp : (0 : ℝ) < 2 * (‖q‖ + 1) := by positivity
  have hb : (2 : ℝ) * ‖q‖ * (2 * (‖q‖ + 1))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    linarith
  exact Ch27LipschitzInverseBall.exists_inverse_with_ball_bound q d hl hr
    (2 * (‖q‖ + 1))⁻¹ (inv_pos.mpr hp) hb

end CannasHarness.Smooth.Ch27UnconditionalLipschitzSquare
