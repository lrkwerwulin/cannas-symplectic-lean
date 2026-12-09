import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27QuantitativeSquare

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem square_two_point_remainder
    (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w)
    (r : ℝ) (x y : V) (hx : ‖x - d‖ ≤ r) (hy : ‖y - d‖ ≤ r) :
    ‖q x x - q y y - (2 : ℝ) • (x - y)‖ ≤ 2 * ‖q‖ * r * ‖x - y‖ := by
  have he : q x x - q y y - (2 : ℝ) • (x - y) =
      q (x - d) (x - y) + q (x - y) (y - d) := by
    simp only [map_sub, sub_apply, hl, hr, two_smul]
    abel
  rw [he]
  calc
    ‖q (x - d) (x - y) + q (x - y) (y - d)‖ ≤
        ‖q‖ * ‖x - d‖ * ‖x - y‖ + ‖q‖ * ‖x - y‖ * ‖y - d‖ :=
      (norm_add_le _ _).trans (add_le_add (q.le_opNorm₂ _ _) (q.le_opNorm₂ _ _))
    _ ≤ ‖q‖ * r * ‖x - y‖ + ‖q‖ * ‖x - y‖ * r := by gcongr
    _ = _ := by ring

theorem square_norm_antilipschitz
    (q : V →L[ℝ] V →L[ℝ] V) (d : V)
    (hl : ∀ w, q d w = w) (hr : ∀ w, q w d = w)
    (r : ℝ) (hradius : 2 * ‖q‖ * r ≤ 1)
    (x y : V) (hx : ‖x - d‖ ≤ r) (hy : ‖y - d‖ ≤ r) :
    ‖x - y‖ ≤ ‖q x x - q y y‖ := by
  have hrem := (square_two_point_remainder q d hl hr r x y hx hy).trans
    (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hradius (norm_nonneg (x - y)))
  have hd := norm_sub_le (q x x - q y y)
    (q x x - q y y - (2 : ℝ) • (x - y))
  rw [sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at hd
  linarith

end CannasHarness.Smooth.Ch27QuantitativeSquare
