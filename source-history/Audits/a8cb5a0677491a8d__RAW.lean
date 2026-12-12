import CannasHarness.Chapter20ActualHW15DirectionalHessian
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff
open CannasHarness.Legendre.Ch20
namespace CannasHarness.Audit.HW15_2

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem literalSecondDirectionalDerivativeAtZero {F : V → ℝ}
    (hF : ContDiff ℝ ∞ F) (p v : V) :
    deriv (deriv (fun s : ℝ => F (p + s • v))) 0 = fderiv ℝ (fderiv ℝ F) p v v := by
  rw [homework15_actual_second_derivative_on_line hF, zero_smul, add_zero]

theorem literalStrictConvexityPositiveHessian {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    (∀ p v : V, v ≠ 0 → ∀ x : ℝ, 0 < deriv (deriv (fun s : ℝ => F (p + s • v))) x) ↔
      (∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :=
  homework15_strictly_convex_on_lines_iff_positive_hessian hF

#print axioms literalSecondDirectionalDerivativeAtZero
#print axioms literalStrictConvexityPositiveHessian
end CannasHarness.Audit.HW15_2
