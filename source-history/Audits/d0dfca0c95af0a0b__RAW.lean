import CannasHarness.Chapter20ActualHW15YoungInequality
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open CannasHarness.Legendre.Ch20
namespace CannasHarness.Audit.HW15_6

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem literalStableYoungInequality {F : V → ℝ} (hF : Continuous F)
    (ℓ : V →L[ℝ] ℝ) (hℓ : Tendsto (fun v : V => F v - ℓ v) (cocompact V) atTop) :
    ∀ p : V, F p + sSup (range (fun v : V => ℓ v - F v)) ≥ ℓ p :=
  homework15_6_actual_young hF ℓ hℓ

#print axioms literalStableYoungInequality
end CannasHarness.Audit.HW15_6
