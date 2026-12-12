import CannasHarness.Chapter20ActualHW15LegendreDualPullbackBridge
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousAlternatingMap
open scoped ContDiff
open CannasHarness.Legendre.Ch20
namespace CannasHarness.Audit.HW15_8_Bridge

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "D" => (V →L[ℝ] ℝ)
local notation "Fstar" => (fun (F : V → ℝ) (ℓ : D) => sSup (range (fun x : V => ℓ x - F x)))

theorem literalConditionalDualPullback {F : V → ℝ} (hF : ContDiff ℝ ∞ F)
    (hval : ∀ p : V, Fstar F (fderiv ℝ F p) = fderiv ℝ F p p - F p) :
    (fun p : V => (hw15SecondTautological V (p,fderiv ℝ F p)).compContinuousLinearMap
      (fderiv ℝ (fun x : V => (x,fderiv ℝ F x)) p)) =
        extDeriv (fun p : V => constOfIsEmpty ℝ V (Fin 0) (Fstar F (fderiv ℝ F p))) :=
  homework15_8_dual_value_pullback_bridge V hF hval

theorem literalConditionalInverseDualDerivative {F : V → ℝ} (hF : ContDiff ℝ ∞ F)
    (e : V ≃ₜ D) (he : ∀ p, e p = fderiv ℝ F p) (heS : ContDiff ℝ ∞ e.symm)
    (hval : ∀ p : V, Fstar F (fderiv ℝ F p) = fderiv ℝ F p p - F p) :
    ContDiff ℝ ∞ (Fstar F) ∧ ∀ ℓ : D, ∀ η : D, fderiv ℝ (Fstar F) ℓ η = η (e.symm ℓ) := by
  obtain ⟨h1,h2⟩ := homework15_8_inverse_dual_transform_bridge V hF e he heS hval
  exact ⟨h1,fun ℓ η => congrArg (fun f : D →L[ℝ] ℝ => f η) (h2 ℓ)⟩

#print axioms literalConditionalDualPullback
#print axioms literalConditionalInverseDualDerivative
end CannasHarness.Audit.HW15_8_Bridge
