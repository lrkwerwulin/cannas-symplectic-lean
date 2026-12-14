import CannasHarness.Chapter14ActualComplexAltRealLiftRestriction
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-!
# Literal residual terms and actual symmetric-Hessian cancellation

The stock continuous identity is used only on the independently
constructed exact real-lift restriction of a genuine complexified form.
Its insertion/update term is proved to be exactly the native residual.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1020000
noncomputable section

open Module
open scoped TensorProduct ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def cxActualSignedHessianInsertionSum (w : ActualAlt (Fin k) (Cx E))
    (D : E →L[ℝ] E) (H : E →L[ℝ] E →L[ℝ] E) (v : Fin (k+1) → E) : ℂ :=
  ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
    ∑ j : Fin k, w (fun l => (1 : ℂ) ⊗ₜ[ℝ]
      Function.update (fun t => D (v (i.succAbove t))) j (H (v i) (v (i.succAbove j))) l)

theorem cx_actual_integer_signed_smul_into_complex (i : ℕ) (z : ℂ) :
    (-1 : ℤ)^i • z = (-1 : ℂ)^i * z := by
  simp [zsmul_eq_mul]

variable [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ]

theorem cx_actual_real_lift_derivative_composition_inserts (b : Basis κ ℝ E)
    (w : ActualAlt (Fin k) (Cx E)) (D H : E →L[ℝ] E) (v : Fin k → E) :
    (cxActualAltRealLiftContinuous b w).fderivCompContinuousLinearMap D H v =
      ∑ i : Fin k, w (fun j => (1 : ℂ) ⊗ₜ[ℝ]
        Function.update (fun l => D (v l)) i (H (v i)) j) := by
  rw [ContinuousAlternatingMap.fderivCompContinuousLinearMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [cx_actual_alt_real_lift_continuous_apply]
  apply congrArg w
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

theorem cx_actual_signed_hessian_sum_is_literal_continuous_alternation (b : Basis κ ℝ E)
    (w : ActualAlt (Fin k) (Cx E)) (D : E →L[ℝ] E)
    (H : E →L[ℝ] E →L[ℝ] E) (v : Fin (k+1) → E) :
    cxActualSignedHessianInsertionSum w D H v =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (((cxActualAltRealLiftContinuous b w).fderivCompContinuousLinearMap D).comp H) v := by
  rw [cxActualSignedHessianInsertionSum, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℂ)^i.val * (∑ j : Fin k, w (fun l => (1 : ℂ) ⊗ₜ[ℝ]
    Function.update (fun t => D (v (i.succAbove t))) j (H (v i) (v (i.succAbove j))) l)) =
      (-1 : ℤ)^i.val • (cxActualAltRealLiftContinuous b w).fderivCompContinuousLinearMap D (H (v i))
        (fun t => v (i.succAbove t))
  rw [cx_actual_real_lift_derivative_composition_inserts, cx_actual_integer_signed_smul_into_complex]

theorem cx_actual_signed_hessian_sum_zero_of_symmetric (b : Basis κ ℝ E)
    (w : ActualAlt (Fin k) (Cx E)) (D : E →L[ℝ] E)
    (H : E →L[ℝ] E →L[ℝ] E) (hsymm : ∀ u v : E, H u v = H v u)
    (v : Fin (k+1) → E) :
    cxActualSignedHessianInsertionSum w D H v = 0 := by
  rw [cx_actual_signed_hessian_sum_is_literal_continuous_alternation b]
  have h := ContinuousAlternatingMap.alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero
    (cxActualAltRealLiftContinuous b w) D (h := H) hsymm
  exact DFunLike.congr_fun h v

end

#print axioms cxActualSignedHessianInsertionSum
#print axioms cx_actual_integer_signed_smul_into_complex
#print axioms cx_actual_real_lift_derivative_composition_inserts
#print axioms cx_actual_signed_hessian_sum_is_literal_continuous_alternation
#print axioms cx_actual_signed_hessian_sum_zero_of_symmetric

end CannasHarness.Chapter14ActualComplexification
