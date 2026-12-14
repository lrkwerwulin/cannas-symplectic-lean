import CannasHarness.Chapter14ActualAltMovingTupleDerivative
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# The literal real-lift restriction of a genuine complexified form

The real arguments are lifted by the actual tensor map 1 ⊗ v. This is a
real alternating map, and its continuity follows from the genuine finite
basis-word evaluation formula, not from an assumed continuous form.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 975000
noncomputable section

open Module
open scoped TensorProduct ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Restriction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def cxActualAltRealLiftRestriction (w : ActualAlt (Fin k) (Cx E)) :
    E [⋀^Fin k]→ₗ[ℝ] ℂ where
  toMultilinearMap := (w.toMultilinearMap.restrictScalars ℝ).compLinearMap (fun _ => realLift E)
  map_eq_zero_of_eq' v i j h hne :=
    w.map_eq_zero_of_eq (fun l => realLift E (v l)) (i := i) (j := j)
      (congrArg (realLift E) h) hne

theorem cx_actual_alt_real_lift_restriction_apply (w : ActualAlt (Fin k) (Cx E)) (v : Fin k → E) :
    cxActualAltRealLiftRestriction w v = w (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) := rfl

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
theorem cx_actual_alt_ext_on_real_lifts (b : Basis κ ℝ E) {w w' : ActualAlt (Fin k) (Cx E)}
    (h : ∀ v : Fin k → E, w (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      w' (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) : w = w' := by
  apply cx_alt_eq_of_basis_tuple_eval (b.baseChange ℂ)
  intro t
  simpa only [Basis.baseChange_apply] using h (fun i => b (t i))

variable [FiniteDimensional ℝ E]

theorem cx_actual_alt_real_lift_restriction_continuous (b : Basis κ ℝ E)
    (w : ActualAlt (Fin k) (Cx E)) : Continuous (cxActualAltRealLiftRestriction w) := by
  let c (t : Fin k → κ) := cxActualAltCoeff (b.baseChange ℂ) w t
  let L (j : κ) : E →L[ℝ] ℂ := Complex.ofRealCLM.comp (b.coord j).toContinuousLinearMap
  have h : Continuous (fun v : Fin k → E => ∑ t : Fin k → κ, c t * ∏ i, L (t i) (v i)) :=
    continuous_finsetSum _ (fun t _ => continuous_const.mul
      (continuous_finsetProd _ (fun i _ => (L (t i)).continuous.comp (continuous_apply i))))
  have hf : (fun v : Fin k → E => ∑ t : Fin k → κ, c t * ∏ i, L (t i) (v i)) =
      (cxActualAltRealLiftRestriction w : (Fin k → E) → ℂ) :=
    funext (fun v => (cx_actual_alt_eval_real_lift_via_word b w v).symm)
  rwa [hf] at h

def cxActualAltRealLiftContinuous (b : Basis κ ℝ E) (w : ActualAlt (Fin k) (Cx E)) :
    E [⋀^Fin k]→L[ℝ] ℂ :=
  { cxActualAltRealLiftRestriction w with cont := cx_actual_alt_real_lift_restriction_continuous b w }

theorem cx_actual_alt_real_lift_continuous_apply (b : Basis κ ℝ E)
    (w : ActualAlt (Fin k) (Cx E)) (v : Fin k → E) :
    cxActualAltRealLiftContinuous b w v = w (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) := rfl

end Restriction

#print axioms cxActualAltRealLiftRestriction
#print axioms cx_actual_alt_real_lift_restriction_apply
#print axioms cx_actual_alt_ext_on_real_lifts
#print axioms cx_actual_alt_real_lift_restriction_continuous
#print axioms cxActualAltRealLiftContinuous
#print axioms cx_actual_alt_real_lift_continuous_apply

end CannasHarness.Chapter14ActualComplexification
