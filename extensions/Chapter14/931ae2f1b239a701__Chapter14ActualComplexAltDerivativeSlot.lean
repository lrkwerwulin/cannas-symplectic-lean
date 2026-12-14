import CannasHarness.Chapter14ActualAltCoefficientDerivative
import CannasHarness.Chapter14ActualTensorComplexification
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The genuine first differentiated slot on the same complexified fibre

The real table derivative has a literal scalar extension in its new slot.
Decoding gives a complex-linear map from that first slot into actual
complex alternating forms on the other slots, whose values at real lifts
are precisely the true scalar derivatives.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 910000
noncomputable section

open Module
open scoped TensorProduct ContDiff BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Complexify
variable {E A : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup A]
    [Module ℝ A] [Module ℂ A] [IsScalarTower ℝ ℂ A] [SMulCommClass ℝ ℂ A]

def cxExtendRealLinearIntoComplex (D : E →ₗ[ℝ] A) : (ℂ ⊗[ℝ] E) →ₗ[ℂ] A :=
  TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight D)

theorem cx_extend_real_linear_into_complex_tmul (D : E →ₗ[ℝ] A) (c : ℂ) (u : E) :
    cxExtendRealLinearIntoComplex D (c ⊗ₜ[ℝ] u) = c • D u := by
  simp only [cxExtendRealLinearIntoComplex, TensorProduct.AlgebraTensorModule.lift_tmul,
    LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply]

end Complexify

section Slot
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Fintype κ] {k : ℕ}

def cxActualComplexAltTableD (b : Basis κ ℂ (Cx E)) (w : E → ActualAlt (Fin k) (Cx E))
    (x : E) : Cx E →ₗ[ℂ] ((Fin k → κ) → ℂ) :=
  cxExtendRealLinearIntoComplex (cxActualAltTableDerivative b w x).toLinearMap

def cxActualComplexAltSlotD (b : Basis κ ℂ (Cx E)) (w : E → ActualAlt (Fin k) (Cx E))
    (x : E) : Cx E →ₗ[ℂ] ActualAlt (Fin k) (Cx E) :=
  (cxActualAltDecode b).comp (cxActualComplexAltTableD b w x)

theorem cx_actual_complex_alt_slot_D_tmul (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E) (c : ℂ) (u : E) :
    cxActualComplexAltSlotD b w x (c ⊗ₜ[ℝ] u) =
      c • cxActualAltDecode b (cxActualAltTableDerivative b w x u) := by
  change cxActualAltDecode b
    (cxExtendRealLinearIntoComplex (cxActualAltTableDerivative b w x).toLinearMap
      (c ⊗ₜ[ℝ] u)) = _
  rw [cx_extend_real_linear_into_complex_tmul, map_smul]
  rfl

theorem cx_actual_complex_alt_slot_D_eval_real_lift (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (u : E) (q : Fin k → Cx E) :
    cxActualComplexAltSlotD b w x ((1 : ℂ) ⊗ₜ[ℝ] u) q =
      fderiv ℝ (fun y => w y q) x u := by
  rw [cx_actual_complex_alt_slot_D_tmul, one_smul, cx_actual_alt_derivative_eval b w x hx u q]

theorem cx_actual_complex_alt_slot_D_repeated_zero (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E) (v : Cx E) (q : Fin k → Cx E)
    {i j : Fin k} (h : q i = q j) (hne : i ≠ j) :
    cxActualComplexAltSlotD b w x v q = 0 :=
  (cxActualComplexAltSlotD b w x v).map_eq_zero_of_eq q h hne

theorem cx_actual_complex_alt_slot_D_table_valid (b : Basis κ ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x) (z : Cx E) :
    cxActualAltCoeff b (cxActualComplexAltSlotD b w x z) = cxActualComplexAltTableD b w x z := by
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro c u
    rw [cx_actual_complex_alt_slot_D_tmul, map_smul]
    change c • cxActualAltCoeff b (cxActualAltDecode b (cxActualAltTableDerivative b w x u)) =
      cxExtendRealLinearIntoComplex (cxActualAltTableDerivative b w x).toLinearMap (c ⊗ₜ[ℝ] u)
    rw [cx_extend_real_linear_into_complex_tmul, cx_actual_alt_derivative_table_valid b w x hx]
    rfl
  · intro l r hl hr
    simp only [map_add, hl, hr]

theorem cx_actual_complex_alt_slot_D_basis_independent {κ' : Type*} [Fintype κ']
    (b : Basis κ ℂ (Cx E)) (b' : Basis κ' ℂ (Cx E))
    (w : E → ActualAlt (Fin k) (Cx E)) (x : E)
    (hx : DifferentiableAt ℝ (fun y => cxActualAltCoeff b (w y)) x)
    (hx' : DifferentiableAt ℝ (fun y => cxActualAltCoeff b' (w y)) x) :
    cxActualComplexAltSlotD b w x = cxActualComplexAltSlotD b' w x := by
  apply LinearMap.ext
  intro z
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · simp only [map_zero]
  · intro c u
    rw [cx_actual_complex_alt_slot_D_tmul, cx_actual_complex_alt_slot_D_tmul]
    congr 1
    apply AlternatingMap.ext
    intro q
    rw [cx_actual_alt_derivative_eval b w x hx u q, cx_actual_alt_derivative_eval b' w x hx' u q]
  · intro l r hl hr
    rw [map_add, map_add, hl, hr]

end Slot

#print axioms cxExtendRealLinearIntoComplex
#print axioms cx_extend_real_linear_into_complex_tmul
#print axioms cxActualComplexAltTableD
#print axioms cxActualComplexAltSlotD
#print axioms cx_actual_complex_alt_slot_D_tmul
#print axioms cx_actual_complex_alt_slot_D_eval_real_lift
#print axioms cx_actual_complex_alt_slot_D_repeated_zero
#print axioms cx_actual_complex_alt_slot_D_table_valid
#print axioms cx_actual_complex_alt_slot_D_basis_independent

end CannasHarness.Chapter14ActualComplexification
