import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Ring

/-!
# The literal real/imaginary coefficients on the genuine complexified fiber

The complexification is the actual scalar extension ℂ ⊗[ℝ] V, not an
assumed identification with a product. The two coefficient maps are obtained
by tensoring the ordinary Re and Im maps and applying the real tensor unit.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open scoped TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

abbrev Cx := ℂ ⊗[ℝ] V

def realLift : V →ₗ[ℝ] Cx V := TensorProduct.mk ℝ ℂ V 1

def imagLift : V →ₗ[ℝ] Cx V := TensorProduct.mk ℝ ℂ V Complex.I

def realCoeff : Cx V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map Complex.reLm (LinearMap.id : V →ₗ[ℝ] V))

def imagCoeff : Cx V →ₗ[ℝ] V :=
  (TensorProduct.lid ℝ V).toLinearMap.comp (TensorProduct.map Complex.imLm (LinearMap.id : V →ₗ[ℝ] V))

theorem cx_real_lift_apply (v : V) : realLift V v = (1 : ℂ) ⊗ₜ[ℝ] v := rfl

theorem cx_imag_lift_apply (v : V) : imagLift V v = Complex.I ⊗ₜ[ℝ] v := rfl

theorem cx_real_coeff_tmul (c : ℂ) (v : V) :
    realCoeff V (c ⊗ₜ[ℝ] v) = c.re • v := by
  simp only [realCoeff, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  exact TensorProduct.lid_tmul v c.re

theorem cx_imag_coeff_tmul (c : ℂ) (v : V) :
    imagCoeff V (c ⊗ₜ[ℝ] v) = c.im • v := by
  simp only [imagCoeff, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  exact TensorProduct.lid_tmul v c.im

theorem cx_real_coeff_real_lift (v : V) : realCoeff V (realLift V v) = v := by
  rw [cx_real_lift_apply, cx_real_coeff_tmul, Complex.one_re, one_smul]

theorem cx_real_coeff_imag_lift (v : V) : realCoeff V (imagLift V v) = 0 := by
  rw [cx_imag_lift_apply, cx_real_coeff_tmul, Complex.I_re, zero_smul]

theorem cx_imag_coeff_real_lift (v : V) : imagCoeff V (realLift V v) = 0 := by
  rw [cx_real_lift_apply, cx_imag_coeff_tmul, Complex.one_im, zero_smul]

theorem cx_imag_coeff_imag_lift (v : V) : imagCoeff V (imagLift V v) = v := by
  rw [cx_imag_lift_apply, cx_imag_coeff_tmul, Complex.I_im, one_smul]

theorem cx_reconstruct (z : Cx V) :
    realLift V (realCoeff V z) + imagLift V (imagCoeff V z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    rw [cx_real_coeff_tmul, cx_imag_coeff_tmul, cx_real_lift_apply, cx_imag_lift_apply,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  | add u v hu hv =>
    simp only [map_add]
    rw [add_add_add_comm, hu, hv]

theorem cx_I_smul_real_lift (v : V) : Complex.I • realLift V v = imagLift V v := by
  rw [cx_real_lift_apply, cx_imag_lift_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem cx_real_coeff_I_smul (z : Cx V) : realCoeff V (Complex.I • z) = -(imagCoeff V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    rw [TensorProduct.smul_tmul', cx_real_coeff_tmul, cx_imag_coeff_tmul, smul_eq_mul]
    have h : (Complex.I * c).re = -c.im := by simp [Complex.mul_re]
    rw [h, neg_smul]
  | add u v hu hv =>
    simp only [smul_add, map_add, hu, hv, neg_add]

theorem cx_imag_coeff_I_smul (z : Cx V) : imagCoeff V (Complex.I • z) = realCoeff V z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
    rw [TensorProduct.smul_tmul', cx_imag_coeff_tmul, cx_real_coeff_tmul, smul_eq_mul]
    have h : (Complex.I * c).im = c.re := by simp [Complex.mul_im]
    rw [h]
  | add u v hu hv =>
    simp only [smul_add, map_add, hu, hv]

/-- The literal scalar extension of the given real endomorphism. -/
def cxExtend (J : V →ₗ[ℝ] V) : Cx V →ₗ[ℂ] Cx V := J.baseChange ℂ

theorem cx_extend_tmul (J : V →ₗ[ℝ] V) (c : ℂ) (v : V) :
    cxExtend V J (c ⊗ₜ[ℝ] v) = c ⊗ₜ[ℝ] J v :=
  LinearMap.baseChange_tmul J c v

theorem cx_extend_real_lift (J : V →ₗ[ℝ] V) (v : V) :
    cxExtend V J (realLift V v) = realLift V (J v) :=
  cx_extend_tmul V J 1 v

theorem cx_extend_real_coeff (J : V →ₗ[ℝ] V) (z : Cx V) :
    realCoeff V (cxExtend V J z) = J (realCoeff V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => rw [cx_extend_tmul, cx_real_coeff_tmul, cx_real_coeff_tmul, map_smul]
  | add u v hu hv => simp only [map_add,hu,hv]

theorem cx_extend_imag_coeff (J : V →ₗ[ℝ] V) (z : Cx V) :
    imagCoeff V (cxExtend V J z) = J (imagCoeff V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => rw [cx_extend_tmul, cx_imag_coeff_tmul, cx_imag_coeff_tmul, map_smul]
  | add u v hu hv => simp only [map_add,hu,hv]

theorem cx_extend_square (J : V →ₗ[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (z : Cx V) :
    cxExtend V J (cxExtend V J z) = -z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => rw [cx_extend_tmul, cx_extend_tmul, hJ, TensorProduct.tmul_neg]
  | add u v hu hv => simp only [map_add,hu,hv,neg_add]

#print axioms realCoeff
#print axioms imagCoeff
#print axioms cx_real_coeff_tmul
#print axioms cx_imag_coeff_tmul
#print axioms cx_reconstruct
#print axioms cx_I_smul_real_lift
#print axioms cx_real_coeff_I_smul
#print axioms cx_imag_coeff_I_smul
#print axioms cxExtend
#print axioms cx_extend_tmul
#print axioms cx_extend_real_coeff
#print axioms cx_extend_imag_coeff
#print axioms cx_extend_square
end CannasHarness.Chapter14ActualComplexification
