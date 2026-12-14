import CannasHarness.Chapter14ActualTangentTypeIdentifications

/-!
# The canonical pairing on the genuine complexification of a real dual

This is the actual tensor product of the real dual, paired with the actual
tensor product of the real space, not just a type decomposition of preexisting
complex-valued one-forms. Its pure-tensor evaluation and inverse are exact.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule
namespace CannasHarness.Chapter14ActualComplexification

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

abbrev RealDual := V →ₗ[ℝ] ℝ
abbrev TensorDual := Cx V →ₗ[ℂ] ℂ

/-- The genuine scalar extension adjunction in the special case of covectors. -/
def cxCovectorAdjunction : (V →ₗ[ℝ] ℂ) ≃ₗ[ℂ] TensorDual V :=
  (LinearMap.ringLmapEquivSelf ℂ ℂ (V →ₗ[ℝ] ℂ)).symm.trans
    (TensorProduct.AlgebraTensorModule.lift.equiv ℝ ℂ ℂ ℂ V ℂ)

theorem cx_covector_adjunction_tmul (f : V →ₗ[ℝ] ℂ) (a : ℂ) (v : V) :
    cxCovectorAdjunction V f (a ⊗ₜ[ℝ] v) = a * f v := rfl

theorem cx_covector_adjunction_inverse (f : TensorDual V) (v : V) :
    (cxCovectorAdjunction V).symm f v = f (realLift V v) := rfl

/-- Convert an ordinary real covector to a real-linear complex-valued covector. -/
def cxRealDualInclude : RealDual V →ₗ[ℝ] (V →ₗ[ℝ] ℂ) where
  toFun f := Complex.ofRealAm.toLinearMap.comp f
  map_add' f g := by ext v; exact map_add Complex.ofRealAm (f v) (g v)
  map_smul' r f := by
    ext v
    exact Complex.ofRealAm.toLinearMap.map_smul r (f v)

def cxTensorEvaluate : Cx (RealDual V) →ₗ[ℂ] (V →ₗ[ℝ] ℂ) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (RealDual V →ₗ[ℝ] (V →ₗ[ℝ] ℂ)) (cxRealDualInclude V))

theorem cx_tensor_evaluate_tmul (a : ℂ) (f : RealDual V) (v : V) :
    cxTensorEvaluate V (a ⊗ₜ[ℝ] f) v = a * (f v : ℂ) := rfl

theorem cx_tensor_evaluate_re_coeff (q : Cx (RealDual V)) :
    Complex.reLm.comp (cxTensorEvaluate V q) = realCoeff (RealDual V) q := by
  induction q using TensorProduct.induction_on with
  | zero => ext v; simp
  | tmul a f =>
    ext v
    rw [LinearMap.comp_apply, cx_tensor_evaluate_tmul, cx_real_coeff_tmul]
    change (a * (f v : ℂ)).re = a.re * f v
    simp [Complex.mul_re]
  | add u v hu hv =>
    rw [map_add, LinearMap.comp_add, hu, hv, map_add]

theorem cx_tensor_evaluate_im_coeff (q : Cx (RealDual V)) :
    Complex.imLm.comp (cxTensorEvaluate V q) = imagCoeff (RealDual V) q := by
  induction q using TensorProduct.induction_on with
  | zero => ext v; simp
  | tmul a f =>
    ext v
    rw [LinearMap.comp_apply, cx_tensor_evaluate_tmul, cx_imag_coeff_tmul]
    change (a * (f v : ℂ)).im = a.im * f v
    simp [Complex.mul_im]
  | add u v hu hv =>
    rw [map_add, LinearMap.comp_add, hu, hv, map_add]

/-- The complexification of the real dual is genuinely all complex-valued
real-linear covectors; the inverse is the tensor using Re and Im components. -/
def cxTensorEvaluateEquiv : Cx (RealDual V) ≃ₗ[ℂ] (V →ₗ[ℝ] ℂ) := by
  refine { cxTensorEvaluate V with
    invFun := fun f => realLift (RealDual V) (Complex.reLm.comp f) +
      imagLift (RealDual V) (Complex.imLm.comp f)
    left_inv := ?_
    right_inv := ?_ }
  · intro q
    change realLift (RealDual V) (Complex.reLm.comp (cxTensorEvaluate V q)) +
      imagLift (RealDual V) (Complex.imLm.comp (cxTensorEvaluate V q)) = q
    rw [cx_tensor_evaluate_re_coeff, cx_tensor_evaluate_im_coeff, cx_reconstruct]
  · intro f
    ext v
    change cxTensorEvaluate V ((realLift (RealDual V) (Complex.reLm.comp f)) +
      (imagLift (RealDual V) (Complex.imLm.comp f))) v = f v
    rw [map_add, LinearMap.add_apply, cx_real_lift_apply, cx_imag_lift_apply,
      cx_tensor_evaluate_tmul, cx_tensor_evaluate_tmul]
    change 1 * ((f v).re : ℂ) + Complex.I * ((f v).im : ℂ) = f v
    rw [one_mul, mul_comm Complex.I ((f v).im : ℂ), Complex.re_add_im]

/-- Canonical complex-linear comparison with the dual of the actual
complexified real fiber, proved without a finite-dimensional hypothesis. -/
def cxCanonicalDual : Cx (RealDual V) ≃ₗ[ℂ] TensorDual V :=
  (cxTensorEvaluateEquiv V).trans (cxCovectorAdjunction V)

theorem cx_canonical_dual_tmul (a b : ℂ) (f : RealDual V) (v : V) :
    cxCanonicalDual V (a ⊗ₜ[ℝ] f) (b ⊗ₜ[ℝ] v) = a * b * (f v : ℂ) := by
  change cxCovectorAdjunction V (cxTensorEvaluate V (a ⊗ₜ[ℝ] f)) (b ⊗ₜ[ℝ] v) = _
  rw [cx_covector_adjunction_tmul, cx_tensor_evaluate_tmul]
  ring

theorem cx_canonical_dual_inverse (f : TensorDual V) :
    (cxCanonicalDual V).symm f =
      (1:ℂ) ⊗ₜ[ℝ] (Complex.reLm.comp ((cxCovectorAdjunction V).symm f)) +
      Complex.I ⊗ₜ[ℝ] (Complex.imLm.comp ((cxCovectorAdjunction V).symm f)) :=
  rfl

#print axioms cxCovectorAdjunction
#print axioms cx_covector_adjunction_tmul
#print axioms cx_covector_adjunction_inverse
#print axioms cxRealDualInclude
#print axioms cxTensorEvaluate
#print axioms cx_tensor_evaluate_tmul
#print axioms cx_tensor_evaluate_re_coeff
#print axioms cx_tensor_evaluate_im_coeff
#print axioms cxTensorEvaluateEquiv
#print axioms cxCanonicalDual
#print axioms cx_canonical_dual_tmul
#print axioms cx_canonical_dual_inverse
end CannasHarness.Chapter14ActualComplexification
