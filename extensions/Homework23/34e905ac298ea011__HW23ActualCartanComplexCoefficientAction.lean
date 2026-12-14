import CannasHarness.HW23ActualCartanExponentComplexParts
import CannasHarness.HW23OriginalComplexTensorScalar

/-! This is the *existing* complex scalar on the right polynomial factor.
Its real-coordinate matrix has the true coefficients of multiplication by z. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Polynomial
open scoped Manifold ContDiff TensorProduct CannasHarness.HW23ComplexScalar
namespace CannasHarness.HW23
open HW23ComplexScalar

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M

theorem hw23ActualCoeffWith_real_complex_smul (j : ℕ) (z : ℂ) (t : Cartan) :
    hw23ActualCoeffWith j Complex.reLm (z • t) =
      z.re • hw23ActualCoeffWith j Complex.reLm t -
      z.im • hw23ActualCoeffWith j Complex.imLm t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero,map_zero,sub_zero]
  | tmul a p =>
    rw [complex_smul_tmul,hw23ActualCoeffWith_tmul,hw23ActualCoeffWith_tmul,
      hw23ActualCoeffWith_tmul,Polynomial.coeff_smul,smul_eq_mul]
    change (z * p.coeff j).re • a = z.re • ((p.coeff j).re • a) - z.im • ((p.coeff j).im • a)
    rw [Complex.mul_re,sub_smul,mul_smul,mul_smul]
  | add x y hx hy =>
    rw [smul_add,map_add,hx,hy]
    simp only [map_add,smul_add]
    abel

theorem hw23ActualCoeffWith_imag_complex_smul (j : ℕ) (z : ℂ) (t : Cartan) :
    hw23ActualCoeffWith j Complex.imLm (z • t) =
      z.re • hw23ActualCoeffWith j Complex.imLm t +
      z.im • hw23ActualCoeffWith j Complex.reLm t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero,map_zero,add_zero]
  | tmul a p =>
    rw [complex_smul_tmul,hw23ActualCoeffWith_tmul,hw23ActualCoeffWith_tmul,
      hw23ActualCoeffWith_tmul,Polynomial.coeff_smul,smul_eq_mul]
    change (z * p.coeff j).im • a = z.re • ((p.coeff j).im • a) + z.im • ((p.coeff j).re • a)
    rw [Complex.mul_im,add_smul,mul_smul,mul_smul]
  | add x y hx hy =>
    rw [smul_add,map_add,hx,hy]
    simp only [map_add,smul_add]
    abel

#print axioms hw23ActualCoeffWith_real_complex_smul
#print axioms hw23ActualCoeffWith_imag_complex_smul
end CannasHarness.HW23
