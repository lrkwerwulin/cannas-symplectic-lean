import CannasHarness.HW23ActualHaarCartanCoordinates
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Naked real and imaginary evaluation on the actual right polynomial
factor. Exact mutually inverse reconstruction of an exponent coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 65000
noncomputable section
open Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M

def hw23ActualCoeffWith (j : ℕ) (f : ℂ →ₗ[ℝ] ℝ) : Cartan →ₗ[ℝ] Forms :=
  (TensorProduct.rid ℝ Forms).toLinearMap.comp
    (TensorProduct.map LinearMap.id (f.comp ((Polynomial.lcoeff ℂ j).restrictScalars ℝ)))

theorem hw23ActualCoeffWith_tmul (j : ℕ) (f : ℂ →ₗ[ℝ] ℝ) (a : Forms) (p : ℂ[X]) :
    hw23ActualCoeffWith j f (a ⊗ₜ[ℝ] p) = f (p.coeff j) • a := by
  rw [hw23ActualCoeffWith,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul]
  rfl

def hw23ActualCoeffEmbed (j : ℕ) (c : ℂ) : Forms →ₗ[ℝ] Cartan :=
  (TensorProduct.mk ℝ Forms (Polynomial ℂ)).flip (monomial j c)

theorem hw23ActualCoeffEmbed_apply (j : ℕ) (c : ℂ) (a : Forms) :
    hw23ActualCoeffEmbed j c a = a ⊗ₜ[ℝ] monomial j c := rfl

theorem hw23ActualCoeffParts_reconstruct (j : ℕ) (t : Cartan) :
    hw23ActualCoeffEmbed j 1 (hw23ActualCoeffWith j Complex.reLm t) +
      hw23ActualCoeffEmbed j Complex.I (hw23ActualCoeffWith j Complex.imLm t) =
      hw23OriginalExponentProj j t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero,add_zero]
  | tmul a p =>
    simp only [hw23ActualCoeffWith_tmul,hw23ActualCoeffEmbed_apply,
      hw23OriginalExponentProj,TensorProduct.map_tmul,LinearMap.id_apply,TensorProduct.smul_tmul,
      ← TensorProduct.tmul_add]
    congr 1
    change (p.coeff j).re • monomial j (1 : ℂ) + (p.coeff j).im • monomial j Complex.I = _
    rw [Polynomial.smul_monomial,Polynomial.smul_monomial,← map_add (Polynomial.monomial j)]
    have e : (p.coeff j).re • (1 : ℂ) + (p.coeff j).im • Complex.I = p.coeff j := by
      rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    rw [e]
    change monomial j (p.coeff j) = (p.coeff j) • (X : ℂ[X])^j
    exact Polynomial.smul_X_eq_monomial.symm
  | add x y hx hy =>
    simp only [map_add] at *
    rw [←hx,←hy]
    abel

theorem hw23ActualCoeffParts_real (j : ℕ) (u v : Forms) :
    hw23ActualCoeffWith j Complex.reLm
      (hw23ActualCoeffEmbed j 1 u + hw23ActualCoeffEmbed j Complex.I v) = u := by
  simp only [map_add,hw23ActualCoeffEmbed_apply,hw23ActualCoeffWith_tmul,Polynomial.coeff_monomial,if_true]
  change (1 : ℂ).re • u + Complex.I.re • v = u
  simp only [Complex.one_re,Complex.I_re,one_smul,zero_smul,add_zero]

theorem hw23ActualCoeffParts_imag (j : ℕ) (u v : Forms) :
    hw23ActualCoeffWith j Complex.imLm
      (hw23ActualCoeffEmbed j 1 u + hw23ActualCoeffEmbed j Complex.I v) = v := by
  simp only [map_add,hw23ActualCoeffEmbed_apply,hw23ActualCoeffWith_tmul,Polynomial.coeff_monomial,if_true]
  change (1 : ℂ).im • u + Complex.I.im • v = v
  simp only [Complex.one_im,Complex.I_im,one_smul,zero_smul,zero_add]

#print axioms hw23ActualCoeffWith_tmul
#print axioms hw23ActualCoeffEmbed_apply
#print axioms hw23ActualCoeffParts_reconstruct
#print axioms hw23ActualCoeffParts_real
#print axioms hw23ActualCoeffParts_imag

end CannasHarness.HW23
