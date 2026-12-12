import CannasHarness.Chapter16LocalExteriorCalculus

/-! The standard positive form on the actual complex product in
Cannas Homework 19 (2), as a genuine native differential two-form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff BigOperators
open ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19Weights
open Ch16LocalExteriorCalculus

variable {K : Type} [Fintype K]
local notation "V" => (K → ℂ)

def realCoordinate (i : K) : V →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj i)

def imaginaryCoordinate (i : K) : V →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj i)

def coordinateArea (i : K) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatizeUncurryFin ((realCoordinate i).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (imaginaryCoordinate i)))

theorem coordinateArea_value (i : K) (u v : V) :
    coordinateArea i ![u,v] = (u i).re * (v i).im - (v i).re * (u i).im := by
  rw [coordinateArea, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h₀ : Fin.removeNth 0 (![u,v] : Fin 2 → V) 0 = v := by rfl
  have h₁ : Fin.removeNth 1 (![u,v] : Fin 2 → V) 0 = u := by rfl
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, h₀, h₁,
    Matrix.cons_val_zero, Matrix.cons_val_one, realCoordinate, imaginaryCoordinate,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  norm_num
  ring

/-- The constant native tensor with the original dx wedge dy sign. -/
def actualComplexStandardTwoForm (K : Type) [Fintype K] : Form (K → ℂ) (K → ℂ) 2 :=
  fun _ => ∑ i : K, coordinateArea i

theorem actualComplexStandardTwoForm_eval (p u v : V) :
    Form.eval₂ (actualComplexStandardTwoForm K) p u v =
      ∑ i : K, ((u i).re * (v i).im - (v i).re * (u i).im) := by
  change (∑ i : K, coordinateArea i) ![u,v] = _
  rw [ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => coordinateArea_value i u v)

/-- Smooth and closed on every native chart, and nondegenerate also
in the zero-dimensional case. -/
def actualComplexStandardSymplectic (K : Type) [Fintype K] :
    SymplecticForm (K → ℂ) (K → ℂ) := by
  refine ⟨actualComplexStandardTwoForm K, ?_, ?_, ?_⟩
  · intro p
    rw [inChart_model]
    exact (contDiff_const : ContDiff ℝ ∞
      (fun _ : K → ℂ => ∑ i : K, coordinateArea i)).contDiffOn
  · intro p y _
    rw [inChart_model]
    change extDerivWithin (Function.const (K → ℂ) (∑ i : K, coordinateArea i)) _ y = 0
    rw [extDerivWithin, fderivWithin_const]
    exact map_zero (alternatizeUncurryFinCLM ℝ (K → ℂ) ℝ)
  · intro p u hu
    let v : K → ℂ := fun i => Complex.I * u i
    have h : (∑ i : K, Complex.normSq (u i)) = 0 := by
      have hh := hu v
      rw [actualComplexStandardTwoForm_eval] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [v,Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
      ring
    have hp' (i : K) : Complex.normSq (u i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).mp h i
        (Finset.mem_univ i)
    funext i
    exact Complex.normSq_eq_zero.mp (hp' i)

theorem actualComplexStandardSymplectic_eval (p u v : V) :
    Form.eval₂ (actualComplexStandardSymplectic K).form p u v =
      ∑ i : K, ((u i).re * (v i).im - (v i).re * (u i).im) :=
  actualComplexStandardTwoForm_eval p u v

#print axioms coordinateArea_value
#print axioms actualComplexStandardTwoForm_eval
#print axioms actualComplexStandardSymplectic
#print axioms actualComplexStandardSymplectic_eval
end CannasHarness.Smooth.Ch25HW19Weights
