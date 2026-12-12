import CannasHarness.Chapter26ActualHW20HomogeneousBar
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Actual exterior derivative of the homogeneous anti-holomorphic
logarithmic differential. Its planewise coefficients and type are computed
directly, without assuming a descent or a moment-map identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Complex ContinuousLinearMap ContinuousAlternatingMap
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "F" k => V [⋀^Fin k]→L[ℝ] ℂ
local notation "IP" => inner ℂ

theorem homogeneousBar_eval_jet (z u v : V) (hz : z ≠ 0) :
    fderiv ℝ (fun y : V => homogeneousBar y ![v]) z u =
      (bookSquareNorm z)⁻¹ • IP v u -
        (2*(IP z u).re/(bookSquareNorm z)^2) • IP v z := by
  let B : ℝ →L[ℝ] ℝ := toSpanSingleton ℝ (-((bookSquareNorm z)^2)⁻¹)
  have hD := (hasFDerivAt_inv (x := bookSquareNorm z) (bookSquareNorm_ne hz)).comp z
    (bookSquareNorm_hasFDerivAt z)
  change HasFDerivAt (fun y : V => (bookSquareNorm y)⁻¹) (B.comp (bookSquareNormD z)) z at hD
  have h := hD.smul (bookComplexInner v).hasFDerivAt
  have hf : (fun y : V => homogeneousBar y ![v]) =
      ((fun y : V => (bookSquareNorm y)⁻¹) • (bookComplexInner v : V → ℂ)) :=
    funext (fun y => homogeneousBar_eval y v)
  rw [hf,h.fderiv]
  change (bookSquareNorm z)⁻¹ • IP v u +
    (bookSquareNormD z u * (-((bookSquareNorm z)^2)⁻¹)) • IP v z = _
  rw [bookSquareNormD_apply]
  have hsign : 2 * (IP z u).re * (-((bookSquareNorm z)^2)⁻¹) =
      -(2 * (IP z u).re/(bookSquareNorm z)^2) := by rw [div_eq_mul_inv]; ring
  rw [hsign,neg_smul,sub_eq_add_neg]

private theorem extDeriv_apply_pair (A : V → F 1) (z u v : V)
    (h : DifferentiableAt ℝ A z) :
    extDeriv A z ![u,v] =
      fderiv ℝ (fun y : V => A y ![v]) z u - fderiv ℝ (fun y : V => A y ![u]) z v := by
  rw [extDeriv_apply h, Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  rw [h0,h1]
  change (1 : ℤ) • fderiv ℝ (fun y : V => A y ![v]) z u +
    (-1 : ℤ) • fderiv ℝ (fun y : V => A y ![u]) z v = _
  simp [sub_eq_add_neg]

/-- The homogeneous Hermitian kernel on the entire punctured space. -/
def homogeneousKernel (z u v : V) : ℂ :=
  IP u v / (bookSquareNorm z : ℂ) -
    IP u z * IP z v / (bookSquareNorm z : ℂ)^2

private theorem conj_pair_re (z u : V) :
    2 * ((IP z u).re : ℂ) = IP z u + IP u z := by
  have h := (Complex.add_conj (IP z u)).symm
  rw [inner_conj_symm (𝕜 := ℂ) u z] at h
  push_cast at h
  exact h

theorem homogeneousBar_extDeriv (z u v : V) (hz : z ≠ 0) :
    extDeriv homogeneousBar z ![u,v] =
      homogeneousKernel z v u - homogeneousKernel z u v := by
  rw [extDeriv_apply_pair homogeneousBar z u v
    ((homogeneousBar_smooth_at z hz).differentiableAt (by simp)),
    homogeneousBar_eval_jet z u v hz,homogeneousBar_eval_jet z v u hz]
  unfold homogeneousKernel
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [conj_pair_re z u,conj_pair_re z v]
  ring

theorem homogeneousKernel_conj (z u v : V) :
    conj (homogeneousKernel z u v) = homogeneousKernel z v u := by
  unfold homogeneousKernel
  simp only [map_sub,map_div₀,map_mul,map_pow,Complex.conj_ofReal,inner_conj_symm]
  ring

theorem homogeneousKernel_mulI_right (z u v : V) :
    homogeneousKernel z u (Complex.I • v) = Complex.I * homogeneousKernel z u v := by
  unfold homogeneousKernel
  rw [inner_smul_right,inner_smul_right]
  ring

theorem homogeneousKernel_mulI_left (z u v : V) :
    homogeneousKernel z (Complex.I • u) v = -Complex.I * homogeneousKernel z u v := by
  rw [← homogeneousKernel_conj z v (Complex.I • u),homogeneousKernel_mulI_right,
    map_mul,Complex.conj_I,homogeneousKernel_conj]

/-- The genuine exterior derivative is already of type (1,1): the mixed
Dolbeault projection loses no part of it. -/
theorem homogeneousBar_extDeriv_type11 (z u v : V) (hz : z ≠ 0) :
    extDeriv homogeneousBar z ![Complex.I • u,Complex.I • v] =
      extDeriv homogeneousBar z ![u,v] := by
  rw [homogeneousBar_extDeriv z _ _ hz,homogeneousBar_extDeriv z u v hz]
  simp only [homogeneousKernel_mulI_left,homogeneousKernel_mulI_right]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The book's literal i/2 normalization of the homogeneous mixed derivative. -/
def homogeneousFS (z : V) : F 2 :=
  (Complex.I/2) • extDeriv homogeneousBar z

theorem homogeneousFS_eval (z u v : V) (hz : z ≠ 0) :
    homogeneousFS z ![u,v] = ((homogeneousKernel z u v).im : ℂ) := by
  rw [homogeneousFS,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    homogeneousBar_extDeriv z u v hz,← homogeneousKernel_conj z u v]
  generalize homogeneousKernel z u v = w
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.I_re,Complex.I_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,sub_self,mul_zero,zero_sub,
      Complex.ofReal_re]
    ring
  · simp [Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im]

/-- Exact restriction on the real hyperplane tangent to the unit sphere;
the use of actual manifold derivatives is in the next module. -/
theorem homogeneousFS_eval_unit_hyperplane (z u v : V) (hn : bookSquareNorm z = 1)
    (hu : (IP z u).re = 0) (hv : (IP z v).re = 0) :
    homogeneousFS z ![u,v] = ((IP u v).im : ℂ) := by
  have hz : z ≠ 0 := by intro h; simp [h,bookSquareNorm] at hn
  rw [homogeneousFS_eval z u v hz,homogeneousKernel,hn,Complex.ofReal_one,div_one,one_pow,div_one]
  have hu' : (IP u z).re = 0 := (inner_re_symm (𝕜 := ℂ) u z).trans hu
  have he : (IP u z * IP z v).im = 0 := by simp [Complex.mul_im,hu',hv]
  rw [Complex.sub_im,he,sub_zero]

#print axioms homogeneousBar_eval_jet
#print axioms homogeneousBar_extDeriv
#print axioms homogeneousBar_extDeriv_type11
#print axioms homogeneousFS_eval
#print axioms homogeneousFS_eval_unit_hyperplane
end CannasHarness.Smooth.Ch26HW20Hopf
