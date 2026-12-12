import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! The actual homogeneous logarithmic potential on punctured complex
Euclidean space in Homework 20 (2), in the stated real conventions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Complex ContinuousLinearMap ContinuousAlternatingMap
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℂ ι
local notation "L" => (V →L[ℝ] ℂ)
local notation "CF" k => V [⋀^Fin k]→L[ℝ] ℂ
local notation "IP" => inner ℂ

def bookSquareNorm (z : V) : ℝ := ‖z‖^2

theorem bookSquareNorm_ne {z : V} (hz : z ≠ 0) : bookSquareNorm z ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mpr hz)

def bookComplexInner : V →L[ℝ] L :=
  LinearMap.mkContinuous₂
    { toFun := fun z => (innerₛₗ ℂ z).restrictScalars ℝ
      map_add' v w := by
        ext u
        change IP (v+w) u = IP v u + IP w u
        exact inner_add_left _ _ _
      map_smul' r v := by
        ext u
        change IP (r • v) u = r • IP v u
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r v,inner_smul_left]
        simp [Complex.real_smul] } 1
    (fun z v => by
      change ‖IP z v‖ ≤ 1 * ‖z‖ * ‖v‖
      simpa only [one_mul] using norm_inner_le_norm z v)

@[simp] theorem bookComplexInner_apply (z v : V) : bookComplexInner z v = IP z v := rfl

def bookSquareNormD (z : V) : V →L[ℝ] ℝ :=
  2 • Complex.reCLM.comp (bookComplexInner z)

theorem bookSquareNormD_apply (z v : V) : bookSquareNormD z v = 2 * (IP z v).re := by
  rw [bookSquareNormD,two_smul,_root_.add_apply,two_mul]
  rfl

theorem bookSquareNorm_hasFDerivAt (z : V) : HasFDerivAt bookSquareNorm (bookSquareNormD z) z := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have e : (2 • innerSL ℝ z : V →L[ℝ] ℝ) = bookSquareNormD z := by
    ext v
    rfl
  rw [e] at h
  exact h

def homogeneousLog (z : V) : ℂ := (Real.log (bookSquareNorm z) : ℂ)

theorem fderiv_homogeneousLog (z v : V) (hz : z ≠ 0) :
    fderiv ℝ homogeneousLog z v = ((2*(IP z v).re / bookSquareNorm z : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    ((bookSquareNorm_hasFDerivAt z).log (bookSquareNorm_ne hz))
  change HasFDerivAt homogeneousLog _ z at h
  rw [h.fderiv]
  change (((bookSquareNorm z)⁻¹ * bookSquareNormD z v : ℝ) : ℂ) = _
  rw [bookSquareNormD_apply,div_eq_mul_inv,mul_comm]

private def oneFormL : L →L[ℝ] CF 1 :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Actual anti-holomorphic part of the homogeneous logarithmic differential. -/
def homogeneousBar (z : V) : CF 1 :=
  oneFormL ((bookSquareNorm z)⁻¹ • bookComplexInner.flip z)

theorem homogeneousBar_eval (z v : V) :
    homogeneousBar z ![v] = (bookSquareNorm z)⁻¹ • IP v z := rfl

theorem homogeneousBar_is_delBar (z v : V) (hz : z ≠ 0) :
    homogeneousBar z ![v] =
      (fderiv ℝ homogeneousLog z v + Complex.I * fderiv ℝ homogeneousLog z (Complex.I • v))/2 := by
  rw [homogeneousBar_eval, fderiv_homogeneousLog z v hz,
    fderiv_homogeneousLog z (Complex.I • v) hz,inner_smul_right]
  have h : IP v z = conj (IP z v) := (inner_conj_symm _ _).symm
  have hI : (Complex.I * IP z v).re = -(IP z v).im := by simp [Complex.mul_re]
  rw [h,hI]
  apply Complex.ext
  · simp only [Complex.smul_re, Complex.conj_re, Complex.div_ofNat_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      mul_zero, zero_mul, sub_self, add_zero]
    rw [div_eq_mul_inv]
    ring
  · simp only [Complex.smul_im, Complex.conj_im, Complex.div_ofNat_im, Complex.add_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      one_mul, zero_add, mul_zero]
    rw [div_eq_mul_inv]
    ring

theorem homogeneousBar_smooth_at (z : V) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ homogeneousBar z := by
  have hn : ContDiffAt ℝ ∞ (fun z : V => (bookSquareNorm z)⁻¹) z :=
    ((contDiff_norm_sq ℂ).contDiffAt (x := z)).inv (bookSquareNorm_ne hz)
  exact oneFormL.contDiff.contDiffAt.comp z (hn.smul (bookComplexInner (ι := ι)).flip.contDiff.contDiffAt)

#print axioms bookSquareNorm_hasFDerivAt
#print axioms fderiv_homogeneousLog
#print axioms homogeneousBar_is_delBar
#print axioms homogeneousBar_smooth_at
end CannasHarness.Smooth.Ch26HW20Hopf
