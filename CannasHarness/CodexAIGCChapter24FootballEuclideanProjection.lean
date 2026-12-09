import CannasHarness.CodexAIGCChapter24FootballWeightedStabilizers
import CannasHarness.CodexAIGCChapter24WeightedCircleHamiltonIdentity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Draft: pointwise horizontal geometry of the chosen ambient Euclidean
metric on the literal weighted level. Cannas §24.5 PDF 158:b005–b006 and
159:b001 locate the examples; the formulas below are an independent
calculation, not quoted from Cannas. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Matrix

namespace CannasHarness.Smooth.Ch24Football

/-- Real Euclidean scalar product on one complex coordinate. -/
def realDot (z v : ℂ) : ℝ := z.re * v.re + z.im * v.im

/-- Chosen Euclidean (not product max-norm) scalar product on ℂ². -/
def realDot₂ (z v : ℂ × ℂ) : ℝ := realDot z.1 v.1 + realDot z.2 v.2

theorem footballMoment_fderiv (k l : ℕ) (z v : ℂ × ℂ) :
    fderiv ℝ (footballMoment k l) z v =
      -((k : ℝ) * realDot z.1 v.1 + (l : ℝ) * realDot z.2 v.2) := by
  let r1 := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let i1 := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let r2 := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let i2 := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hr1 := r1.hasFDerivAt (x := z)
  have hi1 := i1.hasFDerivAt (x := z)
  have hr2 := r2.hasFDerivAt (x := z)
  have hi2 := i2.hasFDerivAt (x := z)
  have h := (((hr1.mul hr1).add (hi1.mul hi1)).const_mul (k : ℝ)).add
    (((hr2.mul hr2).add (hi2.mul hi2)).const_mul (l : ℝ))
  have hp := h.const_mul (-(1 / 2 : ℝ))
  have he : footballMoment k l =
      fun p => -(1 / 2 : ℝ) * ((k : ℝ) * (r1 p * r1 p + i1 p * i1 p) +
        (l : ℝ) * (r2 p * r2 p + i2 p * i2 p)) := by
    funext p
    simp only [footballMoment, Complex.normSq_apply, r1, r2, i1, i2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [he]
  have hd := congrArg (fun L : (ℂ × ℂ) →L[ℝ] ℝ => L v) hp.fderiv
  refine hd.trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, realDot, r1, i1, r2, i2,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply]
  ring

/-- The actual orbit velocity, using the same circle-angle parametrization
as the displayed action, rather than a normalized guessed vertical. -/
def footballVertical (k l : ℕ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((k : ℂ) * Complex.I * z.1, (l : ℂ) * Complex.I * z.2)

theorem footballVertical_deriv (k l : ℕ) (z : ℂ × ℂ) :
    deriv (fun t : ℝ => (footballAction k l).smul (Circle.exp t) z) 0 =
      footballVertical k l z := by
  have ha := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
  have hb : HasDerivAt (fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) Complex.I 0 := by
    simpa only [Circle.coe_exp, Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul] using ha
  have h1 := (hb.pow k).mul_const z.1
  have h2 := (hb.pow l).mul_const z.2
  change deriv (fun t : ℝ => (((Circle.exp t : Circle) : ℂ)^k * z.1,
    ((Circle.exp t : Circle) : ℂ)^l * z.2)) 0 = _
  simpa only [Pi.pow_apply, Circle.exp_zero, Circle.coe_one, one_pow, mul_one, one_mul,
    footballVertical] using (h1.prodMk h2).deriv

private theorem realDot₂_sub_smul (z p v : ℂ × ℂ) (t : ℝ) :
    realDot₂ z (p - t • v) = realDot₂ z p - t * realDot₂ z v := by
  simp [realDot₂,realDot,Complex.sub_re,Complex.sub_im]
  ring

private theorem realDot₂_symm (z v : ℂ × ℂ) : realDot₂ z v = realDot₂ v z := by
  unfold realDot₂ realDot
  ring

def footballHorizontal (k l : ℕ) (z v : ℂ × ℂ) : ℂ × ℂ :=
  let V := footballVertical k l z
  v - (realDot₂ v V / realDot₂ V V) • V

theorem footballVertical_tangent (k l : ℕ) (z : ℂ × ℂ) :
    fderiv ℝ (footballMoment k l) z (footballVertical k l z) = 0 := by
  rw [footballMoment_fderiv]
  simp [footballVertical,realDot,Complex.mul_re,Complex.mul_im]
  ring

theorem footballHorizontal_tangent (k l : ℕ) (z v : ℂ × ℂ)
    (hv : fderiv ℝ (footballMoment k l) z v = 0) :
    fderiv ℝ (footballMoment k l) z (footballHorizontal k l z v) = 0 := by
  unfold footballHorizontal
  rw [map_sub,map_smul,hv,footballVertical_tangent,smul_zero,sub_zero]

theorem footballHorizontal_orthogonal (k l : ℕ) (z v : ℂ × ℂ)
    (hV : realDot₂ (footballVertical k l z) (footballVertical k l z) ≠ 0) :
    realDot₂ (footballVertical k l z) (footballHorizontal k l z v) = 0 := by
  unfold footballHorizontal
  rw [realDot₂_sub_smul, div_mul_cancel₀ _ hV, realDot₂_symm (footballVertical k l z),sub_self]

theorem footballHorizontal_sq (k l : ℕ) (z v : ℂ × ℂ)
    (hV : realDot₂ (footballVertical k l z) (footballVertical k l z) ≠ 0) :
    realDot₂ (footballHorizontal k l z v) (footballHorizontal k l z v) =
      realDot₂ v v -
        (realDot₂ v (footballVertical k l z))^2 /
          realDot₂ (footballVertical k l z) (footballVertical k l z) := by
  let V := footballVertical k l z
  let t := realDot₂ v V / realDot₂ V V
  change realDot₂ (v - t • V) (v - t • V) = _
  rw [realDot₂_sub_smul,realDot₂_symm (v - t • V) v,realDot₂_sub_smul,
    realDot₂_symm (v - t • V) V,realDot₂_sub_smul,realDot₂_symm V v]
  dsimp only [t,V]
  field_simp [hV]
  ring

/-- The horizontal representative is independent of adding vertical
velocity; hence the pointwise quadratic form descends to tangent classes. -/
theorem footballHorizontal_add_vertical (k l : ℕ) (z v : ℂ × ℂ) (t : ℝ)
    (hV : realDot₂ (footballVertical k l z) (footballVertical k l z) ≠ 0) :
    footballHorizontal k l z (v + t • footballVertical k l z) =
      footballHorizontal k l z v := by
  let V := footballVertical k l z
  have hd : realDot₂ (v + t • V) V = realDot₂ v V + t * realDot₂ V V := by
    simp [realDot₂,realDot,Complex.add_re,Complex.add_im]
    ring
  change v + t • V - (realDot₂ (v + t • V) V / realDot₂ V V) • V =
    v - (realDot₂ v V / realDot₂ V V) • V
  rw [hd,add_div,mul_div_cancel_right₀ _ hV,add_smul]
  abel

/-- Positive first-coordinate gauge radius on the open Cartesian disk. -/
def footballGaugeRadius (k l : ℕ) (C : ℝ) (w : ℂ) : ℝ :=
  Real.sqrt ((C - (l : ℝ) * Complex.normSq w) / k)

def footballGauge (k l : ℕ) (C : ℝ) (w : ℂ) : ℂ × ℂ :=
  ((footballGaugeRadius k l C w : ℂ),w)

theorem footballGauge_on_level (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (h : (l : ℝ) * Complex.normSq w < C) :
    0 < footballGaugeRadius k l C w ∧
      footballMoment k l (footballGauge k l C w) = -C / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hr := div_pos (sub_pos.mpr h) hkR
  constructor
  · exact Real.sqrt_pos.mpr hr
  · unfold footballMoment footballGauge footballGaugeRadius
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hr.le, mul_div_cancel₀ _ hkR.ne']
    ring

/-- The unique real-first-coordinate lift of a Cartesian velocity, obtained
from the actual level differential. No condition is placed on u. -/
def footballGaugeLift (k l : ℕ) (ρ : ℝ) (w u : ℂ) : ℂ × ℂ :=
  (((-(l : ℝ) * realDot w u / ((k : ℝ) * ρ)) : ℝ),u)

theorem footballGaugeLift_level_tangent (k l : ℕ) (ρ : ℝ) (w u : ℂ)
    (hk : 0 < k) (hρ : 0 < ρ) :
    fderiv ℝ (footballMoment k l) ((ρ : ℂ),w) (footballGaugeLift k l ρ w u) = 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [footballMoment_fderiv]
  simp only [footballGaugeLift, realDot, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  field_simp [hkR.ne',hρ.ne']
  ring

/-- Algebraic polar coefficients evaluated at the positive gauge point. -/
def footballA (k l : ℕ) (ρ : ℝ) (w : ℂ) : ℝ :=
  1 + (l : ℝ)^2 / ((k : ℝ)^2 * ρ^2) * Complex.normSq w

def footballB (k l : ℕ) (ρ : ℝ) (w : ℂ) : ℝ :=
  (footballA k l ρ w)⁻¹

private theorem realDot_rotate_sq (w u : ℂ) :
    (realDot w u)^2 + (realDot (Complex.I * w) u)^2 =
      Complex.normSq w * Complex.normSq u := by
  simp [realDot,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

/-- Pointwise Cartesian horizontal quadratic form; no division by |w|,
so the formula includes the tip. -/
theorem footballHorizontal_cartesian (k l : ℕ) (ρ : ℝ) (w u : ℂ)
    (hk : 0 < k) (hρ : 0 < ρ) :
    realDot₂
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u))
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u)) =
      footballB k l ρ w * Complex.normSq u +
        ((l : ℝ)^2 / ((k : ℝ)^2 * ρ^2)) *
          (1 + footballB k l ρ w) * (realDot w u)^2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let D := (k : ℝ)^2 * ρ^2 + (l : ℝ)^2 * Complex.normSq w
  have hD : 0 < D := by
    apply add_pos_of_pos_of_nonneg
    · positivity
    · exact mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
  have hv : realDot₂ (footballVertical k l ((ρ : ℂ),w))
      (footballVertical k l ((ρ : ℂ),w)) = D := by
    simp [D,realDot₂,realDot,footballVertical,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]
    ring
  have hvn : realDot₂ (footballVertical k l ((ρ : ℂ),w))
      (footballVertical k l ((ρ : ℂ),w)) ≠ 0 := by rw [hv]; exact hD.ne'
  rw [footballHorizontal_sq k l _ _ hvn, hv]
  have hp : realDot₂ (footballGaugeLift k l ρ w u)
      (footballVertical k l ((ρ : ℂ),w)) = (l : ℝ) * realDot (Complex.I*w) u := by
    simp only [realDot₂,realDot,footballGaugeLift,footballVertical,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      Complex.I_re,Complex.I_im]
    ring
  have hq : realDot₂ (footballGaugeLift k l ρ w u) (footballGaugeLift k l ρ w u) =
      Complex.normSq u + (l : ℝ)^2 / ((k : ℝ)^2 * ρ^2) * (realDot w u)^2 := by
    simp only [footballGaugeLift,realDot₂,realDot,Complex.ofReal_re,Complex.ofReal_im,
      Complex.normSq_apply,zero_mul,add_zero]
    field_simp [hkR.ne',hρ.ne']
    ring
  rw [hp,hq,mul_pow]
  rw [show (realDot (Complex.I * w) u)^2 =
      Complex.normSq w * Complex.normSq u - (realDot w u)^2 by
    linarith only [realDot_rotate_sq w u]]
  have hA : footballA k l ρ w = D / ((k : ℝ)^2 * ρ^2) := by
    unfold footballA D
    field_simp [hkR.ne',hρ.ne']
  rw [footballB,hA,inv_div]
  dsimp only [D] at hD ⊢
  field_simp [hkR.ne',hρ.ne',hD.ne']
  ring

/-- Direct chain-rule computation of the first coordinate of the gauge
map along every ambient straight line through the disk. -/
theorem footballGaugeRadius_deriv (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hk : 0 < k) (h : (l : ℝ) * Complex.normSq w < C) :
    HasDerivAt (fun t : ℝ => footballGaugeRadius k l C (w + t • u))
      (-(l : ℝ) * realDot w u / ((k : ℝ) * footballGaugeRadius k l C w)) 0 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  let x := fun t : ℝ => w.re + t * u.re
  let y := fun t : ℝ => w.im + t * u.im
  have hx : HasDerivAt x u.re 0 := by
    change HasDerivAt ((fun _ : ℝ => w.re) + fun t => t*u.re) u.re 0
    simpa only [id_eq,zero_add,one_mul] using ((hasDerivAt_const (0 : ℝ) w.re).add
      ((hasDerivAt_id (0 : ℝ)).mul_const u.re))
  have hy : HasDerivAt y u.im 0 := by
    change HasDerivAt ((fun _ : ℝ => w.im) + fun t => t*u.im) u.im 0
    simpa only [id_eq,zero_add,one_mul] using ((hasDerivAt_const (0 : ℝ) w.im).add
      ((hasDerivAt_id (0 : ℝ)).mul_const u.im))
  let F : ℝ → ℝ := fun t => (C - (l : ℝ) * Complex.normSq (w + t • u)) / k
  have hF : HasDerivAt F (-(2 * (l : ℝ) * realDot w u) / k) 0 := by
    have hd := ((hasDerivAt_const (0 : ℝ) C).sub
      (((hx.mul hx).add (hy.mul hy)).const_mul (l : ℝ))).div_const (k : ℝ)
    have he : F = fun t => (C - (l : ℝ) *
        (x t * x t + y t * y t)) / k := by
      funext t
      simp [F,x,y,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    have hc : -(2 * (l : ℝ) * realDot w u) / k =
        (0 - (l : ℝ) * (u.re * x 0 + x 0 * u.re +
          (u.im * y 0 + y 0 * u.im))) / k := by
      simp [x,y,realDot]
      ring
    rw [he,hc]
    exact hd
  have hF0 : F 0 = (C - (l : ℝ) * Complex.normSq w) / k := by simp [F]
  have hp : 0 < F 0 := by rw [hF0]; exact div_pos (sub_pos.mpr h) hkR
  have hder := (Real.hasDerivAt_sqrt hp.ne').comp 0 hF
  have hρ : 0 < footballGaugeRadius k l C w := (footballGauge_on_level k l C w hk h).1
  have he : (1 / (2 * Real.sqrt (F 0))) * (-(2 * (l : ℝ) * realDot w u) / k) =
      -(l : ℝ) * realDot w u / ((k : ℝ) * footballGaugeRadius k l C w) := by
    rw [hF0, ← footballGaugeRadius]
    field_simp [hkR.ne',hρ.ne']
  rw [he] at hder
  exact hder

theorem footballGauge_deriv (k l : ℕ) (C : ℝ) (w u : ℂ)
    (hk : 0 < k) (h : (l : ℝ) * Complex.normSq w < C) :
    HasDerivAt (fun t : ℝ => footballGauge k l C (w + t • u))
      (footballGaugeLift k l (footballGaugeRadius k l C w) w u) 0 := by
  have hρ := footballGaugeRadius_deriv k l C w u hk h
  have h1 := (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt 0 hρ
  have h2 : HasDerivAt (fun t : ℝ => w + t • u) u 0 := by
    change HasDerivAt ((fun _ : ℝ => w) + fun t => t • u) u 0
    simpa only [id_eq,zero_add,one_smul] using (hasDerivAt_const (0 : ℝ) w).add
      ((hasDerivAt_id (0 : ℝ)).smul_const u)
  simpa only [Function.comp_apply,Complex.ofRealCLM_apply,footballGauge,footballGaugeLift]
    using h1.prodMk h2

def footballCartesianMatrix (k l : ℕ) (ρ : ℝ) (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let B := footballB k l ρ w
  let d := (l : ℝ)^2 / ((k : ℝ)^2 * ρ^2) * (1+B)
  !![B + d*w.re^2, d*w.re*w.im; d*w.re*w.im, B + d*w.im^2]

theorem footballCartesianMatrix_eval (k l : ℕ) (ρ : ℝ) (w u : ℂ)
    (hk : 0 < k) (hρ : 0 < ρ) :
    let M := footballCartesianMatrix k l ρ w
    let H := footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u)
    realDot₂ H H = M 0 0 * u.re^2 + 2*M 0 1 * u.re*u.im + M 1 1 * u.im^2 := by
  dsimp only
  rw [footballHorizontal_cartesian k l ρ w u hk hρ]
  simp [footballCartesianMatrix,Complex.normSq_apply,realDot]
  ring

theorem footballA_positive (k l : ℕ) (ρ : ℝ) (w : ℂ) :
    0 < footballA k l ρ w := by
  unfold footballA
  have h : 0 ≤ (l : ℝ)^2 / ((k : ℝ)^2 * ρ^2) * Complex.normSq w :=
    mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (Complex.normSq_nonneg w)
  linarith

theorem footballB_positive (k l : ℕ) (ρ : ℝ) (w : ℂ) :
    0 < footballB k l ρ w := inv_pos.mpr (footballA_positive k l ρ w)

theorem footballCartesianMatrix_det (k l : ℕ) (ρ : ℝ) (w : ℂ) :
    (footballCartesianMatrix k l ρ w).det = 1 := by
  unfold footballCartesianMatrix
  dsimp only
  rw [Matrix.det_fin_two_of]
  let a := (l : ℝ)^2 / ((k : ℝ)^2 * ρ^2)
  let B := footballB k l ρ w
  change (B+a*(1+B)*w.re^2)*(B+a*(1+B)*w.im^2) -
    (a*(1+B)*w.re*w.im)*(a*(1+B)*w.re*w.im) = 1
  calc
    _ = B^2 + B*(1+B)*(a*Complex.normSq w) := by rw [Complex.normSq_apply]; ring
    _ = B^2 + B*(1+B)*(footballA k l ρ w-1) := by unfold footballA a; ring
    _ = 1 := by
      unfold B footballB
      field_simp [(footballA_positive k l ρ w).ne']
      ring

theorem footballHorizontal_cartesian_pos (k l : ℕ) (ρ : ℝ) (w u : ℂ)
    (hk : 0 < k) (hρ : 0 < ρ) (hu : u ≠ 0) :
    0 < realDot₂
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u))
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u)) := by
  rw [footballHorizontal_cartesian k l ρ w u hk hρ]
  have hB := footballB_positive k l ρ w
  apply add_pos_of_pos_of_nonneg (mul_pos hB (Complex.normSq_pos.mpr hu))
  exact mul_nonneg (mul_nonneg
    (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by linarith))
    (sq_nonneg _)

/-- Evaluate the actual horizontally projected lift on a combination of
the radial velocity and angular velocity at w = r e. -/
theorem footballHorizontal_polar (k l : ℕ) (ρ r : ℝ) (e : Circle) (α β : ℝ)
    (hk : 0 < k) (hρ : 0 < ρ) :
    let w : ℂ := r • (e : ℂ)
    let u : ℂ := α • (e : ℂ) + β • (Complex.I * w)
    realDot₂
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u))
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u)) =
        footballA k l ρ w * α^2 + (r^2 * footballB k l ρ w) * β^2 := by
  dsimp only
  let w : ℂ := r • (e : ℂ)
  let u : ℂ := α • (e : ℂ) + β • (Complex.I * w)
  change realDot₂
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u))
      (footballHorizontal k l ((ρ : ℂ),w) (footballGaugeLift k l ρ w u)) = _
  have he : (e : ℂ).re * (e : ℂ).re + (e : ℂ).im * (e : ℂ).im = 1 := by
    simpa only [Complex.normSq_apply] using Circle.normSq_coe e
  have hr : Complex.normSq w = r^2 := by
    simp [w,Complex.normSq_apply]
    linear_combination r^2 * he
  have hu : Complex.normSq u = α^2 + β^2*r^2 := by
    simp [u,w,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
    linear_combination (α^2+β^2*r^2) * he
  have hdot : realDot w u = r*α := by
    simp [realDot,u,w,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im]
    linear_combination (r*α) * he
  rw [footballHorizontal_cartesian k l ρ w u hk hρ,hu,hdot]
  change footballB k l ρ w * (α^2 + β^2*r^2) +
      (l : ℝ)^2 / ((k : ℝ)^2*ρ^2) * (1+footballB k l ρ w) * (r*α)^2 =
    footballA k l ρ w * α^2 + r^2*footballB k l ρ w*β^2
  have hA := footballA_positive k l ρ w
  unfold footballB
  have ha : (l : ℝ)^2 / ((k : ℝ)^2*ρ^2)*r^2 = footballA k l ρ w-1 := by
    unfold footballA
    rw [hr]
    ring
  calc
    _ = (footballA k l ρ w)⁻¹ * (α^2 + β^2*r^2) +
        (footballA k l ρ w-1)*(1+(footballA k l ρ w)⁻¹)*α^2 := by rw [← ha]; ring
    _ = _ := by field_simp [hA.ne']; ring

theorem footballGauge_A_formula (k l : ℕ) (C : ℝ) (w : ℂ)
    (hk : 0 < k) (h : (l : ℝ) * Complex.normSq w < C) :
    footballA k l (footballGaugeRadius k l C w) w =
      1 + (l : ℝ)^2 / ((k : ℝ) * (C-(l : ℝ) * Complex.normSq w)) * Complex.normSq w := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  unfold footballA footballGaugeRadius
  rw [Real.sq_sqrt (div_nonneg (sub_pos.mpr h).le hkR.le)]
  rw [show (k : ℝ)^2 * ((C-(l : ℝ)*Complex.normSq w) / k) =
      (k : ℝ) * (C-(l : ℝ)*Complex.normSq w) by
    field_simp [hkR.ne']]

#print axioms footballGauge_A_formula
#print axioms footballHorizontal_add_vertical
#print axioms footballCartesianMatrix_eval
#print axioms footballGauge_deriv
#print axioms footballCartesianMatrix_det
#print axioms footballHorizontal_cartesian_pos
#print axioms footballHorizontal_polar
#print axioms footballMoment_fderiv
#print axioms footballVertical_deriv
#print axioms footballVertical_tangent
#print axioms footballHorizontal_tangent
#print axioms footballHorizontal_orthogonal
#print axioms footballHorizontal_sq
#print axioms footballGauge_on_level
#print axioms footballGaugeLift_level_tangent
#print axioms footballHorizontal_cartesian
end CannasHarness.Smooth.Ch24Football
