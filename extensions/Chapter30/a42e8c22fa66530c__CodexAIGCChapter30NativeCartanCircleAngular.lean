import CannasHarness.CodexAIGCChapter29NativeHirzebruchCircleDifferential

/-! Homework 23(2b), p206:b001. Actual radian orbit velocity and
angular one-form for the genuine multiplication circle. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Topology
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open CannasHarness.Smooth
open CannasHarness.Delzant.Ch29Hirzebruch (hirzCircleAngleD hirzCircleCoeD_angle hirzCircleCoe_contMDiff)

namespace CannasHarness.Smooth.Ch30CartanCircle

abbrev CircleModel := EuclideanSpace ℝ (Fin 1)
abbrev CircleForm (k : ℕ) := Form CircleModel Circle k
local notation "I𝕊" => 𝓡 1
local notation "Iℂ" => 𝓘(ℝ,ℂ)
local notation "Iℝ" => 𝓘(ℝ,ℝ)

def circleLeft (g : Circle) (p : Circle) : Circle := g*p

theorem circleLeft_contMDiff (g : Circle) : ContMDiff I𝕊 I𝕊 ∞ (circleLeft g) := by
  exact (contMDiff_const.mul contMDiff_id : ContMDiff I𝕊 I𝕊 ∞ (fun p : Circle ↦ g*p))

def circleComplexInclusion (g : Circle) : ℂ := g

def circleInclusionD (p : Circle) : CircleModel →L[ℝ] ℂ :=
  mfderiv I𝕊 Iℂ circleComplexInclusion p

private def cartanRotCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ c

private theorem cartanRotCLM_apply (c z : ℂ) : cartanRotCLM c z = c*z := rfl

theorem circleInclusionD_left (g p : Circle) (v : CircleModel) :
    circleInclusionD (g*p) (mfderiv I𝕊 I𝕊 (circleLeft g) p v) =
      (g:ℂ)*circleInclusionD p v := by
  let c := circleComplexInclusion
  let L := cartanRotCLM (g:ℂ)
  have hc : ContMDiff I𝕊 Iℂ ∞ c := hirzCircleCoe_contMDiff
  have h₁ := mfderiv_comp p ((hc (circleLeft g p)).mdifferentiableAt (by simp))
    ((circleLeft_contMDiff g p).mdifferentiableAt (by simp))
  have hL : ContMDiff Iℂ Iℂ ∞ L := L.contDiff.contMDiff
  have h₂ := mfderiv_comp p ((hL (c p)).mdifferentiableAt (by simp))
    ((hc p).mdifferentiableAt (by simp))
  have h₀ : c ∘ circleLeft g = L ∘ c :=
    funext (fun p ↦ Circle.coe_mul g p)
  change mfderiv I𝕊 Iℂ (c ∘ circleLeft g) p =
    (circleInclusionD (g*p)).comp (mfderiv I𝕊 I𝕊 (circleLeft g) p) at h₁
  have hLd : mfderiv Iℂ Iℂ L (c p) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  rw [h₀,h₂,hLd] at h₁
  exact (congrArg (fun T : CircleModel →L[ℝ] ℂ ↦ T v) h₁).symm

/-- Infinitesimal generator of the actual multiplication action,
using the radian parameter of the checked Mathlib Circle.exp. -/
def cartanCircleGenerator (p : Circle) : CircleModel :=
  mfderiv Iℝ I𝕊 (fun t : ℝ ↦ Circle.exp t * p) 0 (1:ℝ)

theorem cartanCircleGenerator_left (p : Circle) :
    cartanCircleGenerator p = mfderiv I𝕊 I𝕊 (circleLeft p) 1 (hirzCircleAngleD 1) := by
  have he : (fun t : ℝ ↦ Circle.exp t*p) = circleLeft p ∘ Circle.exp :=
    funext (fun t ↦ mul_comm _ _)
  unfold cartanCircleGenerator
  rw [he]
  have H := mfderiv_comp_of_eq
    ((circleLeft_contMDiff p 1).mdifferentiableAt (by simp))
    (((contMDiff_circleExp (m := ∞)) 0).mdifferentiableAt (by simp))
    Circle.exp_zero
  have h := congrArg (fun L : ℝ →L[ℝ] CircleModel ↦ L 1) H
  change mfderiv Iℝ I𝕊 (circleLeft p ∘ Circle.exp) 0 (1:ℝ) =
    (mfderiv I𝕊 I𝕊 (circleLeft p) (Circle.exp 0) : CircleModel →L[ℝ] CircleModel)
      (hirzCircleAngleD 1) at h
  rw [Circle.exp_zero] at h
  exact h

theorem cartanCircleGenerator_ambient (p : Circle) :
    circleInclusionD p (cartanCircleGenerator p) = (p:ℂ)*Complex.I := by
  rw [cartanCircleGenerator_left]
  have h := circleInclusionD_left p 1 (hirzCircleAngleD 1)
  rw [mul_one] at h
  exact h.trans (congrArg (fun z : ℂ ↦ (p:ℂ)*z) hirzCircleCoeD_angle)

/-- The standard angular covector (unscaled radian form). -/
def cartanCircleThetaLine (p : Circle) : CircleModel →L[ℝ] ℝ :=
  Complex.imCLM.comp ((cartanRotCLM (conj (p:ℂ))).comp (circleInclusionD p))

def cartanCircleTheta : CircleForm 1 := fun p ↦
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I𝕊 p) ℝ (0 : Fin 1)
    (cartanCircleThetaLine p)

theorem cartanCircleTheta_eval (p : Circle) (v : CircleModel) :
    Form.eval₁ cartanCircleTheta p v = (conj (p:ℂ) * circleInclusionD p v).im := rfl

theorem cartanCircleTheta_generator (p : Circle) :
    Form.eval₁ cartanCircleTheta p (cartanCircleGenerator p) = 1 := by
  have h : conj (p:ℂ)*(p:ℂ) = 1 := by
    rw [mul_comm,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  rw [cartanCircleTheta_eval,cartanCircleGenerator_ambient,← mul_assoc,h,one_mul,Complex.I_im]

/-- Genuine invariance under every left multiplication. -/
theorem cartanCircleTheta_invariant (g : Circle) :
    Form.pullback (E := CircleModel) (circleLeft g) cartanCircleTheta = cartanCircleTheta := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv]
  let u : CircleModel := v 0
  change Form.eval₁ cartanCircleTheta (g*p) (mfderiv I𝕊 I𝕊 (circleLeft g) p u) =
    Form.eval₁ cartanCircleTheta p u
  rw [cartanCircleTheta_eval,cartanCircleTheta_eval,circleInclusionD_left,Circle.coe_mul,map_mul]
  have h : conj (g:ℂ)*(g:ℂ) = 1 := by
    rw [mul_comm,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one]
  exact congrArg Complex.im (calc
    conj (g:ℂ)*conj (p:ℂ)*((g:ℂ)*circleInclusionD p u) =
        (conj (g:ℂ)*(g:ℂ))*(conj (p:ℂ)*circleInclusionD p u) := by ring
    _ = _ := by rw [h,one_mul])

theorem cartanCircleGenerator_ne_zero (p : Circle) : cartanCircleGenerator p ≠ 0 := by
  intro e
  have h : cartanCircleThetaLine p (cartanCircleGenerator p) = 1 :=
    cartanCircleTheta_generator p
  rw [e,map_zero] at h
  exact zero_ne_one h

/-- The actual angular field spans each real tangent space. -/
theorem cartanCircleGenerator_spans (p : Circle) (v : CircleModel) :
    v = (cartanCircleThetaLine p v) • cartanCircleGenerator p := by
  let X := cartanCircleGenerator p
  have hX : X 0 ≠ 0 := by
    intro h
    apply cartanCircleGenerator_ne_zero p
    ext j
    have e : j = (0 : Fin 1) := Subsingleton.elim _ _
    rw [e]
    exact h
  let a := v 0 / X 0
  have h : v = a • X := by
    ext j
    have e : j = (0 : Fin 1) := Subsingleton.elim _ _
    rw [e]
    change v 0 = a*X 0
    exact (div_mul_cancel₀ _ hX).symm
  have hA : cartanCircleThetaLine p v = a := by
    rw [h,map_smul]
    have he : cartanCircleThetaLine p X = 1 := cartanCircleTheta_generator p
    rw [he,smul_eq_mul,mul_one]
  exact h.trans (congrArg (fun t : ℝ ↦ t • X) hA.symm)

end CannasHarness.Smooth.Ch30CartanCircle
