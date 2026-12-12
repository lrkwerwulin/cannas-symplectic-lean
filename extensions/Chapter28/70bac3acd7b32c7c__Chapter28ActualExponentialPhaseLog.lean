import CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
import CannasHarness.Chapter28ActualBookPolarDerivative
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28RelativeCornerPhaseAngleDerivative
open CannasHarness.Chapter28ActualBookPolarDerivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualPeriodPhase (f : E→ℝ) (x : E) : Circle := Circle.exp (2*Real.pi*f x)

theorem actualPeriodPhase_complex_smooth (D : Set E) (f : E→ℝ)
    (hf : ContDiffOn ℝ ∞ f D) :
    ContDiffOn ℝ ∞ (fun x=>(actualPeriodPhase f x:ℂ)) D := by
  have hs : ContDiff ℝ ∞ bookPolarAngularFactor := by
    have h : ContDiff ℝ ∞ (fun t : ℝ↦((2*Real.pi*t:ℝ):ℂ)*Complex.I) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
    have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
    have he : ContDiff ℝ ∞ Complex.exp := hexp.restrict_scalars ℝ
    change ContDiff ℝ ∞ (fun t : ℝ↦(Circle.exp (2*Real.pi*t):ℂ))
    simp only [Circle.coe_exp]
    exact he.comp h
  exact hs.comp_contDiffOn hf

/-- Branch-free inverse differential of the literal period-one
exponential at every point of its actual relative domain. -/
theorem actualPeriodPhase_logWithin_eq (D : Set E) (f : E→ℝ) (x : E)
    (hD : UniqueDiffWithinAt ℝ D x) (hf : DifferentiableWithinAt ℝ f D x) :
    actualNativePhaseLogWithin D (actualPeriodPhase f) x=fderivWithin ℝ f D x := by
  let z : ℂ := (actualPeriodPhase f x:ℂ)
  let B := fderivWithin ℝ f D x
  have h0 : HasDerivAt bookPolarAngularFactor ((((2*Real.pi:ℝ):ℂ)*Complex.I)*z) (f x) :=
    bookPolarAngularFactor_hasDerivAt (f x)
  have h := h0.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt
  apply ContinuousLinearMap.ext
  intro v
  rw [actualNativePhaseLogWithin,actualPeriodOneAngleDifferential_apply]
  change (z⁻¹*(fderivWithin ℝ (bookPolarAngularFactor ∘ f) D x v)).im/(2*Real.pi)=B v
  rw [h.fderivWithin hD]
  change (z⁻¹*((B v:ℝ) • ((((2*Real.pi:ℝ):ℂ)*Complex.I)*z))).im/(2*Real.pi)=B v
  rw [Complex.real_smul]
  have hz : z≠0 := Circle.coe_ne_zero _
  have hAlg : z⁻¹ * ((B v:ℂ) * ((((2*Real.pi:ℝ):ℂ)*Complex.I)*z)) =
      ((B v:ℂ)*((2*Real.pi:ℝ):ℂ))*Complex.I := by
    calc
      _ = ((((B v:ℂ)*((2*Real.pi:ℝ):ℂ))*Complex.I)) * (z⁻¹*z) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hz,mul_one]
  rw [hAlg]
  simp only [Complex.mul_I_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_div_cancel_right₀ (B v) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
end CannasHarness.Chapter28ActualExponentialPhaseLog
