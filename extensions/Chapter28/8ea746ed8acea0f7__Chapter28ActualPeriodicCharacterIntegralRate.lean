import CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate
open CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity

/-- At identity the actual complex derivative of a circle
curve is purely imaginary, by differentiating its literal
unit norm, not by presupposing an angular coordinate lift. -/
theorem actualCircleParameter_initial_derivative_imag
    (f : ℝ→Circle) (h0 : f 0=1) (a : ℂ)
    (hd : HasDerivAt (fun t : ℝ↦(f t:ℂ)) a 0) :
    a=(a.im:ℂ)*Complex.I := by
  have hre : HasDerivAt (fun t : ℝ↦(f t:ℂ).re) a.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have him : HasDerivAt (fun t : ℝ↦(f t:ℂ).im) a.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have h := (hre.mul hre).add (him.mul him)
  have hF : (fun t : ℝ↦(f t:ℂ).re*(f t:ℂ).re+(f t:ℂ).im*(f t:ℂ).im)=fun _ : ℝ↦(1:ℝ) :=
    funext (fun t↦(Complex.normSq_apply (f t:ℂ)).symm.trans (Circle.normSq_coe (f t)))
  change HasDerivAt
    (fun t : ℝ↦(f t:ℂ).re*(f t:ℂ).re+(f t:ℂ).im*(f t:ℂ).im) _ 0 at h
  rw [hF] at h
  have hre' := h.unique (hasDerivAt_const 0 (1:ℝ))
  have hzero : a.re=0 := by
    simp only [h0,Circle.coe_one,Complex.one_re,Complex.one_im,mul_zero,zero_mul,mul_one,one_mul,
      add_zero] at hre'
    linarith
  apply Complex.ext
  · simpa [Complex.mul_re] using hzero
  · simp [Complex.mul_im]

/-- An actual period-one multiplicative circle parameter has an
exact integer rate. Both the entire genuine curve and its true
initial complex derivative are proved, not assumed by name. -/
theorem actualPeriodicCircleParameter_integer_rate
    (f : ℝ→Circle) (h0 : f 0=1) (h1 : f 1=1)
    (hMul : ∀ t s : ℝ,f (t+s)=f t*f s) (a : ℂ)
    (hd : HasDerivAt (fun t : ℝ↦(f t:ℂ)) a 0) :
    ∃ k : ℤ, a=(((2*Real.pi*(k:ℝ):ℝ):ℂ)*Complex.I) ∧
      ∀ t : ℝ,f t=Circle.exp (2*Real.pi*(k:ℝ)*t) := by
  let r := a.im
  let g : ℝ→Circle := fun t↦Circle.exp (r*t)
  have ha : a=(r:ℂ)*Complex.I := actualCircleParameter_initial_derivative_imag f h0 a hd
  have hdg : HasDerivAt (fun t : ℝ↦(g t:ℂ)) a 0 := by
    rw [ha]
    have h := ((((hasDerivAt_id (0:ℝ)).const_mul r).ofReal_comp).mul_const Complex.I).cexp
    simpa [g,Circle.coe_exp] using h
  have hgMul (t s : ℝ) : g (t+s)=g t*g s := by
    change Circle.exp (r*(t+s))=Circle.exp (r*t)*Circle.exp (r*s)
    rw [mul_add,Circle.exp_add]
  have hfg := actual_complex_parameter_eq_of_initial_derivative
    (fun t : ℝ↦(f t:ℂ)) (fun t : ℝ↦(g t:ℂ))
    (fun t s↦by rw [hMul]; rfl)
    (fun t s↦by rw [hgMul]; rfl)
    (by rw [h0]; rfl) (by simp [g])
    (fun t↦Circle.coe_ne_zero (g t)) a hd hdg
  have hFull (t : ℝ) : f t=g t := Subtype.ext (congrFun hfg t)
  have hg1 : Circle.exp r=1 := by
    have h := (hFull 1).symm.trans h1
    simpa [g] using h
  obtain ⟨k,hk⟩ := Circle.exp_eq_one.mp hg1
  have hr : r=2*Real.pi*(k:ℝ) := hk.trans (mul_comm _ _)
  exact ⟨k,ha.trans (congrArg (fun r : ℝ↦(r:ℂ)*Complex.I) hr),
    fun t↦(hFull t).trans (congrArg (fun r : ℝ↦Circle.exp (r*t)) hr)⟩

end CannasHarness.Chapter28ActualPeriodicCharacterIntegralRate
