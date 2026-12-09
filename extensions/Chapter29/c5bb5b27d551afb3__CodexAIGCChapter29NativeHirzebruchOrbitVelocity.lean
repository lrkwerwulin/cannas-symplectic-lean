import CannasHarness.CodexAIGCChapter29NativeHirzebruchLevel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The actual infinitesimal two-torus action on the original
complex four-space, for every real angle generator. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace CannasHarness.Delzant.Ch29Hirzebruch

/-- Actual two-torus exponential curve with angles a and b. -/
def hirzTorusCurve (a b : ℝ) (t : ℝ) : HirzTorus :=
  (Circle.exp (a*t),Circle.exp (b*t))

/-- The four standard dx ∧ dy summands under the same pair
decomposition as the actual level and group action. -/
def hirzComplexPairing (z w : ℂ) : ℝ := z.re*w.im-z.im*w.re

def hirzStandardPairing (z w : HirzAmbient) : ℝ :=
  (hirzComplexPairing (z.1 0) (w.1 0)+hirzComplexPairing (z.1 1) (w.1 1))+
    (hirzComplexPairing (z.2 0) (w.2 0)+hirzComplexPairing (z.2 1) (w.2 1))

/-- The literal velocity of each of the four coordinates. -/
def hirzInfinitesimal (n : ℕ) (a b : ℝ) (z : HirzAmbient) : HirzAmbient :=
  (![((a:ℂ)+(n:ℂ)*(b:ℂ))*Complex.I*z.1 0,(a:ℂ)*Complex.I*z.1 1],
    ![(b:ℂ)*Complex.I*z.2 0,(b:ℂ)*Complex.I*z.2 1])

private theorem hirzAngle_hasDerivAt_zero (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Circle.exp (a*t) : ℂ)) ((a:ℂ)*Complex.I) 0 := by
  have ha := (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul (a:ℂ)
  have h := (ha.mul_const Complex.I).cexp
  simpa only [Circle.coe_exp,Complex.ofReal_mul,Complex.ofRealCLM_apply,
    Complex.ofReal_one,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,
    one_mul,mul_one] using h

/-- Differentiate the actual weighted action along the actual angle
curve, not an independently stipulated Lie-algebra representation. -/
theorem hirzOrbit_hasDerivAt_zero (n : ℕ) (a b : ℝ) (z : HirzAmbient) :
    HasDerivAt (fun t ↦ hirzScale n (hirzTorusCurve a b t) z) (hirzInfinitesimal n a b z) 0 := by
  let A : ℝ → ℂ := fun t ↦ (Circle.exp (a*t):ℂ)
  let B : ℝ → ℂ := fun t ↦ (Circle.exp (b*t):ℂ)
  have hA : HasDerivAt A ((a:ℂ)*Complex.I) 0 := hirzAngle_hasDerivAt_zero a
  have hB : HasDerivAt B ((b:ℂ)*Complex.I) 0 := hirzAngle_hasDerivAt_zero b
  have h₀ (c : ℝ) : (Circle.exp (c*0):ℂ) = 1 := by
    rw [mul_zero,Circle.exp_zero,Circle.coe_one]
  have hAn : A 0 = 1 := h₀ a
  have hBn : B 0 = 1 := h₀ b
  have hBpow : HasDerivAt (fun t ↦ B t ^ n) ((n:ℂ)*((b:ℂ)*Complex.I)) 0 := by
    simpa only [hBn,one_pow,mul_one] using hB.fun_pow n
  have hC : HasDerivAt (fun t ↦ A t * B t ^ n)
      (((a:ℂ)+(n:ℂ)*(b:ℂ))*Complex.I) 0 := by
    have h := hA.mul hBpow
    rw [hAn,hBn,one_pow,one_mul,mul_one] at h
    change HasDerivAt (fun t ↦ A t * B t ^ n) _ 0 at h
    convert h using 1
    first | rfl | ring
  have hU : HasDerivAt (fun t ↦ (hirzScale n (hirzTorusCurve a b t) z).1)
      (hirzInfinitesimal n a b z).1 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · have he : (fun t ↦ (hirzScale n (hirzTorusCurve a b t) z).1 0) =
          fun t ↦ (A t * B t ^ n)*z.1 0 := by
        funext t
        change (((Circle.exp (a*t) * (Circle.exp (b*t))^n : Circle):ℂ)*z.1 0) = _
        rw [Circle.coe_mul,Circle.coe_pow]
      change HasDerivAt (fun t ↦ (hirzScale n (hirzTorusCurve a b t) z).1 0)
        ((((a:ℂ)+(n:ℂ)*(b:ℂ))*Complex.I)*z.1 0) 0
      rw [he]
      exact hC.mul_const _
    · exact hA.mul_const _
  have hV : HasDerivAt (fun t ↦ (hirzScale n (hirzTorusCurve a b t) z).2)
      (hirzInfinitesimal n a b z).2 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hB.mul_const _
    · exact hB.mul_const _
  exact hU.prodMk hV

/-- Actual orbit derivative on the unchanged carrier. -/
theorem hirzOrbit_deriv_zero (n : ℕ) (a b : ℝ) (z : HirzAmbient) :
    deriv (fun t ↦ hirzScale n (hirzTorusCurve a b t) z) 0 = hirzInfinitesimal n a b z :=
  (hirzOrbit_hasDerivAt_zero n a b z).deriv

end CannasHarness.Delzant.Ch29Hirzebruch
