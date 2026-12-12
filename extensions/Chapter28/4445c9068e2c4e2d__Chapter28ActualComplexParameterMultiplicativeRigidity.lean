import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped Topology
namespace CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity

/-- For a literal real one-parameter complex multiplicative curve,
the initial derivative determines the actual derivative at every time
via the genuine multiplication law, even without given regularity away
from zero. -/
theorem actual_complex_parameter_deriv_of_zero
    (f : ℝ→ℂ) (hMul : ∀ t s : ℝ,f (t+s)=f t*f s) (v : ℂ)
    (h0 : HasDerivAt f v 0) (t : ℝ) : HasDerivAt f (f t*v) t := by
  let a : ℝ→ℝ := fun s↦s-t
  have ha : HasDerivAt a 1 t := (hasDerivAt_id t).sub_const t
  have ha0 : (0:ℝ)=a t := by simp [a]
  have hf := h0.scomp_of_eq t ha ha0
  have h : HasDerivAt (fun s : ℝ↦f t*f (s-t)) (f t*v) t := by
    simpa only [Function.comp_def,one_smul,a] using hf.const_mul (f t)
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall fun s↦(congrArg f (show s=t+(s-t) by ring)).trans (hMul t (s-t))

/-- Equality of initial derivatives gives equality of the true
complex curves; the actual quotient derivative vanishes on the whole
line. No classification of complex characters or supplied ODE
uniqueness on the target group is used. -/
theorem actual_complex_parameter_eq_of_initial_derivative
    (f g : ℝ→ℂ)
    (hF : ∀ t s : ℝ,f (t+s)=f t*f s) (hG : ∀ t s : ℝ,g (t+s)=g t*g s)
    (hf0 : f 0=1) (hg0 : g 0=1) (hg : ∀ t : ℝ,g t≠0)
    (v : ℂ) (hf : HasDerivAt f v 0) (hgi : HasDerivAt g v 0) :
    f=g := by
  let z : ℝ→ℂ := fun t↦f t/g t
  have hZ (t : ℝ) : HasDerivAt z 0 t := by
    have htF := actual_complex_parameter_deriv_of_zero f hF v hf t
    have htG := actual_complex_parameter_deriv_of_zero g hG v hgi t
    have h := htF.fun_div htG (hg t)
    have hz : (f t*v*g t-f t*(g t*v))/g t^2=0 := by
      rw [show f t*v*g t-f t*(g t*v)=0 by ring,zero_div]
    exact hz ▸ h
  have hConst (t : ℝ) : z t=z 0 :=
    is_const_of_deriv_eq_zero (fun t↦(hZ t).differentiableAt) (fun t↦(hZ t).deriv) t 0
  funext t
  have he : f t/g t=1 := (hConst t).trans (by simp [z,hf0,hg0])
  exact (div_eq_one_iff_eq (hg t)).mp he

end CannasHarness.Chapter28ActualComplexParameterMultiplicativeRigidity
