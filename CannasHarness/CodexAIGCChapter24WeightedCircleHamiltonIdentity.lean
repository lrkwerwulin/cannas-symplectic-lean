import CannasHarness.CodexAIGCChapter24WeightedCircleRegularValue
import CannasHarness.CodexAIGCChapter18HamiltonGradient
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Cannas da Silva (January 2006), §24.5, printed p.150, PDF p.158:b005.
The scalar Hamiltonian differential identity in the stated sign convention. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch24WeightedCircle

theorem moment_fderiv (k : ℕ) (z v : ℂ × ℂ) :
    fderiv ℝ (moment k) z v =
      -((k : ℝ) * (z.1.re * v.1.re + z.1.im * v.1.im) +
        (z.2.re * v.2.re + z.2.im * v.2.im)) := by
  let r1 := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let i1 := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let r2 := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let i2 := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hr1 := r1.hasFDerivAt (x := z)
  have hi1 := i1.hasFDerivAt (x := z)
  have hr2 := r2.hasFDerivAt (x := z)
  have hi2 := i2.hasFDerivAt (x := z)
  have h := (((hr1.mul hr1).add (hi1.mul hi1)).const_mul (k : ℝ)).add
    ((hr2.mul hr2).add (hi2.mul hi2))
  have hp := h.const_mul (-(1 / 2 : ℝ))
  have he : moment k =
      fun p => -(1 / 2 : ℝ) * ((k : ℝ) * (r1 p * r1 p + i1 p * i1 p) +
        (r2 p * r2 p + i2 p * i2 p)) := by
    funext p
    simp only [moment, Complex.normSq_apply, r1, r2, i1, i2,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  calc
    fderiv ℝ (moment k) z v =
        fderiv ℝ (fun p => -(1 / 2 : ℝ) * ((k : ℝ) *
          (r1 p * r1 p + i1 p * i1 p) + (r2 p * r2 p + i2 p * i2 p))) z v :=
      congrArg (fun f => fderiv ℝ f z v) he
    _ = _ := by
      have hd := congrArg (fun L : (ℂ × ℂ) →L[ℝ] ℝ => L v) hp.fderiv
      refine hd.trans ?_
      simp only [add_apply, smul_apply, smul_eq_mul,
        r1, r2, i1, i2, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply]
      ring

/-- Actual velocity of the original weighted circle action, in the angle parameter. -/
theorem weighted_generator (k : ℕ) (z : ℂ × ℂ) :
    deriv (fun t : ℝ => (action k).smul (Circle.exp t) z) 0 =
      ((k : ℂ) * Complex.I * z.1, Complex.I * z.2) := by
  have ha := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
  have hb : HasDerivAt (fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) Complex.I 0 := by
    simpa only [Circle.coe_exp, Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul] using ha
  have h1 := (hb.pow k).mul_const z.1
  have h2 := hb.mul_const z.2
  change deriv (fun t : ℝ => (((Circle.exp t : Circle) : ℂ)^k * z.1,
    ((Circle.exp t : Circle) : ℂ) * z.2)) 0 = _
  simpa only [Pi.pow_apply, Circle.exp_zero, Circle.coe_one, one_pow, mul_one, one_mul]
    using (h1.prodMk h2).deriv

/-- Real and imaginary Darboux coordinate blocks for the native standard form. -/
def phaseCoordinates (z : ℂ × ℂ) : Ch18Gradient.Phase 2 :=
  (WithLp.toLp 2 ![z.1.re,z.2.re], WithLp.toLp 2 ![z.1.im,z.2.im])

/-- The differential of the printed moment equals contraction of the
standard real form against the actual orbit velocity, with no sign change. -/
theorem weighted_moment_hamiltonian_identity (k : ℕ) (z v : ℂ × ℂ) :
    mfderiv 𝓘(ℝ,ℂ × ℂ) 𝓘(ℝ,ℝ) (moment k) z v =
      Form.eval₂ (Ch18Gradient.canonicalEuclideanForm 2) (phaseCoordinates z)
        (phaseCoordinates (deriv (fun t : ℝ => (action k).smul (Circle.exp t) z) 0))
        (phaseCoordinates v) := by
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (moment k) z : (ℂ × ℂ) →L[ℝ] ℝ) v = _
  rw [moment_fderiv, weighted_generator,
    Ch18Gradient.canonicalEuclideanForm_eval]
  simp [phaseCoordinates, standardFormValue, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  ring

#print axioms moment_fderiv
#print axioms weighted_generator
#print axioms weighted_moment_hamiltonian_identity
end CannasHarness.Smooth.Ch24WeightedCircle
