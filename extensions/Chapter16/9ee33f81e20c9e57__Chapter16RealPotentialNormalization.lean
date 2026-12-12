import CannasHarness.Chapter16NativeDolbeaultFiniteSpace
import CannasHarness.Chapter16ConstantLevi

/-! Actual real potential recovery from a genuine complex bar-primitive,
including the exact historical1/4 normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16RealPotentialNormalization
open Ch16MixedDbarDerivatives Ch16DolbeaultElimination Ch16NativeDbarProjection
open Ch16NativeDbarDictionary Ch16NativeDolbeaultFiniteSpace Ch16ConstantLevi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem standardJ_square (v : E) : standardJ (standardJ v) = -v := by
  simp only [standardJ_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

def realPart (f : E → ℂ) (x : E) : ℝ := (f x).re

def imaginaryPart (f : E → ℂ) (x : E) : ℝ := (f x).im

def potentialScalar (f : E → ℂ) (x : E) : ℝ := 4 * imaginaryPart f x

/-- The REAL identity follows from the actual complex covector equality;
it is not supplied as a formal normalization premise. -/
theorem real_covector_identity (l : E → RealDual E) (f : E → ℂ) (x : E)
    (hf : DifferentiableAt ℝ f x)
    (hBar : scalarBarCovector f x = barCovectorOperator standardJ (l x)) :
    l x = fderiv ℝ (realPart f) x - (fderiv ℝ (imaginaryPart f) x).comp standardJ := by
  have hR : fderiv ℝ (realPart f) x = Complex.reCLM.comp (fderiv ℝ f x) :=
    (Complex.reCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  have hI : fderiv ℝ (imaginaryPart f) x = Complex.imCLM.comp (fderiv ℝ f x) :=
    (Complex.imCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  ext v
  have hb : barCovectorOperator standardJ (l x) v =
      (1/2 : ℂ) * ((l x v : ℂ) + Complex.I * (l x (Complex.I • v) : ℂ)) :=
    barOne_pair standardJ l x v
  have h := DFunLike.congr_fun hBar v
  rw [scalarBarCovector_pair] at h
  unfold dbarAlong at h
  rw [barEvaluation_apply,hb] at h
  have hre := congrArg Complex.re h
  norm_num [Complex.mul_re,Complex.mul_im] at hre
  rw [hR,hI]
  change l x v = (fderiv ℝ f x v).re - (fderiv ℝ f x (Complex.I • v)).im
  linarith

/-- Native exterior derivative of the original real primitive is the
native historical potential of rho=4 Im f. All first/second derivatives,
reality and exact1/4 cancellation are derived on the true open domain. -/
theorem real_primitive_potential (l : E → RealDual E) (f : E → ℂ) {U : Set E}
    (hU : IsOpen U) (hl : ContDiffOn ℝ ∞ l U) (hf : ContDiffOn ℝ ∞ f U)
    (hBar : ∀ x ∈ U, scalarBarCovector f x = barCovectorOperator standardJ (l x))
    (x : E) (hx : x ∈ U) :
    extDeriv (realOne l) x = potentialForm (constantJ standardJ standardJ_square) (potentialScalar f) x := by
  have hR : ContDiffOn ℝ ∞ (realPart f) U := Complex.reCLM.contDiff.comp_contDiffOn hf
  have hI : ContDiffOn ℝ ∞ (imaginaryPart f) U := Complex.imCLM.contDiff.comp_contDiffOn hf
  have hRD := (hR.fderiv_of_isOpen hU (show ∞+1 ≤ (∞ : ℕ∞ω) by simp))
  have hID := (hI.fderiv_of_isOpen hU (show ∞+1 ≤ (∞ : ℕ∞ω) by simp))
  have hdR := (hRD.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdI := (hID.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  let Q : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip standardJ
  have hNear : l =ᶠ[𝓝 x] (fun y => fderiv ℝ (realPart f) y - Q (fderiv ℝ (imaginaryPart f) y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact real_covector_identity l f y (smoothOn_diffAt f hU hf y hy) (hBar y hy)
  have hDL : fderiv ℝ l x = fderiv ℝ (fderiv ℝ (realPart f)) x -
      Q.comp (fderiv ℝ (fderiv ℝ (imaginaryPart f)) x) := by
    exact hNear.fderiv_eq.trans
      ((hdR.hasFDerivAt.sub (Q.hasFDerivAt.comp x hdI.hasFDerivAt)).fderiv)
  have hRho : ContDiffOn ℝ ∞ (potentialScalar f) U := hI.const_smul (4 : ℝ)
  have hNearRho : fderiv ℝ (potentialScalar f) =ᶠ[𝓝 x]
      (fun y => (4 : ℝ) • fderiv ℝ (imaginaryPart f) y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (((hI.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.const_smul (4 : ℝ)).fderiv
  have hHessRho : fderiv ℝ (fderiv ℝ (potentialScalar f)) x =
      (4 : ℝ) • fderiv ℝ (fderiv ℝ (imaginaryPart f)) x :=
    hNearRho.fderiv_eq.trans (hdI.hasFDerivAt.const_smul (4 : ℝ)).fderiv
  have hSym := (hR.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  ext vs
  let v := vs 0
  let w := vs 1
  have hvs : vs = ![v,w] := by funext i; fin_cases i <;> rfl
  rw [hvs]
  change extDeriv (realOne l) x ![v,w] =
    Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) (potentialScalar f)) x v w
  rw [realOne_extDeriv_pair l x ((hl.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)),
    potential_pair standardJ standardJ_square _ x (hRho.contDiffAt (hU.mem_nhds hx)),hDL,hHessRho]
  change (fderiv ℝ (fderiv ℝ (realPart f)) x v w -
      fderiv ℝ (fderiv ℝ (imaginaryPart f)) x v (standardJ w)) -
    (fderiv ℝ (fderiv ℝ (realPart f)) x w v -
      fderiv ℝ (fderiv ℝ (imaginaryPart f)) x w (standardJ v)) =
    (1/4 : ℝ) * (-(4 * fderiv ℝ (fderiv ℝ (imaginaryPart f)) x v (standardJ w)) +
      4 * fderiv ℝ (fderiv ℝ (imaginaryPart f)) x w (standardJ v))
  rw [hSym v w]
  ring

#print axioms real_covector_identity
#print axioms real_primitive_potential
end CannasHarness.Smooth.Ch16RealPotentialNormalization
