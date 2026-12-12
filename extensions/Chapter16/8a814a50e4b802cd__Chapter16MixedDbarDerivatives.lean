import CannasHarness.Chapter16UniformLocalDbarSolver
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Actual real-Frechet Wirtinger operators in arbitrary complex normed
spaces commute on genuinely C-infinity functions. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch16MixedDbarDerivatives
open Ch16CauchyKernel Ch16CauchyParameterDerivatives
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def barEvaluation (v : E) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1/2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℂ v) +
    Complex.I • (ContinuousLinearMap.apply ℝ ℂ (Complex.I • v)))

def dbarAlong (f : E → ℂ) (v : E) (x : E) : ℂ := barEvaluation v (fderiv ℝ f x)

theorem barEvaluation_apply (v : E) (D : E →L[ℝ] ℂ) :
    barEvaluation v D = (1/2 : ℂ) * (D v + Complex.I * D (Complex.I • v)) := by
  change ((1/2 : ℝ) : ℂ) * (D v + Complex.I * D (Complex.I • v)) = _
  norm_num

theorem dbarAlong_smooth (f : E → ℂ) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (v : E) : ContDiffOn ℝ ∞ (dbarAlong f v) U :=
  (barEvaluation v).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU (by simp))

/-- Actual mixed second bar-partial expanded from the true Hessian. -/
theorem dbarAlong_twice (f : E → ℂ) (v w x : E) (hf : ContDiffAt ℝ ∞ f x) :
    dbarAlong (dbarAlong f v) w x = (1/4 : ℂ) *
      (fderiv ℝ (fderiv ℝ f) x w v +
        Complex.I * fderiv ℝ (fderiv ℝ f) x w (Complex.I • v) +
        Complex.I * fderiv ℝ (fderiv ℝ f) x (Complex.I • w) v -
        fderiv ℝ (fderiv ℝ f) x (Complex.I • w) (Complex.I • v)) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (show ∞ + 1 ≤ (∞ : ℕ∞ω) by simp)).differentiableAt (by simp)
  have hh := (barEvaluation v).hasFDerivAt.comp x hfd.hasFDerivAt
  have hD : fderiv ℝ (dbarAlong f v) x =
      (barEvaluation v).comp (fderiv ℝ (fderiv ℝ f) x) := hh.fderiv
  change barEvaluation w (fderiv ℝ (dbarAlong f v) x) = _
  rw [hD,barEvaluation_apply]
  simp only [ContinuousLinearMap.comp_apply,barEvaluation_apply]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Native Schwarz symmetry proves actual mixed bar-partial
commutation; no closedness or commutation witness is assumed. -/
theorem dbarAlong_comm (f : E → ℂ) (v w x : E) (hf : ContDiffAt ℝ ∞ f x) :
    dbarAlong (dbarAlong f v) w x = dbarAlong (dbarAlong f w) v x := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hs := hf.isSymmSndFDerivAt h2
  rw [dbarAlong_twice f v w x hf,dbarAlong_twice f w v x hf]
  rw [hs w v,hs w (Complex.I • v),hs (Complex.I • w) v,
    hs (Complex.I • w) (Complex.I • v)]
  ring

theorem dbarAlong_add (f g : E → ℂ) (v x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dbarAlong (fun y => f y + g y) v x = dbarAlong f v x + dbarAlong g v x := by
  have hD : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  unfold dbarAlong
  rw [hD,map_add]

theorem dbarAlong_sub (f g : E → ℂ) (v x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dbarAlong (fun y => f y - g y) v x = dbarAlong f v x - dbarAlong g v x := by
  have hD : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  unfold dbarAlong
  rw [hD,map_sub]

theorem dbarAlong_of_eventuallyEq (f g : E → ℂ) (v x : E) (h : f =ᶠ[𝓝 x] g) :
    dbarAlong f v x = dbarAlong g v x := by
  unfold dbarAlong
  rw [h.fderiv_eq]

theorem dbarAlong_parameter {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (a : P → ℂ → ℂ) (v p : P) (z : ℂ) :
    dbarAlong (Function.uncurry a) (v,0) (p,z) = parameterDbar a v p z := by
  unfold dbarAlong parameterDbar
  rw [barEvaluation_apply,parameterDbarOperator_apply]
  simp only [Prod.smul_mk,smul_zero]

/-- The spatial coordinate operator is the ordinary actual scalar
Wirtinger derivative of the true fixed-parameter slice. -/
theorem dbarAlong_spatial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (a : P → ℂ → ℂ) (p : P) (z : ℂ)
    (ha : DifferentiableAt ℝ (Function.uncurry a) (p,z)) :
    dbarAlong (Function.uncurry a) (0,1) (p,z) = dbarScalar (a p) z := by
  have hι : HasFDerivAt (fun w : ℂ => (p,w))
      ((0 : ℂ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℂ)) z :=
    (hasFDerivAt_const (𝕜 := ℝ) p z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hh := ha.hasFDerivAt.comp z hι
  have hD : fderiv ℝ (a p) z = (fderiv ℝ (Function.uncurry a) (p,z)).comp
      ((0 : ℂ →L[ℝ] P).prod (ContinuousLinearMap.id ℝ ℂ)) := hh.fderiv
  unfold dbarAlong dbarScalar
  rw [barEvaluation_apply,dbarDerivative_apply,hD]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    zero_apply,ContinuousLinearMap.id_apply,
    Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]

#print axioms dbarAlong_smooth
#print axioms dbarAlong_twice
#print axioms dbarAlong_comm
#print axioms dbarAlong_parameter
#print axioms dbarAlong_spatial
end CannasHarness.Smooth.Ch16MixedDbarDerivatives
