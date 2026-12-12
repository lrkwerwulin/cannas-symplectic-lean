import CannasHarness.Chapter16NativeDbarDictionary
import CannasHarness.Chapter16ConstantLevi

/-! Actual partial-z partial-bar-z derivatives of a real potential and
its exact native real Levi form; no Hessian dictionary is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16ComplexHessianLevi
open Ch16MixedDbarDerivatives Ch16NativeDbarDictionary Ch16ConstantLevi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def holEvaluation (v : E) : (E →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1/2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℂ v) -
    Complex.I • (ContinuousLinearMap.apply ℝ ℂ (Complex.I • v)))

def dzAlong (f : E → ℂ) (v : E) (x : E) : ℂ := holEvaluation v (fderiv ℝ f x)

theorem holEvaluation_apply (v : E) (D : E →L[ℝ] ℂ) :
    holEvaluation v D = (1/2 : ℂ) * (D v - Complex.I * D (Complex.I • v)) := by
  change ((1/2 : ℝ) : ℂ) * (D v - Complex.I * D (Complex.I • v)) = _
  norm_num

/-- Genuine ordered mixed Wirtinger derivative, not a defined real-Hessian surrogate. -/
def complexLevi (rho : E → ℝ) (x u v : E) : ℂ :=
  dzAlong (dbarAlong (fun y => (rho y : ℂ)) v) u x

/-- The actual second Frechet derivative of the real-to-complex lift. -/
theorem ofReal_hessian (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => (rho y : ℂ))) x u v =
      (fderiv ℝ (fderiv ℝ rho) x u v : ℂ) := by
  let T : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℂ) :=
    (ContinuousLinearMap.compL ℝ E ℝ ℂ) Complex.ofRealCLM
  have hNear : fderiv ℝ (fun y => (rho y : ℂ)) =ᶠ[𝓝 x]
      (fun y => T (fderiv ℝ rho y)) := by
    have h1 : ContDiffAt ℝ 1 rho x := hrho.of_le (by simp)
    filter_upwards [h1.eventually (by norm_num)] with y hy
    exact (Complex.ofRealCLM.hasFDerivAt.comp y
      (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hd := (hrho.fderiv_right (show ∞+1 ≤ (∞ : ℕ∞ω) by simp)).differentiableAt (by simp)
  have hD := hNear.fderiv_eq.trans (T.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun H : E →L[ℝ] E →L[ℝ] ℂ => H u v) hD

/-- Exact printed mixed complex Hessian in the genuine real Hessian, with
all four terms and the literal1/4 normalization. -/
theorem complexLevi_formula (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (u v : E) :
    complexLevi rho x u v = (1/4 : ℂ) *
      ((fderiv ℝ (fderiv ℝ rho) x u v : ℂ) +
       (fderiv ℝ (fderiv ℝ rho) x (Complex.I • u) (Complex.I • v) : ℂ) +
       Complex.I * ((fderiv ℝ (fderiv ℝ rho) x u (Complex.I • v) : ℂ) -
         (fderiv ℝ (fderiv ℝ rho) x (Complex.I • u) v : ℂ))) := by
  let f : E → ℂ := fun y => (rho y : ℂ)
  have hf : ContDiffAt ℝ ∞ f x := Complex.ofRealCLM.contDiff.contDiffAt.comp x hrho
  have hfd := (hf.fderiv_right (show ∞+1 ≤ (∞ : ℕ∞ω) by simp)).differentiableAt (by simp)
  have hh := (barEvaluation v).hasFDerivAt.comp x hfd.hasFDerivAt
  have hD : fderiv ℝ (dbarAlong f v) x =
      (barEvaluation v).comp (fderiv ℝ (fderiv ℝ f) x) := hh.fderiv
  unfold complexLevi dzAlong
  rw [hD,holEvaluation_apply]
  simp only [ContinuousLinearMap.comp_apply,barEvaluation_apply]
  change (1/2 : ℂ) *
    ((1/2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x u v + Complex.I * fderiv ℝ (fderiv ℝ f) x u (Complex.I • v)) -
      Complex.I * ((1/2 : ℂ) * (fderiv ℝ (fderiv ℝ f) x (Complex.I • u) v +
        Complex.I * fderiv ℝ (fderiv ℝ f) x (Complex.I • u) (Complex.I • v)))) = _
  simp only [f,ofReal_hessian rho x hrho]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Genuine Hessian symmetry, used instead of a supplied Hermitian premise. -/
theorem realHessian_symm (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (u v : E) :
    fderiv ℝ (fderiv ℝ rho) x u v = fderiv ℝ (fderiv ℝ rho) x v u :=
  hrho.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) u v

/-- The actual mixed complex Hessian is conjugate symmetric. -/
theorem complexLevi_hermitian (rho : E → ℝ) (x : E) (hrho : ContDiffAt ℝ ∞ rho x) (u v : E) :
    star (complexLevi rho x v u) = complexLevi rho x u v := by
  rw [complexLevi_formula rho x hrho,complexLevi_formula rho x hrho]
  simp only [Complex.star_def,map_mul,map_add,map_sub,Complex.conj_ofReal,Complex.conj_I]
  rw [realHessian_symm rho x hrho v u,
    realHessian_symm rho x hrho (Complex.I • v) (Complex.I • u),
    realHessian_symm rho x hrho v (Complex.I • u),
    realHessian_symm rho x hrho (Complex.I • v) u]
  norm_num [map_ofNat]
  ring

theorem standardJ_square (v : E) : standardJ (standardJ v) = -v := by
  simp only [standardJ_apply,smul_smul,Complex.I_mul_I,neg_one_smul]

/-- Literal book potential evaluated on(v,Jv) equals the real part of
its actual mixed Wirtinger Hessian. No Levi identity is assumed. -/
theorem complexLevi_diagonal_native (rho : E → ℝ) (x : E)
    (hrho : ContDiffAt ℝ ∞ rho x) (v : E) :
    (complexLevi rho x v v).re =
      Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) rho) x v (standardJ (E := E) v) := by
  rw [complexLevi_formula rho x hrho,potential_pair standardJ standardJ_square rho x hrho]
  simp only [standardJ_apply,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]
  norm_num [Complex.mul_re,Complex.mul_im]

/-- Literal complex-valued two-form formula: the original native real
potential is exactly(i/2) times the actual mixed Hessian wedge pairing. -/
theorem native_potential_complex_pair (rho : E → ℝ) (x : E)
    (hrho : ContDiffAt ℝ ∞ rho x) (u v : E) :
    (Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) rho) x u v : ℂ) =
      (Complex.I/2) * (complexLevi rho x u v - complexLevi rho x v u) := by
  rw [potential_pair standardJ standardJ_square rho x hrho,
    complexLevi_formula rho x hrho,complexLevi_formula rho x hrho]
  simp only [standardJ_apply]
  rw [realHessian_symm rho x hrho v u,
    realHessian_symm rho x hrho (Complex.I • v) (Complex.I • u),
    realHessian_symm rho x hrho v (Complex.I • u),
    realHessian_symm rho x hrho (Complex.I • v) u]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms ofReal_hessian
#print axioms complexLevi_formula
#print axioms complexLevi_hermitian
#print axioms complexLevi_diagonal_native
#print axioms native_potential_complex_pair
end CannasHarness.Smooth.Ch16ComplexHessianLevi
