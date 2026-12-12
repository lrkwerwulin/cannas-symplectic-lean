import CannasHarness.Chapter25ActualHW19RectangularMoment

/-! The actual native conjugation action on all square complex matrices,
with its full flat standard symplectic form and actual infinitesimal action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open Function ContinuousLinearMap ContinuousAlternatingMap
namespace CannasHarness.Smooth.Ch25HW19Square
open Ch21HW16 Ch25HW19Unitary Ch25HW19Rectangular
open scoped CannasHarness.Smooth.Ch25HW19Unitary
attribute [local instance] hw16MatrixContinuousStar matrixFiniteReal

variable {ι : Type} [Fintype ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)
local notation "IR" => 𝓘(ℝ,ℝ)

def matrixStarRealL : M →L[ℝ] M :=
  (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap

omit [Fintype ι] in
@[simp] theorem matrixStarRealL_apply (A : M) : matrixStarRealL A = star A := rfl

/-- Conjugate transpose on the same genuine matrix phase space is
anti-symplectic. The transpose just permutes the complex coordinates. -/
theorem standardMatrix_star_anti (p u v : M) :
    Form.eval₂ (rectStandardSymplectic ι ι).form (star p) (star u : M) (star v : M) =
      -Form.eval₂ (rectStandardSymplectic ι ι).form p u v := by
  rw [rectStandardSymplectic_eval_coordinates,rectStandardSymplectic_eval_coordinates]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.star_def,
    Complex.conj_re,Complex.conj_im,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq ι]

def squareRightUnitary (g : U) (A : M) : M := star ((g:M) * star A)

theorem squareRightUnitary_matrix (g : U) (A : M) :
    squareRightUnitary g A = A * (g:M)ᴴ := by rw [squareRightUnitary,star_mul,star_star,Matrix.star_eq_conjTranspose]

theorem standardMatrix_right_unitary (g : U) (p u v : M) :
    Form.eval₂ (rectStandardSymplectic ι ι).form (squareRightUnitary g p)
      (squareRightUnitary g u) (squareRightUnitary g v) =
      Form.eval₂ (rectStandardSymplectic ι ι).form p u v := by
  rw [squareRightUnitary,squareRightUnitary,squareRightUnitary,standardMatrix_star_anti,
    rectForm_leftInvariant,standardMatrix_star_anti,neg_neg]

/-- The actual square-matrix conjugation, with the same native U(n)
structure as the preceding exercises and literal ambient multiplication. -/
def actualSquareConjugation : SmoothAction K U M M where
  action := hw16UnitaryConjugate
  one A := by
    change (1 : M) * A * (1 : M)ᴴ = A
    rw [Matrix.conjTranspose_one,one_mul,mul_one]
  mul g h A := by
    change ((g:M)*(h:M)) * A * ((g:M)*(h:M))ᴴ =
      (g:M) * ((h:M)*A*(h:M)ᴴ) * (g:M)ᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  smooth := by
    have hG : ContMDiff (ModelWithCorners.prod IK IM) IM ∞ (fun p : U × M => (p.1:M)) :=
      unitaryIncl_smooth.comp contMDiff_fst
    have hm : ContMDiff IM 𝓘(ℝ,M →L[ℝ] M) ∞ (ContinuousLinearMap.mul ℝ M) :=
      (ContinuousLinearMap.mul ℝ M).contDiff.contMDiff
    have hL : ContMDiff (ModelWithCorners.prod IK IM) IM ∞ (fun p : U × M => (p.1:M)*p.2) :=
      (hm.comp hG).clm_apply contMDiff_snd
    have hT : ContMDiff (ModelWithCorners.prod IK IM) IM ∞ (fun p : U × M => star (p.1:M)) :=
      ((matrixStarRealL (ι := ι)).contDiff.contMDiff).comp hG
    exact (hm.comp hL).clm_apply hT

theorem actualSquareConjugation_value (g : U) (A : M) :
    (actualSquareConjugation (ι := ι)).action g A = (g:M)*A*(g:M)ᴴ := rfl

theorem actualSquareConjugation_eq_left_right (g : U) (A : M) :
    (actualSquareConjugation (ι := ι)).action g A = (g:M) * squareRightUnitary g A := by
  rw [actualSquareConjugation_value,squareRightUnitary_matrix,Matrix.mul_assoc]

def squareConjugationL (g : U) : M →L[ℝ] M :=
  ((ContinuousLinearMap.mul ℝ M).flip (g:M)ᴴ).comp (ContinuousLinearMap.mul ℝ M (g:M))

theorem squareConjugationL_value (g : U) (A : M) :
    squareConjugationL g A = (actualSquareConjugation (ι := ι)).action g A := rfl

theorem standardMatrix_conjugation_invariant (g : U) (p u v : M) :
    Form.eval₂ (rectStandardSymplectic ι ι).form (squareConjugationL g p)
      (squareConjugationL g u) (squareConjugationL g v) =
      Form.eval₂ (rectStandardSymplectic ι ι).form p u v := by
  have h := (rectForm_leftInvariant g (squareRightUnitary g p) (squareRightUnitary g u)
    (squareRightUnitary g v)).trans (standardMatrix_right_unitary g p u v)
  simpa only [rectStandardSymplectic_eval_coordinates,squareConjugationL_value,
    actualSquareConjugation_eq_left_right] using h

theorem actualSquareConjugation_isSymplectic :
    (actualSquareConjugation (ι := ι)).IsSymplectic (rectStandardSymplectic ι ι) := by
  intro g
  let f := squareConjugationL g
  let W := (rectStandardSymplectic ι ι).form
  have heval (p u v : M) : Form.eval₂ W (f p) (f u) (f v) = Form.eval₂ W p u v :=
    standardMatrix_conjugation_invariant g p u v
  funext p
  have hd : mfderiv IM IM f p = f := f.hasFDerivAt.hasMFDerivAt.mfderiv
  change (W (f p)).compContinuousLinearMap (mfderiv IM IM f p) = W p
  erw [hd]
  ext vs
  have hv (w : Fin 2 → M) : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact (congrArg (W (f p)) (hv (f ∘ vs))).symm.trans
    ((heval p (vs 0) (vs 1)).trans (congrArg (W p) (hv vs)))

/-- Native fundamental vector field, by differentiating actual g A g*
at the identity matrix, using the established native inclusion derivative. -/
theorem actualSquareConjugation_fundamental (X : K) (A : M) :
    (actualSquareConjugation (ι := ι)).fundamental X A = (X:M)*A - A*(X:M) := by
  let L : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M).flip A
  let S : M →L[ℝ] M := matrixStarRealL
  let J : U → M := unitaryIncl ι
  let F : M → M := fun G => (L G)*(S G)
  let DF : M →L[ℝ] M := (ContinuousLinearMap.mul ℝ M A).comp S + L
  have hf : HasFDerivAt F DF (1 : M) := by
    have h := (L.hasFDerivAt (x := (1:M))).mul' (S.hasFDerivAt (x := (1:M)))
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro V
    change ((1:M)*A)*star V + (V*A)*star (1:M) = A*star V + V*A
    rw [one_mul,star_one,mul_one]
  have hJ : MDifferentiableAt IK IM J (1 : U) :=
    unitaryIncl_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hF : HasMFDerivAt IM IM F (J 1) DF := hf.hasMFDerivAt
  have h := hF.comp (1 : U) hJ.hasMFDerivAt
  change mfderiv IK IM (F ∘ J) (1 : U) X = _
  rw [h.mfderiv]
  change DF (mfderiv IK IM (unitaryIncl ι) (1 : U) X) = _
  rw [unitaryIncl_derivative_at_one]
  change A * star (X:M) + (X:M)*A = (X:M)*A-A*(X:M)
  rw [skew_coe_star,Matrix.mul_neg,sub_eq_add_neg,add_comm]

#print axioms standardMatrix_star_anti
#print axioms standardMatrix_right_unitary
#print axioms actualSquareConjugation
#print axioms actualSquareConjugation_isSymplectic
#print axioms actualSquareConjugation_fundamental
end CannasHarness.Smooth.Ch25HW19Square
