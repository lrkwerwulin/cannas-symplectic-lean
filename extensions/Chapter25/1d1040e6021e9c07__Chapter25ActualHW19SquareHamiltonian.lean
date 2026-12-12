import CannasHarness.Chapter25ActualHW19SquareCommutator

/-! The printed conjugation moment checked with the preceding positive
trace convention and with the explicitly different trace-without-star. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Square
open Ch25HW19Unitary Ch25HW19Rectangular
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι : Type} [Fintype ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "KD" => (K →L[ℝ] ℝ)
local notation "IM" => 𝓘(ℝ,M)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : NormedAddCommGroup K :=
  (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))
local instance : NormedAddCommGroup KD := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ KD := ContinuousLinearMap.toNormedSpace

theorem squareStandard_left_neg (p u v : M) :
    Form.eval₂ (rectStandardSymplectic ι ι).form p (-u : M) v =
      -Form.eval₂ (rectStandardSymplectic ι ι).form p u v := by
  rw [rectStandardSymplectic_eval_coordinates,rectStandardSymplectic_eval_coordinates]
  simp only [Matrix.neg_apply,Complex.neg_re,Complex.neg_im,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem squareStandard_left_sub (p u v w : M) :
    Form.eval₂ (rectStandardSymplectic ι ι).form p (u-v : M) w =
      Form.eval₂ (rectStandardSymplectic ι ι).form p u w -
      Form.eval₂ (rectStandardSymplectic ι ι).form p v w := by
  rw [rectStandardSymplectic_eval_coordinates,rectStandardSymplectic_eval_coordinates,
    rectStandardSymplectic_eval_coordinates]
  simp only [Matrix.sub_apply,Complex.sub_re,Complex.sub_im,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem squareStar_pair_with_left_generator (X : K) (A B : M) :
    Form.eval₂ (rectStandardSymplectic ι ι).form (star A) ((X:M) * star A) (star B : M) =
      Form.eval₂ (rectStandardSymplectic ι ι).form A (A*(X:M)) B := by
  have h := standardMatrix_star_anti (star A) ((X:M) * star A) (star B)
  rw [star_star,star_star,star_mul,star_star,skew_coe_star,Matrix.mul_neg,squareStandard_left_neg] at h
  exact (neg_injective h).symm

variable [DecidableEq ι]

/-- Actual native equation for every real commutator coefficient c.
The transpose term is differentiated using the true anti-symplectic
matrix involution, not supplied as another moment map. -/
theorem squareCommutatorCoordinate_jet (c : ℝ) (X : K) (A B : M) :
    mfderiv IM IR (fun Y : M => squareCommutatorCovector c Y X) A B =
      -2 * c * Form.eval₂ (rectStandardSymplectic ι ι).form A ((X:M)*A-A*(X:M)) B := by
  let f : M → ℝ := fun P => rectGramCovector c 0 P X
  let S : M →L[ℝ] M := matrixStarRealL
  have hs : ContMDiff IM 𝓘(ℝ,KD) ∞ (rectGramCovector c 0 (ι := ι) (κ := ι)) :=
    rectGramCovector_smooth c 0
  have hX : ContMDiff IM 𝓘(ℝ,K) ∞ (fun _ : M => X) := contMDiff_const
  have hf : ContDiff ℝ ∞ f := (hs.clm_apply hX).contDiff
  have hD (P : M) : HasFDerivAt f (fderiv ℝ f P) P :=
    (hf.differentiable (by simp) P).hasFDerivAt
  have hL : HasFDerivAt (fun P : M => squareCommutatorCovector c P X)
      (fderiv ℝ f A - (fderiv ℝ f (S A)).comp S) A := by
    apply ((hD A).sub ((hD (S A)).comp A S.hasFDerivAt)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun P => squareCommutatorCovector_apply c P X)
  have hj (P V : M) : fderiv ℝ f P V =
      -2 * c * Form.eval₂ (rectStandardSymplectic ι ι).form P ((X:M)*P) V := by
    have hh := rectGramCoordinate_jet c 0 X P V
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  rw [mfderiv_eq_fderiv,hL.fderiv]
  change fderiv ℝ f A B - fderiv ℝ f (star A) (star B) = _
  rw [hj,hj,squareStar_pair_with_left_generator,squareStandard_left_sub]
  ring

theorem homework19_6_corrected_positive_trace_moment :
    IsMomentMap (actualSquareConjugation (ι := ι)) (rectStandardSymplectic ι ι)
      (fun A => traceDual (correctedSquareCommutator A)) := by
  change IsMomentMap (actualSquareConjugation (ι := ι)) (rectStandardSymplectic ι ι)
    (squareCommutatorCovector (-(1/2)))
  refine ⟨(squareCommutatorCovector_contDiff _).contMDiff,?_,nativeSquareCommutator_equivariant _⟩
  intro X A B
  rw [squareCommutatorCoordinate_jet,actualSquareConjugation_fundamental]
  norm_num

theorem homework19_6_actual_conjugation_isHamiltonian :
    (actualSquareConjugation (ι := ι)).IsHamiltonian (rectStandardSymplectic ι ι) :=
  ⟨actualSquareConjugation_isSymplectic,_,homework19_6_corrected_positive_trace_moment⟩

theorem homework19_6_printed_with_plain_trace_isMomentMap :
    IsMomentMap (actualSquareConjugation (ι := ι)) (rectStandardSymplectic ι ι)
      (fun A => traceWithoutStarDual (printedSquareCommutator A)) := by
  have h : (fun A : M => traceWithoutStarDual (printedSquareCommutator A)) =
      fun A => traceDual (correctedSquareCommutator A) := funext printed_with_plain_trace_eq_corrected
  rw [h]
  exact homework19_6_corrected_positive_trace_moment

def squareTestA : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]

def squareTestX : UnitaryModel (Fin 2) :=
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I,0;0,0]
  ⟨X,by
    change star X = -X
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.conjTranspose_apply,Complex.conj_I]⟩

theorem squareTestBracket :
    (squareTestX : Matrix (Fin 2) (Fin 2) ℂ) * squareTestA -
      squareTestA * (squareTestX : Matrix (Fin 2) (Fin 2) ℂ) = !![0,Complex.I;0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [squareTestX,squareTestA]

theorem homework19_6_printed_sign_mismatch :
    let M' := Matrix (Fin 2) (Fin 2) ℂ
    mfderiv 𝓘(ℝ,M') IR (fun A : M' => traceDual (printedSquareCommutator A) squareTestX)
        squareTestA squareTestA = (1:ℝ) ∧
      Form.eval₂ (rectStandardSymplectic (Fin 2) (Fin 2)).form squareTestA
        ((actualSquareConjugation (ι := Fin 2)).fundamental squareTestX squareTestA)
        squareTestA = -1 := by
  dsimp only
  rw [actualSquareConjugation_fundamental]
  have hω : Form.eval₂ (rectStandardSymplectic (Fin 2) (Fin 2)).form squareTestA
      ((squareTestX : Matrix (Fin 2) (Fin 2) ℂ)*squareTestA -
        squareTestA*(squareTestX : Matrix (Fin 2) (Fin 2) ℂ)) squareTestA = -1 := by
    rw [squareTestBracket,rectStandardSymplectic_eval_coordinates]
    norm_num [Fin.sum_univ_two,squareTestA]
  have hd := squareCommutatorCoordinate_jet (1/2) squareTestX squareTestA squareTestA
  rw [hω] at hd
  have hc : -2 * (1/2 : ℝ) * (-1) = 1 := by norm_num
  rw [hc] at hd
  exact ⟨hd,hω⟩

theorem homework19_6_printed_sign_not_moment_for_positive_trace :
    ¬ IsMomentMap (actualSquareConjugation (ι := Fin 2))
      (rectStandardSymplectic (Fin 2) (Fin 2)) (fun A => traceDual (printedSquareCommutator A)) := by
  intro h
  have hd := h.hamiltonian squareTestX squareTestA squareTestA
  have hm := homework19_6_printed_sign_mismatch
  rw [hm.1,hm.2] at hd
  norm_num at hd

#print axioms squareStar_pair_with_left_generator
#print axioms squareCommutatorCoordinate_jet
#print axioms homework19_6_corrected_positive_trace_moment
#print axioms homework19_6_actual_conjugation_isHamiltonian
#print axioms homework19_6_printed_with_plain_trace_isMomentMap
#print axioms homework19_6_printed_sign_mismatch
#print axioms homework19_6_printed_sign_not_moment_for_positive_trace
end CannasHarness.Smooth.Ch25HW19Square
