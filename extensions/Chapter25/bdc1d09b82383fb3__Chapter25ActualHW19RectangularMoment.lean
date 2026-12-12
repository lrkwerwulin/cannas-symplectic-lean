import CannasHarness.Chapter25ActualHW19RectangularAction
import CannasHarness.Chapter25ActualHW19RectangularGram

/-! The correct equivariant momentum for the true rectangular left action
and the literal one-dimensional refutation of the printed rank coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Rectangular
open Ch25HW19Unitary Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Aₘ" => Matrix ι κ ℂ
local notation "V" => (ι → ℂ)
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "KD" => (K →L[ℝ] ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IA" => 𝓘(ℝ,Aₘ)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : NormedAddCommGroup K :=
  (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))
local instance : NormedAddCommGroup KD :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ KD :=
  ContinuousLinearMap.toNormedSpace

/-- Actual derivative of the original left Gram pairing, for all rank
coefficients and all invariant constant shifts. -/
theorem rectGramCoordinate_jet (c s : ℝ) (X : K) (A B : Aₘ) :
    mfderiv IA IR (fun p : Aₘ => rectGramCovector c s p X) A B =
      -2 * c * Form.eval₂ (rectStandardSymplectic ι κ).form A ((X:M)*A) B := by
  let f : V → ℝ := fun p => rankMomentCovector c p X
  let L (j : κ) : Aₘ →L[ℝ] ℝ := (fderiv ℝ f (rectColumn j A)).comp (rectColumn j)
  have hf : ContDiff ℝ ∞ f := by
    have hs : ContMDiff IV 𝓘(ℝ,KD) ∞ (rankMomentCovector c (ι := ι)) :=
      rankMomentCovector_smooth c
    have hX : ContMDiff IV 𝓘(ℝ,K) ∞ (fun _ : V => X) := contMDiff_const
    exact (hs.clm_apply hX).contDiff
  have hF (j : κ) : HasFDerivAt (fun p : Aₘ => f (rectColumn j p)) (L j) A := by
    have h := (hf.differentiable (by simp) (rectColumn j A)).hasFDerivAt
    exact h.comp A (rectColumn j).hasFDerivAt
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hF j)).add_const
    (traceDual (centralUnitaryRay s) X)
  have h : HasFDerivAt (fun p : Aₘ => rectGramCovector c s p X)
      (∑ j : κ, L j) A := by
    apply hsum.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun p => rectGramCovector_apply c s p X)
  rw [mfderiv_eq_fderiv,h.fderiv,rectStandardSymplectic_eval_column,Finset.mul_sum]
  change (∑ j : κ, L j) B = _
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change fderiv ℝ f (rectColumn j A) (rectColumn j B) = _
  rw [rectColumn_mul]
  have hj := rankMomentCoordinate_jet c X (rectColumn j A) (rectColumn j B)
  rw [mfderiv_eq_fderiv] at hj
  exact hj

theorem nativeRectGram_equivariant (c s : ℝ) (g : U) (A : Aₘ) (X : K) :
    rectGramCovector c s ((actualRectangularUnitaryAction (ι := ι) (κ := κ)).action g A) X =
      rectGramCovector c s A (adjointAtOne (D := K) g⁻¹ X) := by
  change tracePositive ((rectGramMoment c s ((g:M)*A):K):M) (X:M) =
    tracePositive ((rectGramMoment c s A : K):M) ((show K from adjointAtOne (D := K) g⁻¹ X):M)
  rw [rectGramMoment_conjugation,tracePositive_conjugation,unitaryNativeAdjoint_value,inv_inv,
    Matrix.UnitaryGroup.inv_val,Matrix.star_eq_conjTranspose]

/-- A central constant is harmless. The literal main coefficient must
be negative with the specified positive trace identification. -/
theorem homework19_5_left_moment_any_central_shift (s : ℝ) :
    IsMomentMap (actualRectangularUnitaryAction (ι := ι) (κ := κ)) (rectStandardSymplectic ι κ)
      (rectGramCovector (-(1/2)) s) := by
  refine ⟨rectGramCovector_smooth _ _,?_,nativeRectGram_equivariant _ _⟩
  intro X A B
  rw [rectGramCoordinate_jet,actualRectangularUnitaryAction_fundamental]
  norm_num

theorem homework19_5_corrected_normalized_moment :
    IsMomentMap (actualRectangularUnitaryAction (ι := ι) (κ := κ)) (rectStandardSymplectic ι κ)
      (fun A => traceDual (correctedRectGram A)) :=
  homework19_5_left_moment_any_central_shift (1/2)

theorem homework19_5_actual_left_isHamiltonian :
    (actualRectangularUnitaryAction (ι := ι) (κ := κ)).IsHamiltonian (rectStandardSymplectic ι κ) :=
  ⟨actualRectangularUnitaryAction_isSymplectic,_,homework19_5_corrected_normalized_moment⟩

def rectTestOne : Matrix (Fin 1) (Fin 1) ℂ := 1

theorem rectTestOne_column :
    rectColumn (0 : Fin 1) rectTestOne = hw19SignTestZ := by
  funext i
  fin_cases i
  simp [rectTestOne,hw19SignTestZ]

theorem homework19_5_printed_sign_mismatch :
    let A' := Matrix (Fin 1) (Fin 1) ℂ
    mfderiv 𝓘(ℝ,A') IR (fun A : A' => traceDual (printedRectGram A) hw19SignTestX)
      rectTestOne rectTestOne = (1:ℝ) ∧
    Form.eval₂ (rectStandardSymplectic (Fin 1) (Fin 1)).form rectTestOne
      ((actualRectangularUnitaryAction (ι := Fin 1) (κ := Fin 1)).fundamental hw19SignTestX rectTestOne)
      rectTestOne = -1 := by
  dsimp only
  rw [actualRectangularUnitaryAction_fundamental]
  have hω : Form.eval₂ (rectStandardSymplectic (Fin 1) (Fin 1)).form rectTestOne
      ((hw19SignTestX : Matrix (Fin 1) (Fin 1) ℂ)*rectTestOne) rectTestOne = -1 := by
    rw [rectStandardSymplectic_eval_column,Fin.sum_univ_one,rectColumn_mul,rectTestOne_column]
    have hh := homework19_4_printed_positive_sign_mismatch.2
    rw [actualUnitaryNatural_fundamental] at hh
    exact hh
  have hd := rectGramCoordinate_jet (1/2) (-(1/2)) hw19SignTestX rectTestOne rectTestOne
  rw [hω] at hd
  have hcoef : -2 * (1/2 : ℝ) * (-1) = 1 := by norm_num
  rw [hcoef] at hd
  exact ⟨hd,hω⟩

theorem homework19_5_printed_sign_not_moment :
    ¬ IsMomentMap (actualRectangularUnitaryAction (ι := Fin 1) (κ := Fin 1))
      (rectStandardSymplectic (Fin 1) (Fin 1)) (fun A => traceDual (printedRectGram A)) := by
  intro h
  have hd := h.hamiltonian hw19SignTestX rectTestOne rectTestOne
  have hm := homework19_5_printed_sign_mismatch
  rw [hm.1,hm.2] at hd
  norm_num at hd

#print axioms rectGramCoordinate_jet
#print axioms nativeRectGram_equivariant
#print axioms homework19_5_left_moment_any_central_shift
#print axioms homework19_5_corrected_normalized_moment
#print axioms homework19_5_actual_left_isHamiltonian
#print axioms homework19_5_printed_sign_mismatch
#print axioms homework19_5_printed_sign_not_moment
end CannasHarness.Smooth.Ch25HW19Rectangular
