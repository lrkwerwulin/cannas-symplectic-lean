import CannasHarness.Chapter25ActualHW19UnitaryAction
import CannasHarness.Chapter25ActualHW19UnitaryTrace

/-! The exact positive-trace moment-map sign for the natural unitary
action, and a literal one-dimensional counterexample to the printed sign. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Unitary
open Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι : Type} [Fintype ι]
local notation "M" => Matrix ι ι ℂ
local notation "V" => (ι → ℂ)
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι

local notation "KD" => (K →L[ℝ] ℝ)
local instance : NormedAddCommGroup K :=
  (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))
local instance : NormedAddCommGroup KD :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ KD :=
  ContinuousLinearMap.toNormedSpace

local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

def vectorDotBilin : V →L[ℝ] V →L[ℝ] ℂ :=
  ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (V →L[ℝ] ℂ)).toLinearMap.comp
    (dotProductBilin ℝ ℝ)).toContinuousLinearMap

def vectorHermBilin : V →L[ℝ] V →L[ℝ] ℂ :=
  vectorDotBilin.comp (starL' ℝ : V ≃L[ℝ] V).toContinuousLinearMap

@[simp] theorem vectorHermBilin_apply (z w : V) : vectorHermBilin z w = vectorHerm z w := rfl

theorem skewVectorHerm_cross (X : K) (z u : V) :
    vectorHerm u ((X:M) *ᵥ z) = -star (vectorHerm z ((X:M) *ᵥ u)) := by
  rw [← vectorHerm_conj ((X:M) *ᵥ z) u,vectorHerm_mat_left,skew_coe_adj,
    Matrix.neg_mulVec,vectorHerm_neg_right,star_neg]

def quadraticDerivative (X : K) (z : V) : V →L[ℝ] ℂ :=
  (vectorHermBilin.flip ((X:M) *ᵥ z)) + ((vectorHermBilin z).comp (matVecBilin (X:M)))

theorem quadratic_hasFDerivAt (X : K) (z : V) :
    HasFDerivAt (fun u : V => vectorHerm u ((X:M) *ᵥ u)) (quadraticDerivative X z) z := by
  have h := (vectorHermBilin.hasFDerivAt (x := z)).clm_apply
    ((matVecBilin (X:M)).hasFDerivAt (x := z))
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro u
  simp only [quadraticDerivative, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,matVecBilin_apply]
  exact add_comm _ _

def rankMomentCovector (c : ℝ) (z : V) : K →L[ℝ] ℝ :=
  traceDual (matrixRankMoment c z)

theorem rankMomentCovector_smooth (c : ℝ) :
    ContMDiff IV 𝓘(ℝ,KD) ∞ (rankMomentCovector c (ι := ι)) := by
  let E : K →L[ℝ] KD := traceDual (ι := ι)
  have hE : ContDiff ℝ ∞ (E : K → KD) := E.contDiff
  have hμ : ContDiff ℝ ∞ (matrixRankMoment c (ι := ι)) := matrixRankMoment_smooth c
  exact (hE.comp hμ).contMDiff

theorem rankMomentCoordinate_jet (c : ℝ) (X : K) (z u : V) :
    mfderiv IV IR (fun p : V => rankMomentCovector c p X) z u =
      -2 * c * Form.eval₂ (actualComplexStandardSymplectic ι).form z ((X:M) *ᵥ z) u := by
  let L : V →L[ℝ] ℝ := Complex.imCLM.comp (quadraticDerivative X z)
  have h0 : HasFDerivAt (fun p : V => (vectorHerm p ((X:M) *ᵥ p)).im) L z :=
    Complex.imCLM.hasFDerivAt.comp z (quadratic_hasFDerivAt X z)
  have h : HasFDerivAt (fun p : V => c * (vectorHerm p ((X:M) *ᵥ p)).im) (c • L) z :=
    h0.const_mul c
  have h' : HasFDerivAt (fun p : V => rankMomentCovector c p X) (c • L) z := by
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun p => traceDual_rankMoment_apply c p X
  rw [mfderiv_eq_fderiv,h'.fderiv,standardForm_eq_im_vectorHerm,vectorHerm_mat_left,
    skew_coe_adj,Matrix.neg_mulVec,vectorHerm_neg_right,Complex.neg_im]
  change c * (vectorHerm u ((X:M) *ᵥ z) + vectorHerm z ((X:M) *ᵥ u)).im =
    -2 * c * (-(vectorHerm z ((X:M) *ᵥ u)).im)
  rw [Complex.add_im,skewVectorHerm_cross X z u,Complex.neg_im,Complex.star_def,Complex.conj_im]
  ring

theorem printedHint_is_corrected_trace (X : K) (z : V) :
    Matrix.trace ((matrixRankMoment (-(1/2)) z : M)ᴴ * (X:M)) =
      (Complex.I / 2) * vectorHerm z ((X:M) *ᵥ z) := by
  rw [matrixRankMoment_trace]
  congr 1
  push_cast
  ring

/-- The formula printed in the exercise truly uses +i/2. -/
theorem printedRankMoment_literal (z : V) :
    (matrixRankMoment (1/2) z : M) = (Complex.I / 2) • Matrix.vecMulVec z (star z) := by
  rw [matrixRankMoment_coe,vectorOuter]
  congr 1
  push_cast
  ring

theorem correctedRankMoment_literal (z : V) :
    (matrixRankMoment (-(1/2)) z : M) = (-(Complex.I / 2)) • Matrix.vecMulVec z (star z) := by
  rw [matrixRankMoment_coe,vectorOuter]
  congr 1
  push_cast
  ring

/-- With the explicitly different bilinear pairing tr(AB), the printed
positive matrix does give the printed scalar formula. -/
theorem printedRankMoment_under_trace_without_star (z : V) (X : K) :
    Matrix.trace ((matrixRankMoment (1/2) z : M) * (X:M)) =
      (Complex.I / 2) * vectorHerm z ((X:M) *ᵥ z) := by
  rw [matrixRankMoment_coe,Matrix.smul_mul,Matrix.trace_smul,trace_vectorOuter_mul]
  change (((((1/2) : ℝ) : ℂ) * Complex.I) * vectorHerm z ((X:M) *ᵥ z)) = _
  push_cast
  ring

section nativeAction
variable [DecidableEq ι]

/-- Equivariance alone holds with either sign, for the actual native Ad
rather than a separately supplied matrix transformation. -/
theorem nativeRankMoment_equivariant (c : ℝ) (g : U) (z : V) (X : K) :
    rankMomentCovector c ((actualUnitaryNatural (ι := ι)).action g z) X =
      rankMomentCovector c z (adjointAtOne (D := K) g⁻¹ X) := by
  change tracePositive ((matrixRankMoment c ((g:M) *ᵥ z) : K) : M) (X:M) =
    tracePositive ((matrixRankMoment c z : K) : M) ((show K from adjointAtOne (D := K) g⁻¹ X) : M)
  rw [matrixRankMoment_conjugation,tracePositive_conjugation,unitaryNativeAdjoint_value,inv_inv,
    Matrix.UnitaryGroup.inv_val,Matrix.star_eq_conjTranspose]

theorem homework19_4_corrected_positive_trace_moment :
    IsMomentMap (actualUnitaryNatural (ι := ι)) (actualComplexStandardSymplectic ι)
      (rankMomentCovector (-(1/2))) := by
  refine ⟨rankMomentCovector_smooth _,?_,nativeRankMoment_equivariant _⟩
  intro X z u
  rw [rankMomentCoordinate_jet,actualUnitaryNatural_fundamental]
  norm_num

theorem homework19_4_actual_action_isHamiltonian :
    (actualUnitaryNatural (ι := ι)).IsHamiltonian (actualComplexStandardSymplectic ι) :=
  ⟨actualUnitaryNatural_isSymplectic,rankMomentCovector (-(1/2)),
    homework19_4_corrected_positive_trace_moment⟩
end nativeAction

def hw19SignTestX : UnitaryModel (Fin 1) :=
  let X : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _ => Complex.I)
  ⟨X,by
    change star X = -X
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    change star Complex.I = -Complex.I
    exact Complex.conj_I⟩

def hw19SignTestZ : Fin 1 → ℂ := fun _ => 1

/-- In the genuine U(1) action, at z=v=1 and X=i, the printed positive
matrix gives derivative +1, but the actual fundamental pairing is −1. -/
theorem homework19_4_printed_positive_sign_mismatch :
    let V' := Fin 1 → ℂ
    mfderiv 𝓘(ℝ,V') IR (fun p : V' => rankMomentCovector (1/2) p hw19SignTestX)
        hw19SignTestZ hw19SignTestZ = (1 : ℝ) ∧
      Form.eval₂ (actualComplexStandardSymplectic (Fin 1)).form hw19SignTestZ
        ((actualUnitaryNatural (ι := Fin 1)).fundamental hw19SignTestX hw19SignTestZ)
        hw19SignTestZ = -1 := by
  dsimp only
  rw [actualUnitaryNatural_fundamental]
  have h : Form.eval₂ (actualComplexStandardSymplectic (Fin 1)).form hw19SignTestZ
      ((hw19SignTestX : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ hw19SignTestZ) hw19SignTestZ = -1 := by
    rw [standardForm_eq_im_vectorHerm]
    simp [vectorHerm, Matrix.mulVec, dotProduct, hw19SignTestX, hw19SignTestZ, Complex.conj_I]
  rw [rankMomentCoordinate_jet,h]
  norm_num

theorem homework19_4_printed_positive_sign_not_moment :
    ¬ IsMomentMap (actualUnitaryNatural (ι := Fin 1)) (actualComplexStandardSymplectic (Fin 1))
      (rankMomentCovector (1/2)) := by
  intro h
  have h0 := h.hamiltonian hw19SignTestX hw19SignTestZ hw19SignTestZ
  have ha := homework19_4_printed_positive_sign_mismatch
  rw [ha.1,ha.2] at h0
  norm_num at h0

#print axioms quadratic_hasFDerivAt
#print axioms rankMomentCoordinate_jet
#print axioms printedHint_is_corrected_trace
#print axioms printedRankMoment_literal
#print axioms correctedRankMoment_literal
#print axioms printedRankMoment_under_trace_without_star
#print axioms nativeRankMoment_equivariant
#print axioms homework19_4_corrected_positive_trace_moment
#print axioms homework19_4_actual_action_isHamiltonian
#print axioms homework19_4_printed_positive_sign_mismatch
#print axioms homework19_4_printed_positive_sign_not_moment
end CannasHarness.Smooth.Ch25HW19Unitary
