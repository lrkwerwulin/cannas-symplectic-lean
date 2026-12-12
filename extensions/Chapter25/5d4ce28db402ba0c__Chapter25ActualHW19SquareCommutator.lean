import CannasHarness.Chapter25ActualHW19SquareConjugation

/-! The literal native matrix commutator from left-minus-transposed
Gram terms, and its two distinguishable trace identifications. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Square
open Ch25HW19Unitary Ch25HW19Rectangular
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "K" => UnitaryModel ι
local notation "KD" => (K →L[ℝ] ℝ)
local notation "IM" => 𝓘(ℝ,M)
local instance : NormedAddCommGroup K :=
  (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))
local instance : NormedAddCommGroup KD := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ KD := ContinuousLinearMap.toNormedSpace

def squareCommutatorMoment (c : ℝ) (A : M) : K :=
  rectGramMoment c 0 A - rectGramMoment c 0 (star A)

theorem squareCommutatorMoment_coe (c : ℝ) (A : M) :
    (squareCommutatorMoment c A : M) = ((c:ℂ)*Complex.I) • (A*Aᴴ - Aᴴ*A) := by
  change (rectGramMoment c 0 A : M) - (rectGramMoment c 0 (star A) : M) = _
  rw [rectGramMoment_coe,rectGramMoment_coe,smul_sub]
  simp only [Complex.ofReal_zero,zero_mul,zero_smul,add_zero,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]

theorem squareCommutatorMoment_neg (c : ℝ) (A : M) :
    squareCommutatorMoment (-c) A = -(squareCommutatorMoment c A) := by
  apply Subtype.ext
  change (squareCommutatorMoment (-c) A : M) = -(squareCommutatorMoment c A : M)
  simp only [squareCommutatorMoment_coe,Complex.ofReal_neg,neg_mul,neg_smul]

def printedSquareCommutator (A : M) : K := squareCommutatorMoment (1/2) A
def correctedSquareCommutator (A : M) : K := squareCommutatorMoment (-(1/2)) A

theorem printedSquareCommutator_formula (A : M) :
    (printedSquareCommutator A : M) = (Complex.I / 2) • (A*Aᴴ-Aᴴ*A) := by
  rw [printedSquareCommutator,squareCommutatorMoment_coe]
  congr 1
  push_cast
  ring

theorem correctedSquareCommutator_formula (A : M) :
    (correctedSquareCommutator A : M) = (-(Complex.I / 2)) • (A*Aᴴ-Aᴴ*A) := by
  rw [correctedSquareCommutator,squareCommutatorMoment_coe]
  congr 1
  push_cast
  ring

theorem squareConjugationL_mul (g : U) (A B : M) :
    squareConjugationL g (A*B) = squareConjugationL g A * squareConjugationL g B := by
  have hg : (g:M)ᴴ * (g:M) = 1 := (Unitary.mem_iff.mp g.property).1
  change (g:M)*(A*B)*(g:M)ᴴ = ((g:M)*A*(g:M)ᴴ)*((g:M)*B*(g:M)ᴴ)
  symm
  calc
    ((g:M)*A*(g:M)ᴴ)*((g:M)*B*(g:M)ᴴ) =
      (g:M)*A*((g:M)ᴴ*(g:M))*B*(g:M)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hg,mul_one,Matrix.mul_assoc ((g:M)) A B]

theorem squareConjugationL_conjTranspose (g : U) (A : M) :
    squareConjugationL g Aᴴ = (squareConjugationL g A)ᴴ := by
  change (g:M)*Aᴴ*(g:M)ᴴ = ((g:M)*A*(g:M)ᴴ)ᴴ
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem squareConjugationL_complex_smul (g : U) (c : ℂ) (A : M) :
    squareConjugationL g (c • A) = c • squareConjugationL g A := by
  change (g:M)*(c • A)*(g:M)ᴴ = _
  rw [Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem squareCommutatorMoment_conjugation (c : ℝ) (g : U) (A : M) :
    (squareCommutatorMoment c ((actualSquareConjugation (ι := ι)).action g A) : M) =
      (g:M)*(squareCommutatorMoment c A : M)*(g:M)ᴴ := by
  change (squareCommutatorMoment c (squareConjugationL g A) : M) =
    squareConjugationL g (squareCommutatorMoment c A : M)
  rw [squareCommutatorMoment_coe,squareCommutatorMoment_coe,squareConjugationL_complex_smul,
    map_sub,squareConjugationL_mul,squareConjugationL_mul,squareConjugationL_conjTranspose]

def squareCommutatorCovector (c : ℝ) (A : M) : KD := traceDual (squareCommutatorMoment c A)

theorem squareCommutatorCovector_apply (c : ℝ) (A : M) (X : K) :
    squareCommutatorCovector c A X =
      rectGramCovector c 0 A X - rectGramCovector c 0 (star A) X := by
  simp only [squareCommutatorCovector,squareCommutatorMoment,map_sub,_root_.sub_apply,rectGramCovector]

theorem squareCommutatorCovector_contDiff (c : ℝ) :
    ContDiff ℝ ∞ (squareCommutatorCovector c (ι := ι)) := by
  have h : ContDiff ℝ ∞ (rectGramCovector c 0 (ι := ι) (κ := ι)) :=
    (rectGramCovector_smooth c 0).contDiff
  have hs : ContDiff ℝ ∞ (matrixStarRealL (ι := ι) : M → M) :=
    (matrixStarRealL (ι := ι)).contDiff
  have hΔ := h.sub (h.comp hs)
  have he : (fun A : M => rectGramCovector c 0 A - rectGramCovector c 0 (matrixStarRealL A)) =
      squareCommutatorCovector c := by
    funext A
    apply ContinuousLinearMap.ext
    intro X
    exact (squareCommutatorCovector_apply c A X).symm
  rw [← he]
  exact hΔ

theorem nativeSquareCommutator_equivariant (c : ℝ) (g : U) (A : M) (X : K) :
    squareCommutatorCovector c ((actualSquareConjugation (ι := ι)).action g A) X =
      squareCommutatorCovector c A (adjointAtOne (D := K) g⁻¹ X) := by
  change tracePositive ((squareCommutatorMoment c ((actualSquareConjugation (ι := ι)).action g A):K):M) (X:M) =
    tracePositive ((squareCommutatorMoment c A : K):M) ((show K from adjointAtOne (D := K) g⁻¹ X):M)
  rw [squareCommutatorMoment_conjugation,tracePositive_conjugation,unitaryNativeAdjoint_value,inv_inv,
    Matrix.UnitaryGroup.inv_val,Matrix.star_eq_conjTranspose]

/-- This is the *different* invariant identification tr(AB) (the
negative of the positive trace inner product on skew matrices). -/
def traceWithoutStarDual : K →L[ℝ] KD := -(traceDual (ι := ι))

omit [DecidableEq ι] in
theorem traceWithoutStarDual_apply (X Y : K) :
    traceWithoutStarDual X Y = (Matrix.trace ((X:M)*(Y:M))).re := by
  change -(traceDual X Y) = _
  rw [traceDual_apply,tracePositive,skew_coe_adj,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re,neg_neg]

theorem printed_with_plain_trace_eq_corrected (A : M) :
    traceWithoutStarDual (printedSquareCommutator A) =
      squareCommutatorCovector (-(1/2)) A := by
  rw [traceWithoutStarDual,_root_.neg_apply,printedSquareCommutator,squareCommutatorCovector,
    squareCommutatorMoment_neg,map_neg]

#print axioms squareCommutatorMoment_coe
#print axioms printedSquareCommutator_formula
#print axioms correctedSquareCommutator_formula
#print axioms squareCommutatorMoment_conjugation
#print axioms squareCommutatorCovector_contDiff
#print axioms nativeSquareCommutator_equivariant
#print axioms traceWithoutStarDual_apply
#print axioms printed_with_plain_trace_eq_corrected
end CannasHarness.Smooth.Ch25HW19Square
