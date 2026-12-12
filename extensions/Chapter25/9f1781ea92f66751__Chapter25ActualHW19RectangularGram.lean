import CannasHarness.Chapter25ActualHW19RectangularForm

/-! The actual Gram matrix is the sum of the genuine column outer products.
We keep the rank coefficient and invariant central shift separate so the
original printed formula and the same-zero-locus correction are both literal. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Rectangular
open Ch25HW19Unitary
open scoped CannasHarness.Smooth.Ch25HW19Unitary

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "Aₘ" => Matrix ι κ ℂ
local notation "M" => Matrix ι ι ℂ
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

theorem rect_gram_is_column_sum (A : Aₘ) :
    (∑ j : κ, vectorOuter (rectColumn j A)) = A*Aᴴ := by
  ext i i'
  simp only [Matrix.sum_apply, vectorOuter, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply,rectColumn_apply,Pi.star_apply]

variable [DecidableEq ι]

/-- The real central skew ray consisting of scalar multiples of i Id. -/
def centralUnitaryRay (s : ℝ) : K :=
  ⟨((s:ℂ)*Complex.I) • (1 : M),by
    change star (((s:ℂ)*Complex.I) • (1 : M)) = -(((s:ℂ)*Complex.I) • (1 : M))
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    have hs : star ((s:ℂ)*Complex.I) = -((s:ℂ)*Complex.I) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hs,neg_smul]⟩

theorem centralUnitaryRay_coe (s : ℝ) :
    ((centralUnitaryRay (ι := ι) s : K) : M) = ((s:ℂ)*Complex.I) • (1 : M) := rfl

theorem centralUnitaryRay_fixed (s : ℝ) (g : U) :
    (g:M) * ((centralUnitaryRay (ι := ι) s : K) : M) * (g:M)ᴴ = ((centralUnitaryRay (ι := ι) s : K) : M) := by
  have hg : (g:M) * (g:M)ᴴ = 1 := (Unitary.mem_iff.mp g.property).2
  rw [centralUnitaryRay_coe,Matrix.mul_smul,mul_one,Matrix.smul_mul,hg]

def rectGramMoment (c s : ℝ) (A : Aₘ) : K :=
  (∑ j : κ, matrixRankMoment c (rectColumn j A)) + centralUnitaryRay s

theorem rectGramMoment_coe (c s : ℝ) (A : Aₘ) :
    (rectGramMoment c s A : M) =
      ((c:ℂ)*Complex.I) • (A*Aᴴ) + ((s:ℂ)*Complex.I) • (1 : M) := by
  change
    ((skewIncl ι) ((∑ j : κ, matrixRankMoment c (rectColumn j A)) + centralUnitaryRay s)) = _
  rw [map_add,map_sum]
  change (∑ j : κ, (matrixRankMoment c (rectColumn j A) : M)) + ((centralUnitaryRay (ι := ι) s : K) : M) = _
  simp only [matrixRankMoment_coe,centralUnitaryRay_coe,← Finset.smul_sum,rect_gram_is_column_sum]

theorem rectGramMoment_smooth (c s : ℝ) :
    ContDiff ℝ ∞ (rectGramMoment c s (ι := ι) (κ := κ)) := by
  have h (j : κ) : ContDiff ℝ ∞ (fun A : Aₘ => matrixRankMoment c (rectColumn j A)) :=
    (matrixRankMoment_smooth (ι := ι) c).comp (rectColumn (ι := ι) j).contDiff
  exact (ContDiff.sum (s := Finset.univ) (fun j _ => h j)).add contDiff_const

theorem rectGramMoment_conjugation (c s : ℝ) (g : U) (A : Aₘ) :
    (rectGramMoment c s ((g:M)*A) : M) = (g:M) * (rectGramMoment c s A : M) * (g:M)ᴴ := by
  rw [rectGramMoment_coe,rectGramMoment_coe,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,mul_one]
  have hg : (g:M) * (g:M)ᴴ = 1 := (Unitary.mem_iff.mp g.property).2
  rw [hg]

def rectGramCovector (c s : ℝ) (A : Aₘ) : KD :=
  traceDual (rectGramMoment c s A)

theorem rectGramCovector_apply (c s : ℝ) (A : Aₘ) (X : K) :
    rectGramCovector c s A X = ∑ j : κ, rankMomentCovector c (rectColumn j A) X
      + traceDual (centralUnitaryRay s) X := by
  simp only [rectGramCovector,rectGramMoment,map_add,map_sum,_root_.add_apply,_root_.sum_apply,
    rankMomentCovector]

theorem rectGramCovector_smooth (c s : ℝ) :
    ContMDiff 𝓘(ℝ,Aₘ) 𝓘(ℝ,KD) ∞ (rectGramCovector c s (ι := ι) (κ := κ)) := by
  let E : K →L[ℝ] KD := traceDual (ι := ι)
  have hE : ContDiff ℝ ∞ (E : K → KD) := E.contDiff
  exact (hE.comp (rectGramMoment_smooth c s)).contMDiff

def printedRectGram (A : Aₘ) : K := rectGramMoment (1/2) (-(1/2)) A
def correctedRectGram (A : Aₘ) : K := rectGramMoment (-(1/2)) (1/2) A

theorem complex_inv_twoI : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2) := by
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) Complex.I_ne_zero)).2
  have hi := Complex.I_mul_I
  linear_combination hi

theorem printedRectGram_exact (A : Aₘ) :
    (printedRectGram A : M) =
      (Complex.I / 2) • (A*Aᴴ) + ((1:ℂ) / (2*Complex.I)) • (1 : M) := by
  rw [printedRectGram,rectGramMoment_coe,complex_inv_twoI]
  have hp : (((1/2 : ℝ) : ℂ) * Complex.I) = Complex.I / 2 := by push_cast; ring
  have hn : (((( -(1/2) : ℝ)) : ℂ) * Complex.I) = -(Complex.I / 2) := by push_cast; ring
  rw [hp,hn]

theorem correctedRectGram_exact (A : Aₘ) :
    (correctedRectGram A : M) = (-(Complex.I / 2)) • (A*Aᴴ - 1) := by
  rw [correctedRectGram,rectGramMoment_coe,smul_sub]
  have hp : (((1/2 : ℝ) : ℂ) * Complex.I) = Complex.I / 2 := by push_cast; ring
  have hn : (((( -(1/2) : ℝ)) : ℂ) * Complex.I) = -(Complex.I / 2) := by push_cast; ring
  simp only [hp,hn,neg_smul,sub_neg_eq_add]

theorem correctedRectGram_zero_level (A : Aₘ) :
    correctedRectGram A = 0 ↔ A*Aᴴ = (1:M) := by
  constructor
  · intro h
    have hM : (correctedRectGram A : M) = 0 := congrArg Subtype.val h
    rw [correctedRectGram_exact] at hM
    have hz : (-(Complex.I / 2)) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (by norm_num))
    exact sub_eq_zero.mp ((smul_eq_zero.mp hM).resolve_left hz)
  · intro h
    apply Subtype.ext
    change (correctedRectGram A : M) = 0
    rw [correctedRectGram_exact,h,sub_self,smul_zero]

#print axioms rect_gram_is_column_sum
#print axioms centralUnitaryRay_fixed
#print axioms rectGramMoment_coe
#print axioms rectGramMoment_conjugation
#print axioms rectGramCovector_apply
#print axioms rectGramCovector_smooth
#print axioms printedRectGram_exact
#print axioms correctedRectGram_exact
#print axioms correctedRectGram_zero_level
end CannasHarness.Smooth.Ch25HW19Rectangular
