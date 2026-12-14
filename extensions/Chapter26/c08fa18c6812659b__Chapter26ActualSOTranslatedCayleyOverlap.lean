import CannasHarness.Chapter26ActualSOTranslatedCayleyCharts
import CannasHarness.Chapter26ActualSOIdentityCayleySmooth

/-! The overlap is the genuine formula D(h⁻¹g C(A)), with D and C the two
ambient Cayley maps. The projection to the skew submodule is a continuous
linear retraction, not a supplied smoothness theorem for the atlas. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Set Function Matrix
open scoped Matrix.Norms.Operator ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {n : Type*} [Fintype n]
local notation "Mat" => Matrix n n ℝ

def soTransposeContinuousLinear (n : Type*) [Fintype n] : Matrix n n ℝ →L[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  cont := continuous_id.matrix_transpose

private def skewProjectionAmbient (n : Type*) [Fintype n] : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ (Matrix n n ℝ) - soTransposeContinuousLinear n)

theorem skewProjectionAmbient_formula (A : Mat) :
    skewProjectionAmbient n A = (1/2 : ℝ) • (A-Aᵀ) := rfl

/-- Genuine continuous real-linear retraction to the same skew matrix submodule. -/
def soSkewProjection (n : Type*) [Fintype n] : Matrix n n ℝ →L[ℝ] ActualSkew n :=
  (skewProjectionAmbient n).codRestrict (actualSkewMatrices n) fun A => by
    rw [skewProjectionAmbient_formula]
    change ((1/2 : ℝ) • (A-Aᵀ))ᵀ = -((1/2 : ℝ) • (A-Aᵀ))
    rw [Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_transpose,← smul_neg,neg_sub]

theorem soSkewProjection_apply_coe (A : Mat) :
    (soSkewProjection n A).val = (1/2 : ℝ) • (A-Aᵀ) := rfl

theorem soSkewProjection_fixes (A : ActualSkew n) : soSkewProjection n A.val = A := by
  apply Subtype.ext
  rw [soSkewProjection_apply_coe,(actualSkew_mem n).mp A.2]
  ext i j
  change (1/2 : ℝ) * (A.val i j - -A.val i j) = A.val i j
  ring

variable [DecidableEq n]

/-- The actual intermediate ambient argument of the inverse Cayley map,
with the order of the two matrix translations fixed. -/
def soCayleyChangeArgument (g h : ActualSO n) (A : ActualSkew n) : Mat :=
  (h⁻¹*g).val*cayleyPlus A.val

private theorem translated_chart_argument_eq (g h : ActualSO n) (A : ActualSkew n)
    (ha : A ∈ soCayleySkewPatch n) :
    (h⁻¹ * (soTranslatedCayleyChart g).symm A).val = soCayleyChangeArgument g h A := by
  rw [soTranslatedCayleyChart_symm_apply,← mul_assoc]
  change (h⁻¹*g).val*(soCayleyFromSkew A).val = _
  exact congrArg ((h⁻¹*g).val * ·) (soCayleyFromSkew_val A ha)

theorem soCayleyOverlap_exact_domains (g h : ActualSO n) (A : ActualSkew n)
    (hA : A ∈ ((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)).source) :
    A ∈ soCayleySkewPatch n ∧ IsUnit (soCayleyChangeArgument g h A + 1).det := by
  rw [OpenPartialHomeomorph.trans_source] at hA
  have ha : A ∈ soCayleySkewPatch n := by
    rw [← soTranslatedCayleyChart_target g]
    exact hA.1
  have hh := (soTranslatedCayleyChart_source h _).mp hA.2
  rw [← translated_chart_argument_eq g h A ha]
  exact ⟨ha,hh⟩

theorem soCayleyOverlap_actual_formula (g h : ActualSO n) (A : ActualSkew n)
    (hA : A ∈ ((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)).source) :
    (((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)) A).val =
      cayleyMinus (soCayleyChangeArgument g h A) := by
  have hh := (soCayleyOverlap_exact_domains g h A hA).1
  rw [OpenPartialHomeomorph.trans_source] at hA
  rw [OpenPartialHomeomorph.trans_apply,soTranslatedCayleyChart_apply,
    soCayleyToSkew_val _ ((soTranslatedCayleyChart_source h _).mp hA.2),
    translated_chart_argument_eq g h A hh]

/-- Smoothness on the exact overlap of arbitrary two translated charts.
Interchanging the two centers gives the smooth inverse transition. -/
theorem soCayleyOverlap_smooth (g h : ActualSO n) :
    ContDiffOn ℝ ∞ ((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h))
      ((soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)).source := by
  let e := (soTranslatedCayleyChart g).symm.trans (soTranslatedCayleyChart h)
  have hs : ContDiffOn ℝ ∞ (fun A => soSkewProjection n (cayleyMinus (soCayleyChangeArgument g h A)))
      e.source := by
    intro A hA
    obtain ⟨hsk,hdet⟩ := soCayleyOverlap_exact_domains g h A hA
    have hp : ContDiffAt ℝ ∞ (fun B : ActualSkew n => cayleyPlus B.val) A :=
      (cayleyPlus_ambient_smooth A.val hsk).comp (f := fun B : ActualSkew n => B.val) A
        (actualSkewMatrices n).subtypeL.contDiff.contDiffAt
    have hl : ContDiffAt ℝ ∞ (soCayleyChangeArgument g h) A := contDiffAt_const.mul hp
    have hz : ContDiffAt ℝ ∞
        (fun B => cayleyMinus (soCayleyChangeArgument g h B)) A :=
      (cayleyMinus_ambient_smooth _ hdet).comp (f := soCayleyChangeArgument g h) A hl
    exact ((soSkewProjection n).contDiff.contDiffAt.comp A hz).contDiffWithinAt
  apply hs.congr
  intro A hA
  rw [← soCayleyOverlap_actual_formula g h A hA,soSkewProjection_fixes]

/-- At every actual translated chart, its genuine inverse read into the
ambient matrices is smooth on the chart target. -/
theorem soTranslatedCayleyChart_ambient_parametrization_smooth
    (g : ActualSO n) (A : ActualSkew n) (hA : A ∈ (soTranslatedCayleyChart g).target) :
    ContDiffAt ℝ ∞ (fun B : ActualSkew n => ((soTranslatedCayleyChart g).symm B).val) A := by
  rw [soTranslatedCayleyChart_target] at hA
  change ContDiffAt ℝ ∞ (fun B : ActualSkew n =>
    g.val * ((actualSOIdentityCayleyChart n).symm B).val) A
  exact contDiffAt_const.mul (actualSO_cayley_parametrization_smooth A hA)

#print axioms soSkewProjection_fixes
#print axioms soCayleyOverlap_actual_formula
#print axioms soCayleyOverlap_smooth
#print axioms soTranslatedCayleyChart_ambient_parametrization_smooth

end
end CannasHarness.Smooth.Ch26Orthogonal
