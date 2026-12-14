import CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientDeterminant
import CannasHarness.Chapter21ActualMatrixGramDerivative

/-!
The actual ambient derivative of the literal special-unitary slice
has exactly the common kernel of the original Gram product and the
original matrix determinant derivatives. This uses the prior genuine
native inclusion tangent and the existing left-translated native
Gram chart on U(n), without mixing old stock or rebuilding an SU atlas.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientRange

open Smooth.Ch26FullUnitary Smooth.Ch26SpecialUnitary
open Chapter21ActualUnitaryOneNativeCircle Chapter21ActualUnitaryDeterminantSplit
  Chapter21ActualUnitaryDeterminantCoordinates Chapter21ActualUnitaryDeterminantOpenChart
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceTangent
  Chapter21ActualUnitarySpecialSliceAmbientDeterminant Chapter21ActualMatrixGramDerivative

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "M" => Matrix n n ℂ
local notation "IK" => 𝓘(ℝ,K)
local notation "IM" => 𝓘(ℝ,M)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- Read the native matrix differential in the very same preferred
Gram chart at q: its inverse is literal left translation of the
exact identity chart inverse, whose derivative is the skew inclusion. -/
theorem nativeUnitaryMatrixTangent_preferredChart (q : UG) (X : K) :
    nativeUnitaryMatrixTangent q X = q.val * X.val := by
  let J : UG → M := fun z => z.val
  let S : K → M := fun v => (actualUIdentityNormalChart.symm v).val
  let L : M →L[ℝ] M := ContinuousLinearMap.mul ℝ M q.val
  have hJ : MDifferentiableAt IK IM J q :=
    actualU_matrix_inclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hq : extChartAt IK q q = 0 := (uTranslatedNormalChart_center q).2
  have he : writtenInExtChartAt IK IM q J = (L : M → M) ∘ S := by
    funext v
    change ((uTranslatedNormalChart q).symm v).val =
      q.val * (actualUIdentityNormalChart.symm v).val
    exact congrArg Subtype.val (uTranslatedNormalChart_symm_apply q v)
  have hS : HasFDerivAt S (uSkewModel n).subtypeL (0 : K) :=
    actualUIdentityNormalChart_inverse_hasFDerivAt_zero
  have hL : HasFDerivAt (L : M → M) L (S 0) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := M) (F := M) L
  have hF := hL.comp (0 : K) hS
  change mfderiv IK IM J q X = _
  rw [hJ.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, hq, he]
  exact DFunLike.congr_fun hF.fderiv X

private theorem actualUnitaryMatrixTangent_gram_iff (q : UG) (X : M) :
    X ∈ (nativeUnitaryMatrixTangent q).range ↔ q.valᴴ * X + Xᴴ * q.val = 0 := by
  have h₁ : q.valᴴ * q.val = 1 := Matrix.mem_unitaryGroup_iff'.mp q.prop
  have h₂ : q.val * q.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp q.prop
  constructor
  · rintro ⟨v, rfl⟩
    change q.valᴴ * (nativeUnitaryMatrixTangent q v) +
      (nativeUnitaryMatrixTangent q v)ᴴ * q.val = 0
    rw [nativeUnitaryMatrixTangent_preferredChart]
    have hleft : q.valᴴ * (q.val * v.val) = v.val := by
      rw [← mul_assoc, h₁, one_mul]
    have hright : (q.val * v.val)ᴴ * q.val = v.valᴴ := by
      rw [Matrix.conjTranspose_mul, mul_assoc, h₁, mul_one]
    have hv : v.valᴴ = -v.val := v.prop
    rw [hleft, hright, hv, add_neg_cancel]
  · intro hX
    let Y : K := ⟨q.valᴴ * X, by
      change (q.valᴴ * X)ᴴ = -(q.valᴴ * X)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm])⟩
    refine ⟨Y, ?_⟩
    change nativeUnitaryMatrixTangent q Y = X
    rw [nativeUnitaryMatrixTangent_preferredChart]
    change q.val * (q.valᴴ * X) = X
    rw [← mul_assoc, h₂, one_mul]

/-- The exact image of the genuine special-unitary patch matrix
derivative, not just containment: both actual ambient polynomial
linearizations vanish, and every such matrix is attained. -/
theorem specialSliceMatrix_tangent_range_iff (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) (X : M) :
    X ∈ (fderiv ℝ (fun a => (specialSliceParam j g hg a).val) w).range ↔
      (specialSliceParam j g hg w).valᴴ * X + Xᴴ * (specialSliceParam j g hg w).val = 0 ∧
      fderiv ℝ (Matrix.det : M → ℂ) (specialSliceParam j g hg w).val X = 0 := by
  let q := specialSliceParam j g hg w
  have hd := specialSliceMatrix_tangent j g hg hw
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨?_, specialSliceMatrix_tangent_det_zero j g hg hw v⟩
    apply (actualUnitaryMatrixTangent_gram_iff q _).mp
    rw [hd]
    exact ⟨specialSliceTangent j g hg w v, rfl⟩
  · rintro ⟨hG, hD⟩
    obtain ⟨u, hu⟩ := (actualUnitaryMatrixTangent_gram_iff q X).mpr hG
    change nativeUnitaryMatrixTangent q u = X at hu
    have hDX : fderiv ℝ (Matrix.det : M → ℂ) q.val (nativeUnitaryMatrixTangent q u) = 0 :=
      (congrArg (fun A : M => fderiv ℝ (Matrix.det : M → ℂ) q.val A) hu).trans hD
    have hn : nativeDetDeriv q u = 0 :=
      (nativeUnitaryDet_tangent_kernel_iff q u).mpr hDX
    have hv : u ∈ (specialSliceTangent j g hg w).range := by
      rw [(specialSliceTangent_exact j g hg hw).2]
      exact hn
    obtain ⟨v, hv⟩ := hv
    refine ⟨v, ?_⟩
    rw [hd]
    change nativeUnitaryMatrixTangent q (specialSliceTangent j g hg w v) = X
    change specialSliceTangent j g hg w v = u at hv
    exact (congrArg (fun z : K => nativeUnitaryMatrixTangent q z) hv).trans hu

theorem specialSliceMatrix_tangent_range_iff_polynomial (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : w ∈ specialSliceTarget j g hg) (X : M) :
    X ∈ (fderiv ℝ (fun a => (specialSliceParam j g hg a).val) w).range ↔
      fderiv ℝ (fun P : M => Pᴴ * P) (specialSliceParam j g hg w).val X = 0 ∧
      fderiv ℝ (Matrix.det : M → ℂ) (specialSliceParam j g hg w).val X = 0 := by
  rw [actualAmbientGram_product_derivative]
  exact specialSliceMatrix_tangent_range_iff j g hg hw X

#print axioms nativeUnitaryMatrixTangent_preferredChart
#print axioms specialSliceMatrix_tangent_range_iff
#print axioms specialSliceMatrix_tangent_range_iff_polynomial
end CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientRange
