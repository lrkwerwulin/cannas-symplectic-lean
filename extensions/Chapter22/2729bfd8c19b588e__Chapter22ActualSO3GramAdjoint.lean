import CannasHarness.Chapter22ActualSO3GramAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! Cannas da Silva §22.4 b002–b003. The actual differentiable
conjugation at the identity of the installed Gram SO(3) manifold
and the dual of its true inverse differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3GramAdjoint

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
local notation "IG" => (𝓘(ℝ,Skew))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

/-- Conjugation inside the literal special orthogonal group. -/
def actualSO3Conjugation (g h : SO3) : SO3 := g*h*g⁻¹

theorem actualSO3Conjugation_one (g : SO3) : actualSO3Conjugation g 1 = 1 := by
  simp [actualSO3Conjugation]

theorem actualSO3Conjugation_continuous (g : SO3) : Continuous (actualSO3Conjugation g) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (fun h : SO3 ↦ (g.val*h.val)*(g⁻¹).val)
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- Conjugating the actual ambient operator-valued real matrices. -/
def ambientSO3ConjugationCLM (g : SO3) : Mat →L[ℝ] Mat :=
  ((ContinuousLinearMap.mul ℝ Mat).flip (g⁻¹).val).comp
    (ContinuousLinearMap.mul ℝ Mat g.val)

@[simp] theorem ambientSO3ConjugationCLM_apply (g : SO3) (A : Mat) :
    ambientSO3ConjugationCLM g A = g.val*A*(g⁻¹).val := rfl

private theorem inverseRotationMatrix_transpose (g : SO3) : (g⁻¹).val = g.valᵀ := by
  change star g.val = g.valᵀ
  ext i j
  simp

theorem ambientSO3Conjugation_preserves_skew (g : SO3) (A : Skew) :
    ambientSO3ConjugationCLM g A.val ∈ skewModel := by
  have ha := (skewModel_mem_iff A.val).mp A.property
  rw [skewModel_mem_iff,ambientSO3ConjugationCLM_apply,Matrix.transpose_mul,
    Matrix.transpose_mul,← inverseRotationMatrix_transpose g,← inverseRotationMatrix_transpose g⁻¹,
    inv_inv,ha,Matrix.neg_mul,Matrix.mul_neg]
  rw [mul_assoc]

/-- Real continuous linear conjugation in the actual Gram tangent model. -/
def skewSO3ConjugationCLM (g : SO3) : Skew →L[ℝ] Skew :=
  ((ambientSO3ConjugationCLM g).comp skewModel.subtypeL).codRestrict skewModel
    (ambientSO3Conjugation_preserves_skew g)

theorem skewSO3Conjugation_val (g : SO3) (A : Skew) :
    (skewSO3ConjugationCLM g A).val = g.val*A.val*(g⁻¹).val := rfl

private theorem extGramAtOne_forward :
    (extChartAt IG (1:SO3) : SO3 → Skew) = actualSO3IdentityGramChart := by
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp,actualSO3Gram_chartAt,
    translatedGramChart_at_one]

private theorem extGramAtOne_inverse :
    ((extChartAt IG (1:SO3)).symm : Skew → SO3) = actualSO3IdentityGramChart.symm := by
  rw [extChartAt_coe_symm,modelWithCornersSelf_coe_symm,Function.comp_id,
    actualSO3Gram_chartAt,translatedGramChart_at_one]

private theorem actualForwardExtension_hasFDerivAt :
    HasFDerivAt nativeForwardExtension skewProjection (1:Mat) := by
  have hf := (skewProjection.hasFDerivAt (x := gramPhi (1:Mat))).comp
    (1:Mat) gramPhi_hasFDerivAt_one
  exact hf.congr_fderiv (ContinuousLinearMap.comp_id _)

private theorem conjugation_carries_one (g : SO3) :
    ambientSO3ConjugationCLM g (actualSO3IdentityGramChart.symm (0:Skew)).val = 1 := by
  rw [actualSO3IdentityGramChart_inverse_at_zero.2]
  change (actualSO3Conjugation g 1).val = (1:Mat)
  rw [actualSO3Conjugation_one]
  rfl

/-- The tangent block really is the derivative of genuine subgroup
conjugation, on the original manifold at its identity. -/
theorem actualSO3Conjugation_hasMFDerivAt_one (g : SO3) :
    HasMFDerivAt IG IG (actualSO3Conjugation g) (1:SO3) (skewSO3ConjugationCLM g) := by
  refine ⟨(actualSO3Conjugation_continuous g).continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ,extGramAtOne_forward,
    actualSO3IdentityGramChart_at_one.2]
  have hwrite : writtenInExtChartAt IG IG (1:SO3) (actualSO3Conjugation g) =
      fun X : Skew ↦ nativeForwardExtension
        (ambientSO3ConjugationCLM g (actualSO3IdentityGramChart.symm X).val) := by
    funext X
    simp only [writtenInExtChartAt,Function.comp_apply,actualSO3Conjugation_one,
      extGramAtOne_forward,extGramAtOne_inverse]
    rfl
  rw [hwrite]
  have h₁ := (ambientSO3ConjugationCLM g).hasFDerivAt.comp
    (0:Skew) actualSO3IdentityGramChart_inverse_hasFDerivAt_zero
  have h₂ : HasFDerivAt nativeForwardExtension skewProjection
      (ambientSO3ConjugationCLM g (actualSO3IdentityGramChart.symm (0:Skew)).val) := by
    rw [conjugation_carries_one]
    exact actualForwardExtension_hasFDerivAt
  refine (h₂.comp (0:Skew) h₁).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro X
  apply Subtype.ext
  exact skewProjectionAmbient_fixes (ambientSO3Conjugation_preserves_skew g X)

/-- Actual adjoint map, directly defined as the derivative at the
identity of the literal SO(3) subgroup conjugation. -/
def actualSO3Adjoint (g : SO3) : Skew →L[ℝ] Skew :=
  mfderiv IG IG (actualSO3Conjugation g) (1:SO3)

theorem actualSO3Adjoint_identified (g : SO3) :
    actualSO3Adjoint g = skewSO3ConjugationCLM g :=
  (actualSO3Conjugation_hasMFDerivAt_one g).mfderiv

theorem actualSO3Adjoint_matrix (g : SO3) (A : Skew) :
    (actualSO3Adjoint g A).val = g.val*A.val*(g⁻¹).val := by
  rw [actualSO3Adjoint_identified,skewSO3Conjugation_val]

theorem actualSO3Adjoint_one (A : Skew) : actualSO3Adjoint 1 A = A := by
  apply Subtype.ext
  rw [actualSO3Adjoint_matrix,inv_one]
  change (1:Mat)*A.val*1 = A.val
  simp

theorem actualSO3Adjoint_mul (g h : SO3) (A : Skew) :
    actualSO3Adjoint (g*h) A = actualSO3Adjoint g (actualSO3Adjoint h A) := by
  apply Subtype.ext
  rw [actualSO3Adjoint_matrix,actualSO3Adjoint_matrix,actualSO3Adjoint_matrix,_root_.mul_inv_rev]
  change (g.val*h.val)*A.val*((h⁻¹).val*(g⁻¹).val) =
    g.val*(h.val*A.val*(h⁻¹).val)*(g⁻¹).val
  simp [mul_assoc]

/-- Actual coadjoint action on the continuous dual of the real tangent,
not a chosen action on an independent Euclidean vector space. -/
abbrev NativeSkewDual := Skew →L[ℝ] ℝ

def actualSO3Coadjoint (g : SO3) (ξ : NativeSkewDual) : NativeSkewDual :=
  ξ.comp (actualSO3Adjoint g⁻¹)

theorem actualSO3Coadjoint_one (ξ : NativeSkewDual) : actualSO3Coadjoint 1 ξ = ξ := by
  ext A
  change ξ (actualSO3Adjoint ((1:SO3)⁻¹) A) = ξ A
  rw [inv_one,actualSO3Adjoint_one]

theorem actualSO3Coadjoint_mul (g h : SO3) (ξ : NativeSkewDual) :
    actualSO3Coadjoint (g*h) ξ = actualSO3Coadjoint g (actualSO3Coadjoint h ξ) := by
  ext A
  change ξ (actualSO3Adjoint (g*h)⁻¹ A) =
    ξ (actualSO3Adjoint h⁻¹ (actualSO3Adjoint g⁻¹ A))
  rw [_root_.mul_inv_rev,actualSO3Adjoint_mul]

#print axioms actualSO3Conjugation_continuous
#print axioms ambientSO3Conjugation_preserves_skew
#print axioms actualSO3Conjugation_hasMFDerivAt_one
#print axioms actualSO3Adjoint_matrix
#print axioms actualSO3Adjoint_mul
#print axioms actualSO3Coadjoint_mul
end CannasHarness.Chapter22ActualSO3GramAdjoint
