import CannasHarness.Chapter21ActualRealOperatorGL
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
Cannas da Silva §21.2, PDF p136 (printed p128) b002–b003: the
actual operator carrier GL(V) of the preceding file, with its unchanged
basis-independent operator-norm atlas, has smooth unit multiplication,
smooth inverse, and its literal smooth evaluation on V.
No normed-algebra units manifold theorem is imported.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Topology Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLLieGroup

open Chapter21ActualRealMatrixAdjoint Chapter21ActualRealGLLieGroup Chapter21ActualRealOperatorGL

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "U" => (V →L[ℝ] V)ˣ
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "IA" => 𝓘(ℝ,A)
local notation "IM" => 𝓘(ℝ,M)
local notation "IV" => 𝓘(ℝ,V)
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

theorem nativeOperatorGL_smooth_val (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff IA IA ∞ ((↑) : U → A) := by
  letI := operatorGLChartedSpace b
  exact contMDiff_isOpenEmbedding (operatorUnits_val_open b)

/-- The operation is the stock operator-unit product, not a new
operation transferred to a separate model. -/
theorem nativeOperatorGL_smooth_mul (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff ((IA).prod IA) IA ∞ (fun p : U × U => p.1*p.2) := by
  letI := operatorGLChartedSpace b
  let d := operatorGLMatrixDiffeomorph b
  have h : ContMDiff ((IA).prod IA) ((IM).prod IM) ∞
      (fun p : U × U => (d p.1,d p.2)) :=
    (d.contMDiff.comp contMDiff_fst).prodMk (d.contMDiff.comp contMDiff_snd)
  have he : (fun p : U × U => p.1*p.2) =
      (d.symm : G → U) ∘ (fun p : U × U => d p.1 * d p.2) := by
    funext p
    change p.1*p.2 = (operatorMatrixUnits b).symm
      (operatorMatrixUnits b p.1 * operatorMatrixUnits b p.2)
    rw [← map_mul,MulEquiv.symm_apply_apply]
  rw [he]
  exact d.symm.contMDiff.comp (nativeGL_smooth_mul.comp h)

theorem nativeOperatorGL_smooth_inv (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff IA IA ∞ (fun g : U => g⁻¹) := by
  letI := operatorGLChartedSpace b
  let d := operatorGLMatrixDiffeomorph b
  have he : (fun g : U => g⁻¹) =
      (d.symm : G → U) ∘ (fun g : U => (d g)⁻¹) := by
    funext g
    change g⁻¹ = (operatorMatrixUnits b).symm ((operatorMatrixUnits b g)⁻¹)
    rw [← map_inv,MulEquiv.symm_apply_apply]
  rw [he]
  exact d.symm.contMDiff.comp (nativeGL_smooth_inv.comp d.contMDiff)

/-- The named native atlas (not any ambient Banach-units instance)
now supports Mathlib's actual LieGroup class. -/
theorem nativeOperatorGL_lieGroup (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    LieGroup IA ∞ U := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  exact { contMDiff_mul := nativeOperatorGL_smooth_mul b
          contMDiff_inv := nativeOperatorGL_smooth_inv b }

/-- Joint evaluation on the actual vector space, using the operator
norm inclusion and the native smooth bounded bilinear evaluation. -/
theorem nativeOperatorGL_smooth_evaluation (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff ((IA).prod IV) IV ∞ (fun p : U × V => p.1.val p.2) := by
  letI := operatorGLChartedSpace b
  exact ((nativeOperatorGL_smooth_val b).comp contMDiff_fst).clm_apply contMDiff_snd

/-- The literal value action of actual invertible continuous linear
operators. A named instance avoids changing unrelated instances. -/
@[implicit_reducible]
def nativeOperatorGLEvaluationAction : MulAction U V where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem nativeOperatorGL_evaluation_contMDiffSMul (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    letI := nativeOperatorGLEvaluationAction (V := V)
    ContMDiffSMul IA IV ∞ U V := by
  letI := operatorGLChartedSpace b
  letI := nativeOperatorGLEvaluationAction (V := V)
  exact ⟨nativeOperatorGL_smooth_evaluation b⟩

#print axioms nativeOperatorGL_smooth_val
#print axioms nativeOperatorGL_smooth_mul
#print axioms nativeOperatorGL_smooth_inv
#print axioms nativeOperatorGL_lieGroup
#print axioms nativeOperatorGL_smooth_evaluation
#print axioms nativeOperatorGLEvaluationAction
#print axioms nativeOperatorGL_evaluation_contMDiffSMul
end CannasHarness.Chapter21ActualRealOperatorGLLieGroup
