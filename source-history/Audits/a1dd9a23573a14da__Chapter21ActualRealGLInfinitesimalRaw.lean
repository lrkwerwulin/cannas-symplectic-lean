import CannasHarness.Chapter21ActualRealGLInfinitesimal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealGLInfinitesimalRaw
open CannasHarness.Chapter21ActualRealMatrixAdjoint
open CannasHarness.Chapter21ActualRealGLLieGroup
open CannasHarness.Chapter21ActualRealGLCoadjointTrace
open CannasHarness.Chapter21ActualRealGLInfinitesimal
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

private noncomputable def applyDualOperator (L : D →L[ℝ] D) (ξ : D) : D := L ξ

theorem actualNativeIdentityDualSign (X Y : M) (ξ : D) :
    applyDualOperator (mfderiv 𝓘(ℝ,M) 𝓘(ℝ,D →L[ℝ] D)
      (literalGLCoadjoint (ι := ι)) (1 : G) X) ξ Y =
      -ξ (X*Y-Y*X) := by
  rw [nativeGLCoadjoint_mfderiv_identity]
  exact nativeGLCoAdGenerator_eval X ξ Y

theorem actualNativeIdentityTraceSign (X A : M) :
    applyDualOperator (mfderiv 𝓘(ℝ,M) 𝓘(ℝ,D →L[ℝ] D)
      (literalGLCoadjoint (ι := ι)) (1 : G) X)
      (actualGLTraceDual A) = actualGLTraceDual (X*A-A*X) := by
  rw [nativeGLCoadjoint_mfderiv_identity]
  exact nativeGLCoadjoint_trace_generator X A

#print axioms actualNativeIdentityDualSign
#print axioms actualNativeIdentityTraceSign
end CannasHarness.Chapter21ActualRealGLInfinitesimalRaw
