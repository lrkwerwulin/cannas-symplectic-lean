import CannasHarness.Chapter21ActualRealGLCoadjointTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.RawChapter21ActualRealGLCoadjointTrace
open CannasHarness.Chapter21ActualRealGLLieGroup
open CannasHarness.Chapter21ActualRealGLCoadjointTrace
attribute [local instance] nativeGLChartedSpace

theorem literalInversePairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : GL ι ℝ) (ξ : Matrix ι ι ℝ →L[ℝ] ℝ) (Y : Matrix ι ι ℝ) :
    literalGLCoadjoint g ξ Y = ξ ((g⁻¹ : GL ι ℝ).val * Y * g.val) :=
  literalGLCoadjoint_eval g ξ Y

theorem literalTraceConjugation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : GL ι ℝ) (A : Matrix ι ι ℝ) :
    literalGLCoadjoint g (actualGLTraceDual A) =
      actualGLTraceDual (g.val * A * (g⁻¹ : GL ι ℝ).val) := by
  rw [actualGLCoadjoint_trace_transport,literalGLAdjoint_eq_matrix]

#print axioms literalInversePairing
#print axioms literalTraceConjugation
end CannasHarness.RawChapter21ActualRealGLCoadjointTrace
