import CannasHarness.Chapter21ActualRealGLRepresentations

set_option autoImplicit false
set_option warningAsError true
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealGLRepresentationsRaw
open CannasHarness.Chapter21ActualRealMatrixAdjoint
open CannasHarness.Chapter21ActualRealGLLieGroup
open CannasHarness.Chapter21ActualRealGLCoadjointTrace
open CannasHarness.Chapter21ActualRealGLRepresentations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

theorem actualCompositionExercise (g h : G) :
    (literalGLAdjoint g).comp (literalGLAdjoint h) = literalGLAdjoint (g*h) ∧
    (literalGLCoadjoint g).comp (literalGLCoadjoint h) = literalGLCoadjoint (g*h) :=
  ⟨(actualGLAdjoint_mul g h).symm,(actualGLCoadjoint_mul g h).symm⟩

set_option backward.isDefEq.respectTransparency false in
theorem actualSmoothLeftDualAction :
    ContMDiff (𝓘(ℝ,M).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞
      (fun p : G × D => (actualGLCoadjointRepresentation p.1).val p.2) :=
  actualGLCoadjoint_joint_smooth

#print axioms actualCompositionExercise
#print axioms actualSmoothLeftDualAction
end CannasHarness.Chapter21ActualRealGLRepresentationsRaw
