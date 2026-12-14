import CannasHarness.Chapter21ActualRealOperatorGLLieGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLLieGroupRaw
open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLLieGroup
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "U" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,V →L[ℝ] V)

theorem actualBasisIndependentOperatorsLieGroup (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    LieGroup IA ∞ U :=
  nativeOperatorGL_lieGroup b

theorem actualOperatorActionSmooth (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    letI := nativeOperatorGLEvaluationAction (V := V)
    ContMDiffSMul IA 𝓘(ℝ,V) ∞ U V :=
  nativeOperatorGL_evaluation_contMDiffSMul b

#print axioms actualBasisIndependentOperatorsLieGroup
#print axioms actualOperatorActionSmooth
end CannasHarness.Chapter21ActualRealOperatorGLLieGroupRaw
