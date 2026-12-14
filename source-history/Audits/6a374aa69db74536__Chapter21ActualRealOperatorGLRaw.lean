import CannasHarness.Chapter21ActualRealOperatorGL

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
open Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLRaw
open Chapter21ActualRealMatrixAdjoint Chapter21ActualRealGLLieGroup Chapter21ActualRealOperatorGL
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

theorem actualOperatorTopologyAndBasisComparison (b : Basis ι ℝ V) :
    (inferInstance : TopologicalSpace ((V →L[ℝ] V)ˣ)) =
      TopologicalSpace.induced
        (((↑) : ((V →L[ℝ] V)ˣ) → (V →L[ℝ] V))) (inferInstance : TopologicalSpace (V →L[ℝ] V)) :=
  operatorUnits_stockTopology_eq_induced b

theorem actualOperatorCoordinateFormula (b : Basis ι ℝ V)
    (g : (V →L[ℝ] V)ˣ) (i j : ι) :
    ((operatorMatrixUnits b g).val) i j = b.repr (g.val (b j)) i := by
  rw [operatorMatrixUnits_val]
  exact operatorMatrixAlg_entry b g.val i j

#print axioms actualOperatorTopologyAndBasisComparison
#print axioms actualOperatorCoordinateFormula
end CannasHarness.Chapter21ActualRealOperatorGLRaw
