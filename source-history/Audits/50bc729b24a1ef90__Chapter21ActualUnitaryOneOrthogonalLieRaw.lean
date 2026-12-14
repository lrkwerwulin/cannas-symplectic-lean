import CannasHarness.Chapter21ActualUnitaryOneOrthogonalLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.RawChapter21ActualUnitaryOneOrthogonalLie
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram
open CannasHarness.Chapter21ActualUnitaryOneOrthogonalLie

attribute [local instance] positiveOrthogonalTwoGroupChartedSpace

theorem literalInheritedPositiveGramLieGroup :
    LieGroup 𝓘(ℝ,GramModel2) ∞ ↥positiveOrthogonalTwoGroup :=
  positiveOrthogonalTwoGroup_lieGroup

def literalStockMatrixGroupEquiv :
    ↥(Matrix.unitaryGroup (Fin 1) ℂ) ≃* ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
  unitaryOneStockSO2MulEquiv

theorem literalStockMatrixGroupEquiv_val (A : ↥(Matrix.unitaryGroup (Fin 1) ℂ)) :
    (literalStockMatrixGroupEquiv A).val =
      !![(entry A.val).re,-(entry A.val).im;(entry A.val).im,(entry A.val).re] :=
  unitaryOneStockSO2MulEquiv_matrix A

#print axioms literalInheritedPositiveGramLieGroup
#print axioms literalStockMatrixGroupEquiv
#print axioms literalStockMatrixGroupEquiv_val
end CannasHarness.RawChapter21ActualUnitaryOneOrthogonalLie
