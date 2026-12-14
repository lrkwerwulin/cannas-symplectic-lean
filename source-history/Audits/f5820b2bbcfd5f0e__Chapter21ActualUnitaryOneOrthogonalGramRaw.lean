import CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.RawChapter21ActualUnitaryOneOrthogonalGram
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualUnitaryOneOrthogonalGram

attribute [local instance] unitaryOneNativeChartedSpace nativeOrthogonalChartedSpace

def literalUnitaryToOriginalPositiveGramSheet :
    ↥(Matrix.unitaryGroup (Fin 1) ℂ) ≃ₘ⟮𝓘(ℝ,ℝ),𝓘(ℝ,GramModel2)⟯ positiveOrthogonalTwo :=
  unitaryOnePositiveOrthogonalDiffeomorph

theorem literalRealificationMatrixAndSign (A : ↥(Matrix.unitaryGroup (Fin 1) ℂ)) :
    let R := literalUnitaryToOriginalPositiveGramSheet A
    R.val.val = !![(entry A.val).re, -(entry A.val).im; (entry A.val).im,(entry A.val).re]
    ∧ R.val.val.det = 1 :=
  ⟨unitaryOneRealification_matrix A,(literalUnitaryToOriginalPositiveGramSheet A).property⟩

#print axioms literalUnitaryToOriginalPositiveGramSheet
#print axioms literalRealificationMatrixAndSign
end CannasHarness.RawChapter21ActualUnitaryOneOrthogonalGram
