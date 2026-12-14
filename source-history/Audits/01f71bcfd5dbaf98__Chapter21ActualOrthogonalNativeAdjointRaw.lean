import CannasHarness.Chapter21ActualOrthogonalNativeAdjoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.RawChapter21ActualOrthogonalNativeAdjoint
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalExponential
open CannasHarness.Chapter21ActualOrthogonalNativeAdjoint
attribute [local instance] nativeOrthogonalChartedSpace

theorem literalNativeConjugationTangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ↥(Matrix.orthogonalGroup ι ℝ)) (X : GramSkew (ι := ι)) :
    ((mfderiv 𝓘(ℝ,GramSkew (ι := ι)) 𝓘(ℝ,GramSkew (ι := ι))
      (fun h : ↥(Matrix.orthogonalGroup ι ℝ) => g * h * g⁻¹) 1 X :
      GramSkew (ι := ι))).val = g.val * X.val * (g⁻¹).val :=
  actualOrthogonalAdjoint_val g X

theorem literalNativePrintedAdjointCommutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : GramSkew (ι := ι)) :
    ((mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,GramSkew (ι := ι))
      (fun s : ℝ => actualOrthogonalAdjoint (actualOrthogonalExp X s) Y) 0 (1 : ℝ) :
      GramSkew (ι := ι))).val = X.val * Y.val - Y.val * X.val :=
  congrArg Subtype.val (actualOrthogonalAdjointExp_bracket X Y)

#print axioms literalNativeConjugationTangent
#print axioms literalNativePrintedAdjointCommutator
end CannasHarness.RawChapter21ActualOrthogonalNativeAdjoint
