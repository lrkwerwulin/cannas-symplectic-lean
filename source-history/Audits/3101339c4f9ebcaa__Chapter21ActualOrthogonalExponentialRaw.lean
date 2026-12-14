import CannasHarness.Chapter21ActualOrthogonalExponential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
namespace CannasHarness.RawChapter21ActualOrthogonalExponential
open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramAtlas
open CannasHarness.Chapter21ActualOrthogonalExponential
attribute [local instance] nativeOrthogonalChartedSpace

theorem literalClockDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : GramSkew (ι := ι)) (t : ℝ) :
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,GramSkew (ι := ι)) (actualOrthogonalExp X) t (1 : ℝ) :
      GramSkew (ι := ι)) = X :=
  actualOrthogonalExp_mfderiv_apply_one X t

theorem literalClockOrientationAndProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : GramSkew (ι := ι)) (s t : ℝ) :
    (actualOrthogonalExp X t : ↥(Matrix.orthogonalGroup ι ℝ)).val.det = 1 ∧
    actualOrthogonalExp X (s + t) = actualOrthogonalExp X s * actualOrthogonalExp X t :=
  ⟨actualOrthogonalExp_det X t,actualOrthogonalExp_add X s t⟩

#print axioms literalClockDerivative
#print axioms literalClockOrientationAndProduct
end CannasHarness.RawChapter21ActualOrthogonalExponential
