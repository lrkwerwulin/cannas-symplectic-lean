import CannasHarness.Chapter21ActualRealOperatorGLAdjoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLAdjointRaw
open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLAdjoint
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "U" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,V →L[ℝ] V)

theorem actualOperatorTangentAtUnit (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    (actualOperatorGL_tangentVal b (1 : U)).toContinuousLinearMap =
      mfderiv IA IA ((↑) : U → (V →L[ℝ] V)) (1 : U) :=
  actualOperatorGL_tangentVal_is_mfderiv b 1

theorem actualOperatorConjugationDerivativeAtUnit
    (b : Basis ι ℝ V) (g : U) (X : V →L[ℝ] V) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (nativeOperatorConjugation g) (1 : U) X = g.val * X * (g⁻¹ : U).val :=
  actualNativeOperatorAdjoint_apply b g X

#print axioms actualOperatorTangentAtUnit
#print axioms actualOperatorConjugationDerivativeAtUnit
end CannasHarness.Chapter21ActualRealOperatorGLAdjointRaw
