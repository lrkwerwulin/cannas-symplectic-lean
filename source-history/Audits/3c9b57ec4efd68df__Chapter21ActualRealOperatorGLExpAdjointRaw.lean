import CannasHarness.Chapter21ActualRealOperatorGLExpAdjoint

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLExpAdjointRaw

open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLAdjoint
  Chapter21ActualRealOperatorGLExpAdjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V

theorem actualOriginalOperatorCommutator (b : Basis ι ℝ V) (X Y : A) :
    HasDerivAt (fun t : ℝ => actualNativeOperatorAdjoint b (nativeOperatorExp X t) Y)
      (X*Y-Y*X) 0 :=
  nativeOperatorAdjoint_exp_printed_commutator b X Y

theorem actualOperatorExponentialStartsWithItsTrueGenerator (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,A) (nativeOperatorExp X) 0 (1 : ℝ) : A) = X :=
  nativeOperatorExp_at_unit_velocity b X

#print axioms actualOriginalOperatorCommutator
#print axioms actualOperatorExponentialStartsWithItsTrueGenerator
end CannasHarness.Chapter21ActualRealOperatorGLExpAdjointRaw
