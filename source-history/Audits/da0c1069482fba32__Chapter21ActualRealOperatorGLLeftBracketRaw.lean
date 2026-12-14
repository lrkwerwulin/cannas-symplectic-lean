import CannasHarness.Chapter21ActualRealOperatorGLLeftBracket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Module
open scoped Manifold ContDiff
namespace CannasHarness.Raw.Chapter21ActualRealOperatorGLLeftBracket

open CannasHarness.Chapter21ActualRealOperatorGL
  CannasHarness.Chapter21ActualRealOperatorGLAdjoint
  CannasHarness.Chapter21ActualRealOperatorGLExpAdjoint
  CannasHarness.Chapter21ActualRealOperatorGLLeftBracket

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "U" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)

theorem literalBracket (b : Basis ι ℝ V) (X Y : A) (g : U) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA (fun h : U => h.val * X) (fun h : U => h.val * Y) g =
      g.val * (X * Y - Y * X) := by
  letI := operatorGLChartedSpace b
  rw [show (fun h : U => h.val * X) = actualLeftField b X from
    funext fun h => (actualLeftField_apply b X h).symm,
    show (fun h : U => h.val * Y) = actualLeftField b Y from
    funext fun h => (actualLeftField_apply b Y h).symm,
    actualLeftField_mlieBracket b, actualLeftField_apply, actualOperatorBracket_apply]

theorem literalIdentityAndTimeDerivative (b : Basis ι ℝ V) (X Y : A) :
    letI := operatorGLChartedSpace b
    HasDerivAt (fun t : ℝ => actualNativeOperatorAdjoint b (nativeOperatorExp X t) Y)
      (VectorField.mlieBracket IA (fun h : U => h.val * X) (fun h : U => h.val * Y) (1 : U)) 0 := by
  letI := operatorGLChartedSpace b
  rw [show (fun h : U => h.val * X) = actualLeftField b X from
    funext fun h => (actualLeftField_apply b X h).symm,
    show (fun h : U => h.val * Y) = actualLeftField b Y from
    funext fun h => (actualLeftField_apply b Y h).symm]
  exact actualLeftField_mlieBracket_is_exp_ad_derivative b X Y

#print axioms literalBracket
#print axioms literalIdentityAndTimeDerivative
end CannasHarness.Raw.Chapter21ActualRealOperatorGLLeftBracket
