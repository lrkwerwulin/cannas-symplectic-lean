import CannasHarness.Chapter21ActualRealOperatorGLRightBracket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Module
open scoped Manifold ContDiff
open CannasHarness.Chapter21ActualRealOperatorGL
  CannasHarness.Chapter21ActualRealOperatorGLRightBracket

namespace Chapter21ActualRealOperatorGLRightBracketRaw

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "UG" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)

theorem derivative_defined_right_fields_bracket (b : Basis ι ℝ V) (X Y : A) (g : UG) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA
      (fun h : UG => mfderiv IA IA (fun a : UG => a * h) (1 : UG) X)
      (fun h : UG => mfderiv IA IA (fun a : UG => a * h) (1 : UG) Y) g =
      (Y * X - X * Y) * g.val := by
  letI := operatorGLChartedSpace b
  change VectorField.mlieBracket IA
      (CannasHarness.Chapter21ActualRealOperatorGLRightTranslation.actualRightField b X)
      (CannasHarness.Chapter21ActualRealOperatorGLRightTranslation.actualRightField b Y) g =
      (Y * X - X * Y) * g.val
  rw [actualRightField_mlieBracket,
    CannasHarness.Chapter21ActualRealOperatorGLRightTranslation.actualRightField_apply]

#print axioms derivative_defined_right_fields_bracket
end Chapter21ActualRealOperatorGLRightBracketRaw
