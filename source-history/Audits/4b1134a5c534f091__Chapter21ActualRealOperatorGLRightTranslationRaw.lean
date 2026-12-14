import CannasHarness.Chapter21ActualRealOperatorGLRightTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Module
open scoped Manifold ContDiff
open CannasHarness.Chapter21ActualRealOperatorGL
open CannasHarness.Chapter21ActualRealOperatorGLRightTranslation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "UG" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)

theorem raw_actual_gl_right_diffeomorph_reverse (b : Basis ι ℝ V) (g h : UG) :
    letI := operatorGLChartedSpace b
    (actualRightTranslation b h).trans (actualRightTranslation b g) =
      actualRightTranslation b (h * g) :=
  actualRightTranslation_comp b g h

theorem raw_actual_gl_right_differential (b : Basis ι ℝ V) (g h : UG) (X : A) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (fun u : UG => u * g) h X = X * g.val :=
  DFunLike.congr_fun (actualRightTranslation_mfderiv b g h) X

#print axioms raw_actual_gl_right_diffeomorph_reverse
#print axioms raw_actual_gl_right_differential
