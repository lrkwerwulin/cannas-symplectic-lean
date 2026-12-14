import CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientRange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
open CannasHarness
open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneNativeCircle Chapter21ActualUnitaryDeterminantSplit
  Chapter21ActualUnitaryDeterminantCoordinates Chapter21ActualUnitaryDeterminantOpenChart
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceAmbientRange
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "UM" => Matrix n n ℂ

theorem raw_actual_su_slice_ambient_matrix_tangent_exact (j : n) (g : UG)
    (hg : unitaryDet g = 1) {w : NativeDetKernel g}
    (hw : (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target) (X : UM) :
    X ∈ (fderiv ℝ
      (fun a : NativeDetKernel g => ((nativeDetOpenChart j g hg).symm (a, (0 : ℝ))).val) w).range ↔
      fderiv ℝ (fun P : UM => Pᴴ * P) ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ))).val X = 0 ∧
      fderiv ℝ (Matrix.det : UM → ℂ) ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ))).val X = 0 :=
  specialSliceMatrix_tangent_range_iff_polynomial j g hg hw X

#print axioms raw_actual_su_slice_ambient_matrix_tangent_exact
