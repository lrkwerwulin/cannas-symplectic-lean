import CannasHarness.Chapter21ActualUnitarySpecialSliceOverlapDerivInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set
open scoped Manifold ContDiff Matrix.Norms.Operator
open CannasHarness
open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneNativeCircle Chapter21ActualUnitaryDeterminantSplit
  Chapter21ActualUnitaryDeterminantCoordinates Chapter21ActualUnitaryDeterminantOpenChart
  Chapter21ActualUnitarySpecialSlice
  Chapter21ActualUnitarySpecialSliceOverlap Chapter21ActualUnitarySpecialSliceOverlapDerivInverse
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "UK" => URealSkew n

theorem raw_actual_su_mixed_pivot_deriv_inverse (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    (fderiv ℝ (fun x : NativeDetKernel h =>
      (nativeDetOpenChart j g hg ((nativeDetOpenChart k h hh).symm (x, (0 : ℝ)))).1)
      ((nativeDetOpenChart k h hh ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ)))).1)).comp
      (fderiv ℝ (fun x : NativeDetKernel g =>
        (nativeDetOpenChart k h hh ((nativeDetOpenChart j g hg).symm (x, (0 : ℝ)))).1) w) =
        ContinuousLinearMap.id ℝ (NativeDetKernel g) ∧
    (fderiv ℝ (specialSliceTransition j k g h hg hh) w).comp
      (fderiv ℝ (specialSliceTransition k j h g hh hg) (specialSliceTransition j k g h hg hh w)) =
        ContinuousLinearMap.id ℝ (NativeDetKernel h) :=
  ⟨trueSpecialSliceDeriv_leftInverse j k g h hg hh hw,
    trueSpecialSliceDeriv_rightInverse j k g h hg hh hw⟩

#print axioms raw_actual_su_mixed_pivot_deriv_inverse
