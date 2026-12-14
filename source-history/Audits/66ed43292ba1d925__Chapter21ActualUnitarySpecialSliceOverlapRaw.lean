import CannasHarness.Chapter21ActualUnitarySpecialSliceOverlap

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
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceOverlap
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ

theorem raw_actual_su_mixed_pivot_transition_smooth (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) :
    ContDiffOn ℝ ∞
      (fun w : NativeDetKernel g =>
        (nativeDetOpenChart k h hh ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ)))).1)
      {w : NativeDetKernel g | (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target ∧
        (nativeDetOpenChart j g hg).symm (w, (0 : ℝ)) ∈ (nativeDetOpenChart k h hh).source} :=
  specialSliceTransition_contDiffOn j k g h hg hh

theorem raw_actual_su_mixed_pivot_inverse_same_original (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw₁ : (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target)
    (hw₂ : (nativeDetOpenChart j g hg).symm (w, (0 : ℝ)) ∈ (nativeDetOpenChart k h hh).source) :
    (nativeDetOpenChart k h hh).symm
      ((nativeDetOpenChart k h hh ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ)))).1, 0) =
      (nativeDetOpenChart j g hg).symm (w, (0 : ℝ)) :=
  specialSliceTransition_representative j k g h hg hh ⟨hw₁, hw₂⟩

#print axioms raw_actual_su_mixed_pivot_transition_smooth
#print axioms raw_actual_su_mixed_pivot_inverse_same_original
