import CannasHarness.Chapter21ActualUnitarySpecialSliceOverlapTangent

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
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceTangent
  Chapter21ActualUnitarySpecialSliceOverlap Chapter21ActualUnitarySpecialSliceOverlapTangent
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "UK" => URealSkew n

theorem raw_actual_su_mixed_pivot_deriv_first (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) (v : NativeDetKernel g) :
    letI : ChartedSpace (NativeDetKernel g) (NativeDetKernel g) :=
      chartedSpaceSelf (NativeDetKernel g)
    fderiv ℝ (fun x : NativeDetKernel g =>
      (nativeDetOpenChart k h hh ((nativeDetOpenChart j g hg).symm (x, (0 : ℝ)))).1) w v =
      (mfderiv 𝓘(ℝ,UK) 𝓘(ℝ,NativeDetKernel h × ℝ) (nativeDetOpenChart k h hh)
        ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ)))
        (mfderiv 𝓘(ℝ,NativeDetKernel g) 𝓘(ℝ,UK)
          (fun x => (nativeDetOpenChart j g hg).symm (x, (0 : ℝ))) w v)).1 :=
  specialSliceTransitionDeriv_first j k g h hg hh hw v

theorem raw_actual_su_mixed_pivot_deriv_signed_readout (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) (v : NativeDetKernel g) :
    letI : ChartedSpace (NativeDetKernel g) (NativeDetKernel g) :=
      chartedSpaceSelf (NativeDetKernel g)
    mfderiv 𝓘(ℝ,UK) 𝓘(ℝ,NativeDetKernel h × ℝ) (nativeDetOpenChart k h hh)
      ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ)))
      (mfderiv 𝓘(ℝ,NativeDetKernel g) 𝓘(ℝ,UK)
        (fun x => (nativeDetOpenChart j g hg).symm (x, (0 : ℝ))) w v) =
      (fderiv ℝ (specialSliceTransition j k g h hg hh) w v, 0) :=
  DFunLike.congr_fun (specialSliceTransitionDeriv_ambient_readout j k g h hg hh hw) v

#print axioms raw_actual_su_mixed_pivot_deriv_first
#print axioms raw_actual_su_mixed_pivot_deriv_signed_readout
