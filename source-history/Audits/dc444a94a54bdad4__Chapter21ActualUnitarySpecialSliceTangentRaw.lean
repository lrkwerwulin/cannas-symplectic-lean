import CannasHarness.Chapter21ActualUnitarySpecialSliceTangent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set
open scoped Manifold ContDiff Matrix.Norms.Operator
open CannasHarness
open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantCoordinates
  Chapter21ActualUnitaryDeterminantOpenChart Chapter21ActualUnitarySpecialSlice
  Chapter21ActualUnitarySpecialSliceTangent
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UK" => URealSkew n
local notation "UG" => Matrix.unitaryGroup n ℂ

theorem raw_actual_special_unitary_differential_signed (j : n)
    (g : UG) (hg : unitaryDet g = 1) {w : NativeDetKernel g}
    (hw : (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target) (v : NativeDetKernel g) :
    letI : ChartedSpace (NativeDetKernel g) (NativeDetKernel g) :=
      chartedSpaceSelf (NativeDetKernel g)
    mfderiv 𝓘(ℝ,UK) 𝓘(ℝ,NativeDetKernel g × ℝ) (nativeDetOpenChart j g hg)
      ((nativeDetOpenChart j g hg).symm (w,0))
        (mfderiv 𝓘(ℝ,NativeDetKernel g) 𝓘(ℝ,UK)
          (fun a => (nativeDetOpenChart j g hg).symm (a, (0 : ℝ))) w v) = (v,0) :=
  DFunLike.congr_fun (specialSliceTangent_exact j g hg hw).1 v

theorem raw_actual_special_unitary_differential_range (j : n)
    (g : UG) (hg : unitaryDet g = 1) {w : NativeDetKernel g}
    (hw : (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target) :
    letI : ChartedSpace (NativeDetKernel g) (NativeDetKernel g) :=
      chartedSpaceSelf (NativeDetKernel g)
    (mfderiv 𝓘(ℝ,NativeDetKernel g) 𝓘(ℝ,UK)
      (fun a => (nativeDetOpenChart j g hg).symm (a, (0 : ℝ))) w).range =
    (mfderiv 𝓘(ℝ,UK) 𝓘(ℝ,ℝ) (unitaryDet : UG → U1)
      ((nativeDetOpenChart j g hg).symm (w,0))).ker :=
  (specialSliceTangent_exact j g hg hw).2

#print axioms raw_actual_special_unitary_differential_signed
#print axioms raw_actual_special_unitary_differential_range
