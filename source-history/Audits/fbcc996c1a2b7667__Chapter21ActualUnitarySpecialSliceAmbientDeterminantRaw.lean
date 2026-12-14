import CannasHarness.Chapter21ActualUnitarySpecialSliceAmbientDeterminant

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open CannasHarness
open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantCoordinates
  Chapter21ActualUnitaryDeterminantOpenChart Chapter21ActualUnitarySpecialSlice
  Chapter21ActualUnitarySpecialSliceAmbientDeterminant
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "UM" => Matrix n n ℂ
local notation "UK" => URealSkew n

theorem raw_native_unitary_det_is_ambient (q : UG) (v : UK) :
    mfderiv 𝓘(ℝ,UK) 𝓘(ℝ,ℝ) (unitaryDet : UG → U1) q v = 0 ↔
      fderiv ℝ (Matrix.det : UM → ℂ) q.val
        (mfderiv 𝓘(ℝ,UK) 𝓘(ℝ,UM) (fun z : UG => z.val) q v) = 0 :=
  nativeUnitaryDet_tangent_kernel_iff q v

theorem raw_native_special_slice_ambient_det_zero (j : n) (g : UG) (hg : unitaryDet g = 1)
    {w : NativeDetKernel g} (hw : (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target)
    (v : NativeDetKernel g) :
    fderiv ℝ (Matrix.det : UM → ℂ) ((nativeDetOpenChart j g hg).symm (w, (0 : ℝ))).val
      (fderiv ℝ
        (fun a : NativeDetKernel g => ((nativeDetOpenChart j g hg).symm (a, (0 : ℝ))).val) w v) = 0 :=
  specialSliceMatrix_tangent_det_zero j g hg hw v

#print axioms raw_native_unitary_det_is_ambient
#print axioms raw_native_special_slice_ambient_det_zero
