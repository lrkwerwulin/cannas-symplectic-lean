import CannasHarness.Chapter21ActualUnitarySpecialSlice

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
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem raw_actual_special_unitary_homeomorph (j : n) (g : Matrix.unitaryGroup n ℂ)
    (hg : unitaryDet g = 1) :
    Nonempty (↥{s : Matrix.specialUnitaryGroup n ℂ |
      specialToUnitary s ∈ (nativeDetOpenChart j g hg).source} ≃ₜ
      ↥{w : NativeDetKernel g | (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target}) :=
  ⟨specialSliceHomeomorph j g hg⟩

theorem raw_actual_special_unitary_inclusion (j : n) (g : Matrix.unitaryGroup n ℂ)
    (hg : unitaryDet g = 1) :
    letI : ChartedSpace (NativeDetKernel g) (NativeDetKernel g) :=
      chartedSpaceSelf (NativeDetKernel g)
    ContMDiffOn 𝓘(ℝ,NativeDetKernel g) 𝓘(ℝ,URealSkew n) ∞
      (fun w => (nativeDetOpenChart j g hg).symm (w, (0 : ℝ)))
      {w | (w, (0 : ℝ)) ∈ (nativeDetOpenChart j g hg).target} :=
  specialSliceParam_contMDiffOn j g hg

#print axioms raw_actual_special_unitary_homeomorph
#print axioms raw_actual_special_unitary_inclusion
