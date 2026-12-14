import CannasHarness.Chapter21ActualUnitarySpecialSliceOverlap

/-!
The Fréchet differentials of two actual native determinant-zero
slice transitions are exact mutual inverses on the genuine overlap.
This uses only the verified native transition and its reverse,
without installing or comparing any global SU(n) atlas.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Function Filter Set
open scoped Topology Manifold ContDiff Matrix.Norms.Operator

namespace CannasHarness.Chapter21ActualUnitarySpecialSliceOverlapDerivInverse

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneNativeCircle Chapter21ActualUnitaryDeterminantSplit
  Chapter21ActualUnitaryDeterminantCoordinates Chapter21ActualUnitaryDeterminantOpenChart
  Chapter21ActualUnitarySpecialSlice Chapter21ActualUnitarySpecialSliceOverlap

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

/-- The reverse differential at the actual image is the literal
left inverse, by the true open-domain equality of the coordinates. -/
theorem trueSpecialSliceDeriv_leftInverse (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    (fderiv ℝ (specialSliceTransition k j h g hh hg) (specialSliceTransition j k g h hg hh w)).comp
      (fderiv ℝ (specialSliceTransition j k g h hg hh) w) =
        ContinuousLinearMap.id ℝ (NativeDetKernel g) := by
  let T : NativeDetKernel g → NativeDetKernel h := specialSliceTransition j k g h hg hh
  let R : NativeDetKernel h → NativeDetKernel g := specialSliceTransition k j h g hh hg
  have hy : T w ∈ specialSliceOverlap k j h g hh hg :=
    specialSliceTransition_maps j k g h hg hh hw
  have hfw : DifferentiableAt ℝ T w :=
    ((specialSliceTransition_contDiffOn j k g h hg hh).contDiffAt
      ((specialSliceOverlap_open j k g h hg hh).mem_nhds hw)).differentiableAt (by simp)
  have hrv : DifferentiableAt ℝ R (T w) :=
    ((specialSliceTransition_contDiffOn k j h g hh hg).contDiffAt
      ((specialSliceOverlap_open k j h g hh hg).mem_nhds hy)).differentiableAt (by simp)
  have hev : R ∘ T =ᶠ[𝓝 w] id := by
    filter_upwards [(specialSliceOverlap_open j k g h hg hh).mem_nhds hw] with x hx
    exact specialSliceTransition_leftInv j k g h hg hh hx
  let F := NativeDetKernel g
  let E := NativeDetKernel h
  have hc : fderiv ℝ (R ∘ T) w = (fderiv ℝ R (T w)).comp (fderiv ℝ T w) :=
    fderiv_comp (𝕜 := ℝ) (E := F) (F := E) (G := F) (f := T) (g := R) w hrv hfw
  have he : fderiv ℝ (R ∘ T) w = fderiv ℝ (id : F → F) w :=
    Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev
  exact hc.symm.trans (he.trans fderiv_id)

/-- The other-order inverse is evaluated at the same actual
original point (the reverse transition's true image is w). -/
theorem trueSpecialSliceDeriv_rightInverse (j k : n) (g h : UG)
    (hg : unitaryDet g = 1) (hh : unitaryDet h = 1) {w : NativeDetKernel g}
    (hw : w ∈ specialSliceOverlap j k g h hg hh) :
    (fderiv ℝ (specialSliceTransition j k g h hg hh) w).comp
      (fderiv ℝ (specialSliceTransition k j h g hh hg) (specialSliceTransition j k g h hg hh w)) =
        ContinuousLinearMap.id ℝ (NativeDetKernel h) := by
  let y := specialSliceTransition j k g h hg hh w
  have hy : y ∈ specialSliceOverlap k j h g hh hg :=
    specialSliceTransition_maps j k g h hg hh hw
  have hback : specialSliceTransition k j h g hh hg y = w :=
    specialSliceTransition_leftInv j k g h hg hh hw
  have hr := trueSpecialSliceDeriv_leftInverse k j h g hh hg hy
  rwa [hback] at hr

#print axioms trueSpecialSliceDeriv_leftInverse
#print axioms trueSpecialSliceDeriv_rightInverse
end CannasHarness.Chapter21ActualUnitarySpecialSliceOverlapDerivInverse
