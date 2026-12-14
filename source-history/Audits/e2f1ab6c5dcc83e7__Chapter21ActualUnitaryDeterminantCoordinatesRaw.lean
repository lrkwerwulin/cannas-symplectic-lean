import CannasHarness.Chapter21ActualUnitaryDeterminantCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Raw.Chapter21ActualUnitaryDeterminantCoordinates

open CannasHarness.Smooth.Ch26FullUnitary
open CannasHarness.Chapter21ActualUnitaryOneCircle
  CannasHarness.Chapter21ActualUnitaryOneNativeCircle
  CannasHarness.Chapter21ActualUnitaryDeterminantSplit
  CannasHarness.Chapter21ActualUnitaryDeterminantCoordinates

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

theorem literalDetCutDerivative (g : G) :
    fderiv ℝ (fun u : K => extChartAt IR (unitaryDet g)
      (unitaryDet ((extChartAt IK g).symm u))) (extChartAt IK g g) =
      (mfderiv IK IR (unitaryDet : G → U1) g : K →L[ℝ] ℝ) :=
  nativeDetCutCoordinate_fderiv g

theorem literalDetCoordinateSnd (j : n) (g : G) (hg : unitaryDet g = 1) (v : K) :
    (fderiv ℝ (nativeDetCoordinates j g hg) (extChartAt IK g g) v).2 =
      mfderiv IK IR (unitaryDet : G → U1) g v := by
  rw [(nativeDetCoordinates_hasFDerivAt j g hg).fderiv]
  rfl

#print axioms literalDetCutDerivative
#print axioms literalDetCoordinateSnd
end CannasHarness.Raw.Chapter21ActualUnitaryDeterminantCoordinates
