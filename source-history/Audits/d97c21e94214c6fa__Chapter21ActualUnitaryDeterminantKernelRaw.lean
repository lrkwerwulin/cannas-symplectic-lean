import CannasHarness.Chapter21ActualUnitaryDeterminantKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Raw.Chapter21ActualUnitaryDeterminantKernel

open CannasHarness.Smooth.Ch26FullUnitary
open CannasHarness.Chapter21ActualUnitaryOneCircle
  CannasHarness.Chapter21ActualUnitaryOneNativeCircle
  CannasHarness.Chapter21ActualUnitaryDeterminantSplit
  CannasHarness.Chapter21ActualUnitaryDeterminantKernel

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

theorem literalSpecialCurveVelocity (j : n) (g : G) (v : K)
    (hg : g.val ∈ Matrix.specialUnitaryGroup n ℂ) :
    mfderiv IK IR (unitaryDet : G → U1) g v = 0 ↔
      ∃ c : ℝ → G, c 0 = g ∧ ContMDiffAt IR IK ∞ c 0 ∧
        (∀ t, (c t).val ∈ Matrix.specialUnitaryGroup n ℂ) ∧ mfderiv IR IK c 0 (1 : ℝ) = v :=
  determinant_kernel_iff_literal_SU_velocity j g v
    ((unitaryDet_eq_one_iff_special g).mpr hg)

#print axioms literalSpecialCurveVelocity
end CannasHarness.Raw.Chapter21ActualUnitaryDeterminantKernel
