import CannasHarness.Chapter21ActualUnitaryDeterminantSplit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open scoped ContDiff Manifold Matrix.Norms.Operator
namespace CannasHarness.Raw.Chapter21ActualUnitaryDeterminantSplit

open CannasHarness.Smooth.Ch26FullUnitary
open CannasHarness.Chapter21ActualUnitaryOneCircle
  CannasHarness.Chapter21ActualUnitaryOneNativeCircle
  CannasHarness.Chapter21ActualUnitaryDeterminantSplit

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "IK" => 𝓘(ℝ,URealSkew n)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

theorem literalDetAndKernel (g : G) :
    entry (unitaryDet g).val = g.val.det ∧
      (unitaryDet g = 1 ↔ g.val ∈ Matrix.specialUnitaryGroup n ℂ) :=
  ⟨unitaryDet_entry g, unitaryDet_eq_one_iff_special g⟩

theorem literalSplitDerivative (j : n) (g : G) (v : ℝ) :
    (mfderiv IK IR (unitaryDet : G → U1) g)
      (mfderiv IR IK (detSectionThrough j g) (unitaryDet g) v) = v :=
  DFunLike.congr_fun (unitaryDet_mfderiv_split j g) v

#print axioms literalDetAndKernel
#print axioms literalSplitDerivative
end CannasHarness.Raw.Chapter21ActualUnitaryDeterminantSplit
