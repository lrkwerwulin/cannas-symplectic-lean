import CannasHarness.Chapter21ActualUnitaryDeterminantOpenChart

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Raw.Chapter21ActualUnitaryDeterminantOpenChart

open CannasHarness.Smooth.Ch26FullUnitary
open CannasHarness.Chapter21ActualUnitaryOneCircle
  CannasHarness.Chapter21ActualUnitaryOneNativeCircle
  CannasHarness.Chapter21ActualUnitaryDeterminantSplit
  CannasHarness.Chapter21ActualUnitaryDeterminantCoordinates
  CannasHarness.Chapter21ActualUnitaryDeterminantOpenChart

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

theorem literalOpenChart (j : n) (g : UG) (hg : unitaryDet g = 1) :
    g ∈ (nativeDetOpenChart j g hg).source ∧
      IsOpen (nativeDetOpenChart j g hg).source ∧
      IsOpen (nativeDetOpenChart j g hg).target ∧
      ContMDiffOn 𝓘(ℝ,NativeDetKernel g × ℝ) IK ∞
        (nativeDetOpenChart j g hg).symm (nativeDetOpenChart j g hg).target :=
  ⟨nativeDetOpenChart_center j g hg, (nativeDetOpenChart j g hg).open_source,
    (nativeDetOpenChart j g hg).open_target, nativeDetOpenChart_inverse_smoothOn j g hg⟩

theorem literalSpecialSlice (j : n) (g : UG) (hg : unitaryDet g = 1) {q : UG}
    (hq : q ∈ (nativeDetOpenChart j g hg).source) :
    (nativeDetOpenChart j g hg q).2 = 0 ↔ (q.val).det = 1 := by
  rw [nativeDetOpenChart_snd_zero_iff_special j g hg hq, Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨And.right, fun h => ⟨q.property, h⟩⟩

#print axioms literalOpenChart
#print axioms literalSpecialSlice
end CannasHarness.Raw.Chapter21ActualUnitaryDeterminantOpenChart
