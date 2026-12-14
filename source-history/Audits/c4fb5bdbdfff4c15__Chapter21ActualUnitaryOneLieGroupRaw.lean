import CannasHarness.Chapter21ActualUnitaryOneLieGroup

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ComplexConjugate
namespace CannasHarness.RawChapter21ActualUnitaryOneLieGroup
open CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter21ActualUnitaryOneLieGroup

local instance : ChartedSpace ℝ ↥(Matrix.unitaryGroup (Fin 1) ℂ) :=
  unitaryOneNativeChartedSpace
local instance : ChartedSpace ℝ (Metric.sphere (0 : ℂ) 1) :=
  CannasHarness.Chapter29LiteralBookSphereNativePhase.bookNativeUnitPhaseChartedSpace

theorem literalMatrixLieGroup :
    LieGroup 𝓘(ℝ,ℝ) ∞ ↥(Matrix.unitaryGroup (Fin 1) ℂ) :=
  actualUnitaryOneLieGroup

theorem literalSmoothDiffeomorphRespectsOperations
    (A B : ↥(Matrix.unitaryGroup (Fin 1) ℂ)) :
    (unitaryOneCircleDiffeomorph (A * B)).val =
      (unitaryOneCircleDiffeomorph A).val * (unitaryOneCircleDiffeomorph B).val
    ∧ (unitaryOneCircleDiffeomorph A⁻¹).val = conj (unitaryOneCircleDiffeomorph A).val :=
  ⟨congrArg Subtype.val (unitaryOneCircleDiffeomorph_mul A B),
    congrArg Subtype.val (unitaryOneCircleDiffeomorph_inv A)⟩

#print axioms literalMatrixLieGroup
#print axioms literalSmoothDiffeomorphRespectsOperations
end CannasHarness.RawChapter21ActualUnitaryOneLieGroup
