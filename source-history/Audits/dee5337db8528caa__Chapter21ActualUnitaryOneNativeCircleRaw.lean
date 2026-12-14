import CannasHarness.Chapter21ActualUnitaryOneNativeCircle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix.Norms.Elementwise
namespace CannasHarness.RawChapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter21ActualUnitaryOneCircle
open CannasHarness.Chapter21ActualUnitaryOneNativeCircle
open CannasHarness.Chapter29LiteralBookSphereNativePhase (bookNativeUnitPhaseChartedSpace)

local instance : ChartedSpace (Matrix (Fin 1) (Fin 1) ℂ) (Matrix (Fin 1) (Fin 1) ℂ) :=
  chartedSpaceSelf _
local instance : ChartedSpace ℝ ↥(Matrix.unitaryGroup (Fin 1) ℂ) :=
  unitaryOneNativeChartedSpace
local instance : ChartedSpace ℝ (Metric.sphere (0 : ℂ) 1) :=
  bookNativeUnitPhaseChartedSpace

def literalMatrixCircleDiffeomorph : ↥(Matrix.unitaryGroup (Fin 1) ℂ) ≃ₘ⟮
    𝓘(ℝ,ℝ),𝓘(ℝ,ℝ)⟯ (Metric.sphere (0 : ℂ) 1) :=
  unitaryOneCircleDiffeomorph

theorem literalMatrixInclusionTest
    (f : ℝ → ↥(Matrix.unitaryGroup (Fin 1) ℂ)) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ f t ↔
      ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Matrix (Fin 1) (Fin 1) ℂ) ∞
        (fun r => (f r).val) t :=
  unitaryOne_contMDiffAt_iff_ambient

#print axioms literalMatrixCircleDiffeomorph
#print axioms literalMatrixInclusionTest
end CannasHarness.RawChapter21ActualUnitaryOneNativeCircle
