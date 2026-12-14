import CannasHarness.Chapter25ActualRectangularCurvatureTrace

/-! Exact raw audit of the original reduction and scalar sign, using
arbitrary actual tangent lifts, not a substituted positive tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent
open CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTrace

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "IM" => (𝓘(ℝ,M))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

theorem literal_trace_original_reduction (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    Matrix.trace (actualRectangularCurvatureAtChart C x ![u,v]) / (2 * Complex.I) =
      ((actualRowQuotientPointwiseTwoForm (actualRowOrbitProject (C.symm x))
        ![actualRowQuotientDifferential (C.symm x) u,actualRowQuotientDifferential (C.symm x) v]) : ℂ) :=
  actualRectangularCurvature_trace_reduced C hC x u v hx

theorem literal_real_trace_original_reduction (C : OpenPartialHomeomorph Z M)
    (hC : C ∈ maximalAtlas IM ∞ Z) (x u v : M) (hx : x ∈ C.target) :
    (Matrix.trace (actualRectangularCurvatureAtChart C x ![u,v])).im / 2 =
      actualRowQuotientPointwiseTwoForm (actualRowOrbitProject (C.symm x))
        ![actualRowQuotientDifferential (C.symm x) u,actualRowQuotientDifferential (C.symm x) v] :=
  actualRectangularCurvature_half_im_reduced C hC x u v hx

#print axioms literal_trace_original_reduction
#print axioms literal_real_trace_original_reduction
end CannasHarness.Smooth.Chapter25ActualRectangularCurvatureTraceRaw
