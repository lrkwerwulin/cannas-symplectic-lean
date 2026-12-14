import CannasHarness.HW20ActualRowGrassmannGraphChartJet

/-! Literal genuine range of Bᴴ and actual identity-point graph jet on
the same native stock row quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function Set
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Audit.HW20ActualRowGrassmannGraph

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChartJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "W" => Matrix ι (Fin (Fintype.card κ - Fintype.card ι)) ℂ

theorem raw_HW20_actual_adjoint_range_graph (A B : Z) (hB : (B.val * A.valᴴ).det ≠ 0) :
    let J := actualRowComplementColumns A
    LinearMap.range (actualFrameEuclideanLin B.valᴴ) =
      LinearMap.range (actualFrameEuclideanLin (A.valᴴ + J * (((B.val * A.valᴴ)⁻¹) * (B.val * J))ᴴ)) :=
  actualRowAdjointRange_eq_graph A B hB

theorem raw_HW20_graph_native_quotient_jet
    {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
    {e : ActualRowActionSliceCoordinateChart A d} (w : ActualRowSaturatedSliceWindow A d e) :
    HasFDerivAt (actualRowGraphInQuotientChart w : W → W) (ContinuousLinearMap.id ℝ W) 0 :=
  actualRowGraphInQuotientChart_jet w

#print axioms raw_HW20_actual_adjoint_range_graph
#print axioms raw_HW20_graph_native_quotient_jet
end CannasHarness.Audit.HW20ActualRowGrassmannGraph
