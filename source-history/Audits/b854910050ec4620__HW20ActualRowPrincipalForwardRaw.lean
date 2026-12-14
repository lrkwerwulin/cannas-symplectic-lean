import CannasHarness.HW20ActualRowPrincipalForward

/-! Literal standalone audit that the actual existing chart (and its
physical inverse) is smooth on the exact original open product maps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology Bundle
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualRowPrincipalForwardRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowPrincipalProduct
open CannasHarness.Smooth.HW20ActualRowPrincipalForward

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IN" => (𝓘(ℝ,N))
local notation "IQ" => (𝓘(ℝ,E))
local notation "π₀" => (actualRowOrbitProject : Z → Q)
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ}
  {d : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {e : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A d}

theorem literal_forward_native_open_chart
    (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContMDiffOn IM (ModelWithCorners.prod IQ IN) ∞
      (fun B : Z ↦ (π₀ B,actualRowPrincipalPhase w B))
      (π₀ ⁻¹' (actualRowQuotientFixedChart w).source) :=
  actualRowPrincipalTrivialization_smooth w

theorem literal_backward_native_open_chart
    (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) :
    ContMDiffOn (ModelWithCorners.prod IQ IN) IM ∞
      (fun p : Q × G ↦ actualUnitaryRowMultiply p.2 (actualRowQuotientLocalSection w p.1))
      ((actualRowQuotientFixedChart w).source ×ˢ (univ : Set G)) :=
  (actualRowPrincipalTrivialization_native_both_directions w).2

#print axioms literal_forward_native_open_chart
#print axioms literal_backward_native_open_chart
end CannasHarness.Smooth.HW20ActualRowPrincipalForwardRaw
