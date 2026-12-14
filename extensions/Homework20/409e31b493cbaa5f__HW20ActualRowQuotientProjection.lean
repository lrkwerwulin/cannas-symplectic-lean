import CannasHarness.HW20ActualRowQuotientAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The actual row-level to actual stock orbit projection in HW20(1).
In native translated product coordinates the projection discards the
actual unitary variable and retains the first (horizontal) coordinate,
expressed by the fixed common-model linear equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 625000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientProjection

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "G" => Matrix.unitaryGroup ι ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IQ" => (𝓘(ℝ,E))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

/-- Every pre-existing actual window, not merely the chosen chart, is a
smooth atlas member on the original quotient topology. -/
theorem actualRowQuotientFixedChart_maximalAtlas (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowQuotientFixedChart w ∈ maximalAtlas IQ ∞ Q := by
  letI := actualRowOrbit_isManifold ι κ
  apply subset_maximalAtlas
  change actualRowQuotientFixedChart w ∈ Set.range actualRowOrbitChartFamily
  exact ⟨(⟨A,d,e,w⟩ : ActualRowOrbitChartSpec ι κ),rfl⟩

theorem actualRowQuotientProject_mem_source (w : ActualRowSaturatedSliceWindow A d e) (B : Z)
    (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) :
    actualRowOrbitProject B ∈ (actualRowQuotientFixedChart w).source := by
  rw [actualRowQuotientFixedChart_source]
  exact ⟨B,hB,rfl⟩

/-- On the exact original saturation the quotient chart reads its
actual horizontal orbit representative, not a chosen ambient row. -/
theorem actualRowQuotientProject_chart_readout (w : ActualRowSaturatedSliceWindow A d e) (B : Z)
    (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) :
    actualRowQuotientFixedChart w (actualRowOrbitProject B) =
      actualNativeRowHorizontalEquiv A (actualRowSaturationReadout w B) := by
  rw [actualRowQuotientFixedChart_apply w _ ⟨B,hB,rfl⟩,
    actualRowOrbitNeighborhoodHomeomorph_symm_class w B hB]

/-- Exact actual local product normal form for the quotient projection;
the entire translated unitary coordinate is removed. -/
theorem actualRowQuotientProject_translated_product
    (w : ActualRowSaturatedSliceWindow A d e) (g : G) (p : ActualRowHorizontal A × N)
    (hp : p ∈ (actualRowSaturatedSliceTranslatedChart A d e w g).source) :
    actualRowQuotientFixedChart w
      (actualRowOrbitProject (actualRowSaturatedSliceTranslatedChart A d e w g p)) =
      actualNativeRowHorizontalEquiv A p.1 := by
  let B := actualRowSaturatedSliceTranslatedChart A d e w g p
  have hx : p.1 ∈ w.horizontal := by
    rw [actualRowSaturatedSliceTranslatedChart_source] at hp
    exact hp.1
  let u : G := g * (actualUnitaryIdentityChart ι).symm p.2
  have hu : actualUnitaryRowMultiply u (actualRowGaugeSliceParameter A d p.1) = B :=
    (actualRowSaturatedSliceTranslatedChart_apply A d e w g p hp).symm
  have hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w := ⟨u,p.1,hx,hu⟩
  change actualRowQuotientFixedChart w (actualRowOrbitProject B) = _
  rw [actualRowQuotientProject_chart_readout w B hB,actualRowSaturationReadout_eq w B hB p.1 hx u hu]

/-- Native C∞ at every point of an actual saturated orbit window. -/
theorem actualRowQuotientProject_smoothAt_of_window
    (w : ActualRowSaturatedSliceWindow A d e) (B : Z)
    (hB : B ∈ actualRowSaturatedSliceNeighborhood A d e w) :
    ContMDiffAt IM IQ ∞ (actualRowOrbitProject : Z → Q) B := by
  let C := actualRowQuotientFixedChart w
  let L := actualNativeRowHorizontalEquiv A
  let r : Z → E := L ∘ actualRowSaturationReadout w
  have hR : ContMDiffAt IM IQ ∞ r B :=
    (L.contDiff.contMDiff.comp_contMDiffOn (actualRowSaturationReadout_smooth w)).contMDiffAt
      ((actualRowSaturatedSliceNeighborhood_open A d e w).mem_nhds hB)
  have hInv : ContMDiffAt IQ IQ ∞ C.symm (r B) := by
    change ContMDiffAt IQ IQ ∞ C.symm (L (actualRowSaturationReadout w B))
    rw [← actualRowQuotientProject_chart_readout w B hB]
    exact contMDiffAt_symm_of_mem_maximalAtlas (actualRowQuotientFixedChart_maximalAtlas w)
      (C.map_source (actualRowQuotientProject_mem_source w B hB))
  apply (hInv.comp B hR).congr_of_eventuallyEq
  filter_upwards [(actualRowSaturatedSliceNeighborhood_open A d e w).mem_nhds hB] with D hD
  change actualRowOrbitProject D = C.symm (L (actualRowSaturationReadout w D))
  rw [← actualRowQuotientProject_chart_readout w D hD]
  exact (C.left_inv (actualRowQuotientProject_mem_source w D hD)).symm

/-- Genuine native smoothness on the original entire row level: choose
one actual product/saturation window centered at each physical row. -/
theorem actualRowQuotientProject_smooth :
    ContMDiff IM IQ ∞ (actualRowOrbitProject : Z → Q) := by
  intro A
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  exact actualRowQuotientProject_smoothAt_of_window w A
    (actualRowSaturatedSliceNeighborhood_center A d e w)

#print axioms actualRowQuotientFixedChart_maximalAtlas
#print axioms actualRowQuotientProject_mem_source
#print axioms actualRowQuotientProject_chart_readout
#print axioms actualRowQuotientProject_translated_product
#print axioms actualRowQuotientProject_smoothAt_of_window
#print axioms actualRowQuotientProject_smooth
end CannasHarness.Smooth.HW20ActualRowQuotientProjection
