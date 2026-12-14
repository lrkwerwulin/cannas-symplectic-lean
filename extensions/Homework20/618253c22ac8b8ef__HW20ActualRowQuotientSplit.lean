import CannasHarness.HW20ActualRowQuotientProjection
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Based smooth local sections of the actual HW20(1) row quotient,
hence exact split-surjectivity of the genuine manifold differential.
Uses the original row manifold and the original stock orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientSplit

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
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
open CannasHarness.Smooth.HW20ActualRowQuotientProjection

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IQ" => (𝓘(ℝ,E))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

/-- Actual centered physical row slice after reading a quotient
point in its actual orbit window. Values off the open are unused. -/
def actualRowQuotientLocalSection (w : ActualRowSaturatedSliceWindow A d e) : Q → Z :=
  fun q ↦ actualRowGaugeSliceParameter A d
    ((actualNativeRowHorizontalEquiv A).symm (actualRowQuotientFixedChart w q))

private theorem localSection_coordinate_mem (w : ActualRowSaturatedSliceWindow A d e)
    (q : Q) (hq : q ∈ (actualRowQuotientFixedChart w).source) :
    (actualNativeRowHorizontalEquiv A).symm (actualRowQuotientFixedChart w q) ∈ w.horizontal := by
  have ht := (actualRowQuotientFixedChart w).map_source hq
  rw [actualRowQuotientFixedChart_target] at ht
  exact ht

theorem actualRowQuotientLocalSection_rightInv (w : ActualRowSaturatedSliceWindow A d e) :
    LeftInvOn (actualRowOrbitProject : Z → Q) (actualRowQuotientLocalSection w)
      (actualRowQuotientFixedChart w).source := by
  intro q hq
  let C := actualRowQuotientFixedChart w
  change actualRowOrbitProject (actualRowQuotientLocalSection w q) = q
  rw [actualRowQuotientLocalSection,
    ← actualRowQuotientFixedChart_symm_project w (C q) (localSection_coordinate_mem w q hq)]
  exact C.left_inv hq

/-- The chosen row to which the section returns is the actual physical
center of the chart, not just an arbitrary point on its orbit. -/
theorem actualRowQuotientLocalSection_center (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowQuotientLocalSection w (actualRowOrbitProject A) = A := by
  have hA := actualRowSaturatedSliceNeighborhood_center A d e w
  have hr : actualRowSaturationReadout w A = 0 := by
    apply actualRowSaturationReadout_eq w A hA 0 w.zero_horizontal 1
    rw [actualRowGaugeSliceParameter_center,actualUnitaryOrbit_one]
  rw [actualRowQuotientLocalSection,actualRowQuotientProject_chart_readout w A hA,hr,
    ContinuousLinearEquiv.symm_apply_apply,actualRowGaugeSliceParameter_center]

theorem actualRowQuotientLocalSection_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContMDiffOn IQ IM ∞ (actualRowQuotientLocalSection w)
      (actualRowQuotientFixedChart w).source := by
  let C := actualRowQuotientFixedChart w
  let L := actualNativeRowHorizontalEquiv A
  have hC : ContMDiffOn IQ IQ ∞ C C.source :=
    contMDiffOn_of_mem_maximalAtlas (actualRowQuotientFixedChart_maximalAtlas w)
  have hL := L.symm.contDiff.contMDiff.comp_contMDiffOn hC
  exact (actualRowSaturatedSliceSection_smooth w).comp hL
    (fun q hq ↦ localSection_coordinate_mem w q hq)

/-- The genuine manifold differential in the actual original atlases. -/
def actualRowQuotientDifferential (A : Z) : M →L[ℝ] E :=
  mfderiv IM IQ (actualRowOrbitProject : Z → Q) A

/-- Actual right-split map comes from the derivative of the genuine
smooth based physical section. -/
def actualRowQuotientSectionDifferential (w : ActualRowSaturatedSliceWindow A d e) :
    E →L[ℝ] M :=
  mfderiv IQ IM (actualRowQuotientLocalSection w) (actualRowOrbitProject A)

theorem actualRowQuotientDifferential_section_rightInverse
    (w : ActualRowSaturatedSliceWindow A d e) :
    (actualRowQuotientDifferential A).comp (actualRowQuotientSectionDifferential w) =
      ContinuousLinearMap.id ℝ E := by
  let q := actualRowOrbitProject A
  let s := actualRowQuotientLocalSection w
  let C := actualRowQuotientFixedChart w
  have hA : A ∈ actualRowSaturatedSliceNeighborhood A d e w :=
    actualRowSaturatedSliceNeighborhood_center A d e w
  have hq : q ∈ C.source := actualRowQuotientProject_mem_source w A hA
  have hs : MDifferentiableAt IQ IM s q :=
    ((actualRowQuotientLocalSection_smooth w).contMDiffAt (C.open_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hp : MDifferentiableAt IM IQ (actualRowOrbitProject : Z → Q) A :=
    (actualRowQuotientProject_smooth A).mdifferentiableAt (by simp)
  have he : (actualRowOrbitProject : Z → Q) ∘ s =ᶠ[𝓝 q] (id : Q → Q) := by
    filter_upwards [C.open_source.mem_nhds hq] with q' hq'
    exact actualRowQuotientLocalSection_rightInv w hq'
  have hc : s q = A := actualRowQuotientLocalSection_center w
  have hp' : MDifferentiableAt IM IQ (actualRowOrbitProject : Z → Q) (s q) := hc.symm ▸ hp
  have hComp := mfderiv_comp q hp' hs
  rw [hc] at hComp
  calc
    _ = mfderiv IQ IQ ((actualRowOrbitProject : Z → Q) ∘ s) q := hComp.symm
    _ = mfderiv IQ IQ (id : Q → Q) q := he.mfderiv_eq
    _ = ContinuousLinearMap.id ℝ E := mfderiv_id

theorem actualRowQuotientDifferential_split (A : Z) :
    ∃ K : E →L[ℝ] M, (actualRowQuotientDifferential A).comp K = ContinuousLinearMap.id ℝ E := by
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  exact ⟨actualRowQuotientSectionDifferential w,actualRowQuotientDifferential_section_rightInverse w⟩

theorem actualRowQuotientDifferential_surjective (A : Z) :
    Surjective (actualRowQuotientDifferential A) := by
  obtain ⟨K,hK⟩ := actualRowQuotientDifferential_split A
  intro v
  exact ⟨K v,congrArg (fun T : E →L[ℝ] E ↦ T v) hK⟩

#print axioms actualRowQuotientLocalSection
#print axioms actualRowQuotientLocalSection_rightInv
#print axioms actualRowQuotientLocalSection_center
#print axioms actualRowQuotientLocalSection_smooth
#print axioms actualRowQuotientDifferential
#print axioms actualRowQuotientDifferential_section_rightInverse
#print axioms actualRowQuotientDifferential_split
#print axioms actualRowQuotientDifferential_surjective
end CannasHarness.Smooth.HW20ActualRowQuotientSplit
