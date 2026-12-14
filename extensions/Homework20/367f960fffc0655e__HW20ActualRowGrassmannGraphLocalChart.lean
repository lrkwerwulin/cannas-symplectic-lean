import CannasHarness.HW20ActualRowGrassmannGraphInverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The actual local Grassmann graph chart, as a stock partial
homeomorphism with the already existing orbit topology and smooth
structure. The inverse is a true local inverse to the literal graph
parameter. No comparison with an archived or separate Grassmannian,
and no realization outside the verified open target, is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

noncomputable section
open Function Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IW" => (𝓘(ℝ,W))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d} {w : ActualRowSaturatedSliceWindow A d e}

/-- Stock graph chart on an actual original quotient neighborhood. -/
def actualRowGrassmannLocalGraphChart (v : ActualRowGraphCoordinateInverse w) :
    OpenPartialHomeomorph Q W :=
  (actualRowQuotientFixedChart w).trans v.chart

theorem actualRowGrassmannLocalGraphChart_source_subset (v : ActualRowGraphCoordinateInverse w) :
    (actualRowGrassmannLocalGraphChart v).source ⊆ actualRowGraphOrbitWindow A := by
  let C := actualRowQuotientFixedChart w
  intro q hq
  have hqC : q ∈ C.source := hq.1
  have hqV : C q ∈ v.chart.source := hq.2
  have h := (v.source_inside hqV).2
  change C.symm (C q) ∈ actualRowGraphOrbitWindow A at h
  rwa [C.left_inv hqC] at h

theorem actualRowGrassmannLocalGraphChart_target (v : ActualRowGraphCoordinateInverse w) :
    (actualRowGrassmannLocalGraphChart v).target = v.chart.target := by
  let C := actualRowQuotientFixedChart w
  ext x
  change x ∈ v.chart.target ∧ v.chart.symm x ∈ C.target ↔ x ∈ v.chart.target
  exact ⟨And.left,fun hx ↦ ⟨hx,(v.source_inside (v.chart.map_target hx)).1⟩⟩

theorem actualRowGrassmannLocalGraphChart_apply (v : ActualRowGraphCoordinateInverse w)
    (q : Q) (hq : q ∈ (actualRowGrassmannLocalGraphChart v).source) :
    actualRowGrassmannLocalGraphChart v q =
      actualRowGraphOrbitParameter A ⟨q,actualRowGrassmannLocalGraphChart_source_subset v hq⟩ := by
  let C := actualRowQuotientFixedChart w
  have hqC : q ∈ C.source := hq.1
  have hqV : C q ∈ v.chart.source := hq.2
  have hs := v.source_inside hqV
  change v.chart (C q) = _
  rw [v.formula,actualRowGraphChart_eq_orbit w hs]
  exact congrArg (actualRowGraphOrbitParameter A) (Subtype.ext (C.left_inv hqC))

theorem actualRowGrassmannLocalGraphChart_center (v : ActualRowGraphCoordinateInverse w) :
    actualRowOrbitProject A ∈ (actualRowGrassmannLocalGraphChart v).source ∧
      actualRowGrassmannLocalGraphChart v (actualRowOrbitProject A) = 0 ∧
      0 ∈ (actualRowGrassmannLocalGraphChart v).target := by
  let C := actualRowQuotientFixedChart w
  let G := actualRowGrassmannLocalGraphChart v
  obtain ⟨hA,hC⟩ := actualRowGraphChart_center w
  have hs : actualRowOrbitProject A ∈ G.source := by
    refine ⟨hA,?_⟩
    change C (actualRowOrbitProject A) ∈ v.chart.source
    rw [hC]
    exact v.zero_source
  have hz : G (actualRowOrbitProject A) = 0 := by
    change v.chart (C (actualRowOrbitProject A)) = 0
    rw [hC,v.formula,actualRowGraphChart_zero]
  exact ⟨hs,hz,hz ▸ G.map_source hs⟩

/-- The literal graph readout is C∞ on this genuine quotient open,
using the original quotient atlas, not a newly transported one. -/
theorem actualRowGrassmannLocalGraphChart_smooth (v : ActualRowGraphCoordinateInverse w) :
    ContMDiffOn IW IW ∞ (actualRowGrassmannLocalGraphChart v)
      (actualRowGrassmannLocalGraphChart v).source := by
  letI := actualRowOrbit_isManifold ι κ
  let C := actualRowQuotientFixedChart w
  have hC : C ∈ maximalAtlas IW ∞ Q := actualRowQuotientFixedChart_maximalAtlas w
  have hg : ContDiffOn ℝ ∞ (v.chart : W → W) v.chart.source := by
    rw [v.formula]
    exact (actualRowGraphChart_smooth w).mono v.source_inside
  exact hg.contMDiffOn.comp
    ((contMDiffOn_of_mem_maximalAtlas hC).mono fun _ hp ↦ hp.1) fun _ hp ↦ hp.2

theorem actualRowGrassmannLocalGraphChart_inverse_smooth
    (v : ActualRowGraphCoordinateInverse w) :
    ContMDiffOn IW IW ∞ (actualRowGrassmannLocalGraphChart v).symm
      (actualRowGrassmannLocalGraphChart v).target := by
  letI := actualRowOrbit_isManifold ι κ
  let C := actualRowQuotientFixedChart w
  have hC : C ∈ maximalAtlas IW ∞ Q := actualRowQuotientFixedChart_maximalAtlas w
  exact (contMDiffOn_symm_of_mem_maximalAtlas hC).comp
    (v.inverse_smooth.contMDiffOn.mono fun _ hp ↦ hp.1) fun _ hp ↦ hp.2

/-- The inverse recovers the literal orbit graph readout on its whole
actual neighborhood, not merely at the center or at first order. -/
theorem actualRowGrassmannLocalGraphChart_inverse_readout
    (v : ActualRowGraphCoordinateInverse w) (K : W)
    (hK : K ∈ (actualRowGrassmannLocalGraphChart v).target) :
    actualRowGraphOrbitParameter A
      ⟨(actualRowGrassmannLocalGraphChart v).symm K,
      actualRowGrassmannLocalGraphChart_source_subset v
        ((actualRowGrassmannLocalGraphChart v).map_target hK)⟩ = K := by
  rw [← actualRowGrassmannLocalGraphChart_apply v _ ((actualRowGrassmannLocalGraphChart v).map_target hK)]
  exact (actualRowGrassmannLocalGraphChart v).right_inv hK

theorem actualRowGrassmannLocalGraphChart_readout_inverse
    (v : ActualRowGraphCoordinateInverse w) (q : Q)
    (hq : q ∈ (actualRowGrassmannLocalGraphChart v).source) :
    (actualRowGrassmannLocalGraphChart v).symm
      (actualRowGraphOrbitParameter A ⟨q,actualRowGrassmannLocalGraphChart_source_subset v hq⟩) = q := by
  rw [← actualRowGrassmannLocalGraphChart_apply v q hq]
  exact (actualRowGrassmannLocalGraphChart v).left_inv hq

/-- Existence on a genuine neighborhood of the actual center orbit. -/
theorem actualRowGrassmannLocalGraphChart_exists (A : ActualRowZero ι κ) :
    ∃ C : OpenPartialHomeomorph Q W,
      actualRowOrbitProject A ∈ C.source ∧ C (actualRowOrbitProject A) = 0 ∧
      (0 : W) ∈ C.target ∧ (∀ q (_hq : q ∈ C.source), ∃ hg : q ∈ actualRowGraphOrbitWindow A,
      C q = actualRowGraphOrbitParameter A ⟨q,hg⟩) ∧
      ContMDiffOn IW IW ∞ C C.source ∧ ContMDiffOn IW IW ∞ C.symm C.target := by
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  obtain ⟨v⟩ := actualRowGraphCoordinateInverse_nonempty w
  obtain ⟨hs,h0,ht⟩ := actualRowGrassmannLocalGraphChart_center v
  exact ⟨actualRowGrassmannLocalGraphChart v,hs,h0,ht,
    fun q hq ↦ ⟨actualRowGrassmannLocalGraphChart_source_subset v hq,
      actualRowGrassmannLocalGraphChart_apply v q hq⟩,
    actualRowGrassmannLocalGraphChart_smooth v,actualRowGrassmannLocalGraphChart_inverse_smooth v⟩

#print axioms actualRowGrassmannLocalGraphChart_source_subset
#print axioms actualRowGrassmannLocalGraphChart_target
#print axioms actualRowGrassmannLocalGraphChart_apply
#print axioms actualRowGrassmannLocalGraphChart_center
#print axioms actualRowGrassmannLocalGraphChart_smooth
#print axioms actualRowGrassmannLocalGraphChart_inverse_smooth
#print axioms actualRowGrassmannLocalGraphChart_inverse_readout
#print axioms actualRowGrassmannLocalGraphChart_readout_inverse
#print axioms actualRowGrassmannLocalGraphChart_exists
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
