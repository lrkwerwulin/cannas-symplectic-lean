import CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Chart" => facetZeroFixedModelChart A hP hV

/-- The literal zero level with its inherited subtype topology has a
charted space with the single fixed real model. The atlas is exactly the
constructed all-point zero-slice family in that model. -/
@[implicit_reducible]
def facetZeroNativeChartedSpace : ChartedSpace (facetZeroModel A) (facetLevel A) where
  atlas := range Chart
  chartAt := Chart
  mem_chart_source x := (facetZeroFixedModelChart_center A hP hV x).1
  chart_mem_atlas x := ⟨x,rfl⟩

theorem facetZeroNative_chartAt (x : facetLevel A) :
    letI := facetZeroNativeChartedSpace A hP hV
    chartAt (facetZeroModel A) x = Chart x := rfl

theorem facetZeroNative_atlas :
    letI := facetZeroNativeChartedSpace A hP hV
    atlas (facetZeroModel A) (facetLevel A) = range Chart := rfl

/-- All native model-space changes are smooth on their true overlap.
This installs the smooth boundaryless atlas, not merely a chart family
with a different, generated topology. -/
theorem facetZeroNative_isManifold :
    letI := facetZeroNativeChartedSpace A hP hV
    IsManifold (𝓘(ℝ, facetZeroModel A)) ∞ (facetLevel A) := by
  letI := facetZeroNativeChartedSpace A hP hV
  apply isManifold_of_contDiffOn
  intro e e' h h'
  change e ∈ range Chart at h
  change e' ∈ range Chart at h'
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := h'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq,facetZeroFixedModelChange] using
    facetZeroFixedModelChange_smooth A hP hV x y

theorem facetZeroNative_chartAt_center (x : facetLevel A) :
    letI := facetZeroNativeChartedSpace A hP hV
    chartAt (facetZeroModel A) x x = 0 :=
  (facetZeroFixedModelChart_center A hP hV x).2

#print axioms facetZeroNativeChartedSpace
#print axioms facetZeroNative_chartAt
#print axioms facetZeroNative_atlas
#print axioms facetZeroNative_isManifold
#print axioms facetZeroNative_chartAt_center
end CannasHarness.Chapter29ActualFacetZeroNativeAtlas
