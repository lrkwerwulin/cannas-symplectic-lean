import CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "Mark" => FacetQuotientVertexMark A
local notation "Q" => facetQuotient A
local notation "E" => (K → ℂ)
local notation "IQ" => 𝓘(ℝ,E)
local notation "Chart" => facetQuotientFixedComplexChart A

theorem facetQuotientOriginal_secondCountableTopology : SecondCountableTopology Q := by
  have h := facetActualOrbitProject_isOpenQuotientMap A
  exact h.isQuotientMap.secondCountableTopology h.isOpenMap

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
include hP hInt

theorem facetQuotientActualMark_cover (x : Q) : ∃ m : Mark, x ∈ (Chart m).source := by
  obtain ⟨v,hv,D,hx⟩ := facetVertexQuotientWindow_chart_data A hP hInt x
  exact ⟨⟨v,hv,D⟩,hx⟩

def facetQuotientActualMarkAt (x : Q) : Mark :=
  Classical.choose (facetQuotientActualMark_cover A hP hInt x)

local notation "At" => facetQuotientActualMarkAt A hP hInt

theorem facetQuotientActualMarkAt_mem_source (x : Q) : x ∈ (Chart (At x)).source :=
  Classical.choose_spec (facetQuotientActualMark_cover A hP hInt x)

/-- Charted space on the literal original orbit quotient. The existing
quotient topology is an input to this structure and is not replaced. -/
@[implicit_reducible]
def facetQuotientOriginalChartedSpace : ChartedSpace E Q where
  atlas := range Chart
  chartAt x := Chart (At x)
  mem_chart_source := facetQuotientActualMarkAt_mem_source A hP hInt
  chart_mem_atlas x := ⟨At x,rfl⟩

local notation "Atlas" => facetQuotientOriginalChartedSpace A hP hInt

theorem facetQuotientOriginal_chartAt (x : Q) :
    letI := Atlas
    chartAt E x = Chart (At x) := rfl

theorem facetQuotientFixedComplexChart_mem_atlas (m : Mark) :
    letI := Atlas
    Chart m ∈ atlas E Q :=
  ⟨m,rfl⟩

/-- The original compact orbit quotient itself has a real smooth manifold
atlas with common model K → ℂ. Every actual marked vertex chart belongs
to it, and its changes are the previously checked actual transitions. -/
theorem facetQuotientOriginal_isManifold :
    letI := Atlas
    IsManifold IQ ∞ Q := by
  letI := Atlas
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range Chart at he
  change e' ∈ range Chart at he'
  obtain ⟨m,rfl⟩ := he
  obtain ⟨n,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq,
    facetQuotientFixedComplexChange] using facetQuotientFixedComplexChange_contDiffOn A m n

theorem facetQuotientFixedComplexChart_contMDiffOn (m : Mark) :
    letI := Atlas
    ContMDiffOn IQ IQ ∞ (Chart m) (Chart m).source := by
  letI := Atlas
  letI := facetQuotientOriginal_isManifold A hP hInt
  exact contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (facetQuotientFixedComplexChart_mem_atlas A hP hInt m))

theorem facetQuotientFixedComplexChart_symm_contMDiffOn (m : Mark) :
    letI := Atlas
    ContMDiffOn IQ IQ ∞ (Chart m).symm (Chart m).target := by
  letI := Atlas
  letI := facetQuotientOriginal_isManifold A hP hInt
  exact contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (facetQuotientFixedComplexChart_mem_atlas A hP hInt m))

#print axioms facetQuotientOriginal_secondCountableTopology
#print axioms facetQuotientActualMark_cover
#print axioms facetQuotientActualMarkAt_mem_source
#print axioms facetQuotientOriginalChartedSpace
#print axioms facetQuotientOriginal_chartAt
#print axioms facetQuotientFixedComplexChart_mem_atlas
#print axioms facetQuotientOriginal_isManifold
#print axioms facetQuotientFixedComplexChart_contMDiffOn
#print axioms facetQuotientFixedComplexChart_symm_contMDiffOn
end CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
