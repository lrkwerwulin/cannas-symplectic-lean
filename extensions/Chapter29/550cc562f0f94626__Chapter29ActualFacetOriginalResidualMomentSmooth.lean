import CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
import CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
import CannasHarness.Chapter29ActualFacetVertexSmoothRadial

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section

open Set Function Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P)

local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "Q" => facetQuotient A
local notation "E" => (K → ℂ)
local notation "Mark" => FacetQuotientVertexMark A
local notation "μ" => facetActualResidualMoment A hP
local notation "Chart" => facetQuotientFixedComplexChart A
local notation "L" => facetQuotientComplexCoordinates A
local notation "Iq" => 𝓘(ℝ,E)
local notation "Iv" => 𝓘(ℝ,V)
local notation "R(" m ")" => facetVertexAffineCovector A (m).vertex (m).isVertex (m).dual

/-- The exact old affine covector formula, composed only with the very
same linear reindexing used by each original fixed-model chart. -/
def facetActualResidualMomentCoordinateFormula (m : Mark) : E → V :=
  R(m) ∘ (L m).symm

local notation "Read" => facetActualResidualMomentCoordinateFormula A

/-- True physical moment readout on the entire target of each actual
original quotient chart. This includes all its collapsed active slots. -/
theorem facetActualResidualMoment_in_fixedChart (m : Mark) :
    EqOn (μ ∘ (Chart m).symm) (Read m) (Chart m).target := by
  intro u hu
  let s := facetVertexPositiveSection A m.vertex m.isVertex m.dual ⟨(L m).symm u,hu⟩
  change μ ((Chart m).symm u) = R(m) ((L m).symm u)
  rw [facetQuotientFixedComplexChart_positive A m hu]
  change μ (facetActualOrbitProject A s.val) = R(m) ((L m).symm u)
  rw [facetActualResidualMoment_project]
  exact facetPhysicalMomentAtZero_eq_of_graph A hP s.val _ (facetVertexRadialTuple_physicalGraph
    A m.vertex m.isVertex m.dual ⟨(L m).symm u,hu⟩)

theorem facetActualResidualMoment_on_fixedWindow (m : Mark) :
    EqOn μ (Read m ∘ Chart m) (Chart m).source := by
  intro x hx
  have h := facetActualResidualMoment_in_fixedChart A hP m ((Chart m).map_source hx)
  change μ ((Chart m).symm (Chart m x)) = Read m (Chart m x) at h
  rwa [(Chart m).left_inv hx] at h

theorem facetActualResidualMomentCoordinateFormula_contDiff (m : Mark) :
    ContDiff ℝ ∞ (Read m) :=
  (facetVertexAffineCovector_contDiff A m.vertex m.isVertex m.dual).comp (L m).symm.contDiff

theorem facetActualResidualMoment_in_fixedChart_contDiffOn (m : Mark) :
    ContDiffOn ℝ ∞ (μ ∘ (Chart m).symm) (Chart m).target :=
  (facetActualResidualMomentCoordinateFormula_contDiff A m).contDiffOn.congr
    (facetActualResidualMoment_in_fixedChart A hP m)

variable (hInt : FacetVertexActiveIntegerReadouts A)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt

theorem facetActualResidualMoment_on_fixedWindow_contMDiff (m : Mark) :
    letI := QA
    ContMDiffOn Iq Iv ∞ μ (Chart m).source := by
  letI := QA
  intro x hx
  have hC := (facetQuotientFixedComplexChart_contMDiffOn A hP hInt m).contMDiffAt
    ((Chart m).open_source.mem_nhds hx)
  have hp : ContMDiff Iq Iv ∞ (Read m) :=
    (facetActualResidualMomentCoordinateFormula_contDiff A m).contMDiff
  have h := (hp (Chart m x)).comp x hC
  apply (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(Chart m).open_source.mem_nhds hx] with a ha
  exact facetActualResidualMoment_on_fixedWindow A hP m ha

/-- Globally native C∞ into the real physical dual on the unchanged
actual quotient atlas. No substitute charts or smoothness at only
strictly positive active radii are used. -/
theorem facetActualResidualMoment_contMDiff :
    letI := QA
    ContMDiff Iq Iv ∞ μ := by
  letI := QA
  intro x
  let m := facetQuotientActualMarkAt A hP hInt x
  have hx : x ∈ (Chart m).source := facetQuotientActualMarkAt_mem_source A hP hInt x
  exact (facetActualResidualMoment_on_fixedWindow_contMDiff A hP hInt m).contMDiffAt
    ((Chart m).open_source.mem_nhds hx)

#print axioms facetActualResidualMoment_in_fixedChart
#print axioms facetActualResidualMoment_on_fixedWindow
#print axioms facetActualResidualMomentCoordinateFormula_contDiff
#print axioms facetActualResidualMoment_in_fixedChart_contDiffOn
#print axioms facetActualResidualMoment_on_fixedWindow_contMDiff
#print axioms facetActualResidualMoment_contMDiff
end CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
