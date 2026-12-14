import CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
import CannasHarness.Chapter29ActualFacetLiveKernelJointAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetVertexNativeGaugeAndCut
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "H" => (facetPhaseNormal A).ker
local notation "J₀" => facetPhysicalInactive A m.vertex
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Ih" => 𝓘(ℝ,CircleProductModel J₀)
local notation "Ir" => 𝓘(ℝ,facetPhysicalActive A m.vertex → ℂ)
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "Gauge" => facetVertexWindowGauge A m.vertex m.dual
local notation "Cut" => facetVertexWindowCut A m.vertex m.isVertex m.dual
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "HA" => facetKernelNativeChartedSpace A m.vertex m.dual

/-- The same genuine level-window gauge with the source explicitly
presented as the native open subset of the original level. -/
def facetVertexNativeWindowGauge (z : Lv) : H := Gauge z

/-- The exact prior cut, with both open subtypes explicitly presented. -/
def facetVertexNativeWindowCut (z : Lv) : Rv := Cut z

/-- The actual normalization phase is smooth into the same original
kernel carrying the already constructed native Lie atlas, not only into
the ambient phase torus or the complex coordinate carrier. -/
theorem facetVertexWindowGauge_native_contMDiff :
    letI := ZA
    letI := HA
    ContMDiff Iz Ih ∞ (facetVertexNativeWindowGauge A m) := by
  letI := ZA
  letI := HA
  letI := standardCircleProductChartedSpace J₀
  exact ((facetKernelNativeDiffeomorph A m.vertex m.dual).symm.contMDiff).comp
    ((facetVertexAmbientPhases_contMDiff A m.vertex).comp
      (facetQuotientLevelWindowAmbient_contMDiff A hP hInt m))

/-- The actual normalized active readout is smooth into its exact
strict-slack open base, including collapsed active axes. -/
theorem facetVertexWindowCut_native_contMDiff :
    letI := ZA
    ContMDiff Iz Ir ∞ (facetVertexNativeWindowCut A m) := by
  letI := ZA
  apply (ContMDiff.subtypeVal_comp_iff Rv (facetVertexNativeWindowCut A m)).mp
  have he : (Subtype.val ∘ (facetVertexNativeWindowCut A m)) =
      (facetVertexAmbientCut A m.vertex m.dual) ∘ facetVertexWindowAmbient A m.vertex :=
    funext fun z ↦ (facetVertexAmbientCut_on_level A m.vertex m.dual m.isVertex z).symm
  rw [he]
  exact (facetVertexAmbientCut_contMDiff A m.vertex m.dual).comp
    (facetQuotientLevelWindowAmbient_contMDiff A hP hInt m)

#print axioms facetVertexWindowGauge_native_contMDiff
#print axioms facetVertexWindowCut_native_contMDiff
end CannasHarness.Chapter29ActualFacetVertexNativeGaugeAndCut
