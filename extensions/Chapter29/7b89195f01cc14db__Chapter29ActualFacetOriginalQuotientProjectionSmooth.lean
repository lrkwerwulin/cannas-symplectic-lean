import CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
import CannasHarness.Chapter29ActualFacetZeroSmoothInclusion

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Mark" => FacetQuotientVertexMark A
local notation "π" => facetActualOrbitProject A
local notation "Chart" => facetQuotientFixedComplexChart A
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "Ia" => 𝓘(ℝ,↥A.indices → ℂ)

def facetQuotientLevelOpens (m : Mark) : Opens Z :=
  ⟨facetVertexLevelWindow A m.vertex,facetVertexLevelWindow_isOpen A m.vertex⟩

def facetQuotientChartOpens (m : Mark) : Opens Q := ⟨(Chart m).source,(Chart m).open_source⟩

local notation "L(" m ")" => facetQuotientLevelOpens A m
local notation "O(" m ")" => facetQuotientChartOpens A m

theorem facetQuotientChartOpens_project_mem_iff (m : Mark) (z : Z) :
    π z ∈ O(m) ↔ z ∈ L(m) :=
  facetActualOrbitProject_mem_vertexWindow A m.vertex z

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt

theorem facetQuotientLevelWindowAmbient_contMDiff (m : Mark) :
    letI := ZA
    ContMDiff Iz Ia ∞ (fun z : L(m) ↦ facetVertexWindowAmbient A m.vertex z) := by
  letI := ZA
  apply (ContMDiff.subtypeVal_comp_iff (facetVertexAmbientWindow A m.vertex) _).mp
  exact (facetZeroAmbientInclusion_contMDiff A hP hV).comp contMDiff_subtype_val

/-- The exact quotient coordinate readout of an original level point
is its same native smooth ambient normalization and the fixed reindexing. -/
theorem facetQuotientProjection_fixedReadout_contMDiff (m : Mark) :
    letI := ZA
    ContMDiff Iz Iq ∞ (fun z : L(m) ↦ Chart m (π z.val)) := by
  letI := ZA
  let f : L(m) → K → ℂ := fun z ↦ facetQuotientComplexCoordinates A m
    (facetVertexAmbientCut A m.vertex m.dual (facetVertexWindowAmbient A m.vertex z))
  have hf : ContMDiff Iz Iq ∞ f := by
    exact (facetQuotientComplexCoordinates A m).contDiff.contMDiff.comp
      ((facetVertexAmbientCut_contMDiff A m.vertex m.dual).comp
        (facetQuotientLevelWindowAmbient_contMDiff A hP hInt m))
  have he : (fun z : L(m) ↦ Chart m (π z.val)) = f := by
    funext z
    rw [facetQuotientFixedComplexChart_project A m z]
    exact congrArg (facetQuotientComplexCoordinates A m)
      (facetVertexAmbientCut_on_level A m.vertex m.dual m.isVertex z).symm
  rw [he]
  exact hf

theorem facetQuotientProjection_on_originalWindow_contMDiff (m : Mark) :
    letI := ZA
    letI := QA
    ContMDiff Iz Iq ∞ (fun z : L(m) ↦ π z.val) := by
  letI := ZA
  letI := QA
  let e := Chart m
  let f : L(m) → K → ℂ := fun z ↦ e (π z.val)
  have hm (z : L(m)) : π z.val ∈ e.source :=
    (facetQuotientChartOpens_project_mem_iff A m z.val).mpr z.property
  have he : e.symm ∘ f = fun z : L(m) ↦ π z.val := funext (fun z ↦ e.left_inv (hm z))
  intro z
  have hinv := (facetQuotientFixedComplexChart_symm_contMDiffOn A hP hInt m).contMDiffAt
    (e.open_target.mem_nhds (e.map_source (hm z)))
  have h : ContMDiffAt Iz Iq ∞ (e.symm ∘ f) z :=
    hinv.comp z (facetQuotientProjection_fixedReadout_contMDiff A hP hInt m z)
  rw [he] at h
  exact h

/-- Smoothness of the existing original quotient map, for the existing
original affine zero-level atlas and the newly installed quotient atlas. -/
theorem facetActualOrbitProject_contMDiff :
    letI := ZA
    letI := QA
    ContMDiff Iz Iq ∞ π := by
  letI := ZA
  letI := QA
  intro z
  let m := facetQuotientActualMarkAt A hP hInt (π z)
  have ho : π z ∈ O(m) := facetQuotientActualMarkAt_mem_source A hP hInt (π z)
  let zz : L(m) := ⟨z,(facetQuotientChartOpens_project_mem_iff A m z).mp ho⟩
  exact (contMDiffAt_subtype_iff (U := L(m)) (f := π)).mp
    (facetQuotientProjection_on_originalWindow_contMDiff A hP hInt m zz)

#print axioms facetQuotientChartOpens_project_mem_iff
#print axioms facetQuotientLevelWindowAmbient_contMDiff
#print axioms facetQuotientProjection_fixedReadout_contMDiff
#print axioms facetQuotientProjection_on_originalWindow_contMDiff
#print axioms facetActualOrbitProject_contMDiff
end CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
