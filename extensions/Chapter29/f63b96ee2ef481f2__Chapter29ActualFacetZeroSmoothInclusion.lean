import CannasHarness.Chapter29ActualFacetZeroNativeAtlas
import Mathlib.Geometry.Manifold.ContMDiff.Defs

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance facetInclTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance facetInclTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)

/-- This is the original subtype inclusion, not a new embedding
chosen after constructing a charted space. -/
def facetZeroAmbientInclusion : facetLevel A → Eamb := Subtype.val

theorem facetZeroAmbientInclusion_continuous : Continuous (facetZeroAmbientInclusion A) :=
  continuous_subtype_val

theorem facetZeroAmbientInclusion_isClosedEmbedding : IsClosedEmbedding (facetZeroAmbientInclusion A) := by
  have h : {x : Eamb | facetAffineKernelLevel A x} =
      facetRestrictedMoment A ⁻¹' ({0} : Set (facetRestrictedMomentTarget A)) := by
    ext x
    exact (facetRestrictedMoment_zero_iff A x).symm
  have hs : IsClosed {x : Eamb | facetAffineKernelLevel A x} := by
    rw [h]
    exact isClosed_singleton.preimage (facetRestrictedMoment_contDiff A).continuous
  exact hs.isClosedEmbedding_subtypeVal

variable (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Chart" => facetZeroFixedModelChart A hP hV

theorem facetZeroNative_extChartAt (x : facetLevel A) :
    letI := Atlas
    extChartAt Iz x = (Chart x).toPartialEquiv := by
  letI := Atlas
  change (Chart x).toPartialEquiv.trans ((Iz).toPartialEquiv) = (Chart x).toPartialEquiv
  rw [modelWithCornersSelf_partialEquiv,PartialEquiv.trans_refl]

/-- In the actual preferred native chart the original inclusion is
precisely the ambient inclusion of the already constructed inverse slice. -/
theorem facetZeroAmbientInclusion_written (x : facetLevel A) :
    letI := Atlas
    writtenInExtChartAt Iz Ia x (facetZeroAmbientInclusion A) =
      fun u ↦ ((Chart x).symm u).val := by
  letI := Atlas
  rw [writtenInExtChartAt,extChartAt_model_space_eq_id,facetZeroNative_extChartAt A hP hV] ; rfl

theorem facetZeroNative_extChartAt_center (x : facetLevel A) :
    letI := Atlas
    extChartAt Iz x x = 0 := by
  letI := Atlas
  rw [facetZeroNative_extChartAt A hP hV]
  exact (facetZeroFixedModelChart_center A hP hV x).2

/-- Native C∞ of the original ambient inclusion, on the unchanged
charted-space instance and with the usual real model in the ambient space. -/
theorem facetZeroAmbientInclusion_contMDiff :
    letI := Atlas
    ContMDiff Iz Ia ∞ (facetZeroAmbientInclusion A) := by
  letI := Atlas
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨(facetZeroAmbientInclusion_continuous A).continuousAt,?_⟩
  change ContDiffWithinAt ℝ ∞ (writtenInExtChartAt Iz Ia x (facetZeroAmbientInclusion A))
    (range Iz) (extChartAt Iz x x)
  rw [facetZeroAmbientInclusion_written A hP hV]
  have hx : extChartAt Iz x x ∈ (Chart x).target := by
    rw [facetZeroNative_extChartAt A hP hV]
    exact (Chart x).map_source (facetZeroFixedModelChart_center A hP hV x).1
  exact ((facetZeroFixedModelChart_ambientInv_smooth A hP hV x).contDiffAt
    ((Chart x).open_target.mem_nhds hx)).contDiffWithinAt

#print axioms facetZeroAmbientInclusion_isClosedEmbedding
#print axioms facetZeroNative_extChartAt
#print axioms facetZeroAmbientInclusion_written
#print axioms facetZeroNative_extChartAt_center
#print axioms facetZeroAmbientInclusion_contMDiff
end CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
