import CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace RawActualFacetZeroNativeInclusion
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetZeroSliceChart
open CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroNativeInclusionJet
open CannasHarness.Chapter29ActualFacetZeroInclusionKernelRange

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local instance rawFacetInclusionTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance rawFacetInclusionTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

local notation "Eamb" => (↥A.indices → ℂ)
local notation "H" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ, H)
local notation "Ia" => 𝓘(ℝ, Eamb)
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "incl" => (Subtype.val : facetLevel A → Eamb)
local notation "Read(" p ")" => NormedSpace.fromTangentSpace (𝕜:=ℝ) (incl p)
local notation "Normal" => facetAllNativeZeroRegularChart A hP hV
local notation "Lin" => facetZeroNativeTangentEquiv A hP hV
local notation "D(" p ")" => mfderiv Iz Ia incl p

theorem raw_actual_closed_embedding : IsClosedEmbedding incl :=
  facetZeroAmbientInclusion_isClosedEmbedding A

theorem raw_actual_smooth_inclusion :
    letI := Atlas
    ContMDiff Iz Ia ∞ incl :=
  facetZeroAmbientInclusion_contMDiff A hP hV

theorem raw_actual_coordinate_formula (x : facetLevel A) (u : H) :
    letI := Atlas
    u ∈ (chartAt H x).target →
      writtenInExtChartAt Iz Ia x incl u =
        (Normal x).coordinates.symm (0,(facetZeroModelEquiv A hP hV x).symm u) := by
  letI := Atlas
  intro hu
  change writtenInExtChartAt Iz Ia x (facetZeroAmbientInclusion A) u = _
  rw [facetZeroAmbientInclusion_written A hP hV]
  change (facetZeroModelEquiv A hP hV x).symm u ∈ (facetAllZeroSliceChart A hP hV x).target at hu
  exact facetZeroSliceChart_inv_val A (Normal x) ((facetZeroModelEquiv A hP hV x).symm u) hu

theorem raw_actual_tangent_equiv (x : facetLevel A) :
    letI := Atlas
    Nonempty (TangentSpace Iz x ≃L[ℝ] (fderiv ℝ (facetRestrictedMoment A) x.val).ker) := by
  letI := Atlas
  rw [facetRestrictedMoment_fderiv]
  exact ⟨Lin x⟩

theorem raw_actual_native_inclusion_derivative (x : facetLevel A) :
    letI := Atlas
    HasMFDerivAt Iz Ia incl x ((Read(x)).symm.toContinuousLinearMap.comp
      ((facetLevelTangentKernel A x.val).subtypeL.comp (Lin x).toContinuousLinearMap)) :=
  facetZeroAmbientInclusion_hasMFDerivAt A hP hV x

theorem raw_literal_native_mfderiv (x : facetLevel A) :
    letI := Atlas
    (Read(x)).toContinuousLinearMap.comp (D(x)) =
      (facetLevelTangentKernel A x.val).subtypeL.comp (Lin x).toContinuousLinearMap :=
  facetZeroAmbientInclusion_mfderiv_readout A hP hV x

theorem raw_literal_native_mfderiv_injective (x : facetLevel A) :
    letI := Atlas
    Injective (D(x)) :=
  facetZeroAmbientInclusion_mfderiv_injective A hP hV x

theorem raw_literal_native_full_range (x : facetLevel A) :
    letI := Atlas
    ((Read(x)).toContinuousLinearMap.comp (D(x))).range =
      (fderiv ℝ (facetRestrictedMoment A) x.val).ker :=
  facetZeroAmbientInclusion_mfderiv_range_eq_fderiv_ker A hP hV x

theorem raw_native_tangents_are_dnu_zero (x : facetLevel A) :
    letI := Atlas
    ∀ v : TangentSpace Iz x,
      fderiv ℝ (facetRestrictedMoment A) x.val (Read(x) (D(x) v)) = 0 := by
  letI := Atlas
  intro v
  have hv : Read(x) (D(x) v) ∈ ((Read(x)).toContinuousLinearMap.comp (D(x))).range := ⟨v,rfl⟩
  rw [raw_literal_native_full_range A hP hV] at hv
  exact hv

theorem raw_all_actual_dnu_zero_directions_realized (x : facetLevel A) (v : Eamb)
    (hv : fderiv ℝ (facetRestrictedMoment A) x.val v = 0) :
    letI := Atlas
    ∃ u : TangentSpace Iz x, Read(x) (D(x) u) = v := by
  letI := Atlas
  have hh : v ∈ (fderiv ℝ (facetRestrictedMoment A) x.val).ker := hv
  rw [← raw_literal_native_full_range A hP hV] at hh
  exact hh

#print axioms raw_actual_closed_embedding
#print axioms raw_actual_smooth_inclusion
#print axioms raw_actual_coordinate_formula
#print axioms raw_actual_tangent_equiv
#print axioms raw_actual_native_inclusion_derivative
#print axioms raw_literal_native_mfderiv
#print axioms raw_literal_native_mfderiv_injective
#print axioms raw_literal_native_full_range
#print axioms raw_native_tangents_are_dnu_zero
#print axioms raw_all_actual_dnu_zero_directions_realized
end RawActualFacetZeroNativeInclusion
