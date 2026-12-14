import CannasHarness.Chapter29ActualFacetZeroNativeAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module Topology
open scoped ContDiff Manifold
namespace RawActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetAllZeroSliceCharts
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroFixedModelCharts
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local instance rawFacetAtlasTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance rawFacetAtlasTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

local notation "H" => facetZeroModel A
local notation "Atlas" => facetZeroNativeChartedSpace A hP hV
local notation "Normal" => facetAllNativeZeroRegularChart A hP hV

include hP hV in
theorem raw_native_fderiv_common_rank (x : facetLevel A) :
    finrank ℝ ((fderiv ℝ (facetRestrictedMoment A) x.val).ker) =
      2 * Fintype.card ↥A.indices - finrank ℝ (facetRestrictedMomentTarget A) := by
  rw [facetRestrictedMoment_fderiv,← facetZeroModelDimension_eq]
  exact facetZeroNativeJet_kernel_finrank A hP hV x

include hP hV in
theorem raw_fixed_model_equiv_derived (x : facetLevel A) :
    Nonempty (facetLevelTangentKernel A x.val ≃L[ℝ]
      (Fin (2 * Fintype.card ↥A.indices - finrank ℝ (facetRestrictedMomentTarget A)) → ℝ)) := by
  rw [← facetZeroModelDimension_eq A]
  exact ⟨facetZeroModelEquiv A hP hV x⟩

theorem raw_no_changed_topology :
    Topology.IsInducing (Subtype.val : facetLevel A → (↥A.indices → ℂ)) :=
  Topology.IsInducing.subtypeVal

include hP hV in
theorem raw_has_actual_native_charted :
    Nonempty (ChartedSpace H (facetLevel A)) :=
  ⟨Atlas⟩

theorem raw_source_is_actual_inherited_window (x : facetLevel A) :
    letI := Atlas
    (chartAt H x).source = (Subtype.val : facetLevel A → (↥A.indices → ℂ)) ⁻¹'
      (Normal x).coordinates.source := rfl

theorem raw_chart_unique_actual_inverse (x : facetLevel A) (u : H) :
    letI := Atlas
    u ∈ (chartAt H x).target →
      ((chartAt H x).symm u).val = (Normal x).coordinates.symm (0,(facetZeroModelEquiv A hP hV x).symm u) := by
  letI := Atlas
  intro hu
  change (facetZeroModelEquiv A hP hV x).symm u ∈ (facetAllZeroSliceChart A hP hV x).target at hu
  exact CannasHarness.Chapter29ActualFacetZeroSliceChart.facetZeroSliceChart_inv_val A (Normal x)
    ((facetZeroModelEquiv A hP hV x).symm u) hu

theorem raw_exact_two_smooth_directions (x y : facetLevel A) :
    letI := Atlas
    let T := (chartAt H x).symm.trans (chartAt H y)
    ContDiffOn ℝ ∞ T T.source ∧ ContDiffOn ℝ ∞ T.symm T.target :=
  ⟨facetZeroFixedModelChange_smooth A hP hV x y,facetZeroFixedModelChange_symm_smooth A hP hV x y⟩

theorem raw_actual_native_manifold :
    letI := Atlas
    IsManifold (𝓘(ℝ, H)) ∞ (facetLevel A) :=
  facetZeroNative_isManifold A hP hV

theorem raw_actual_global_chart_family :
    letI := Atlas
    atlas H (facetLevel A) = range (facetZeroFixedModelChart A hP hV) := rfl

theorem raw_center_and_ambient_smooth_inverse (x : facetLevel A) :
    letI := Atlas
    chartAt H x x = 0 ∧
      ContDiffOn ℝ ∞ (fun u ↦ ((chartAt H x).symm u).val) (chartAt H x).target :=
  ⟨facetZeroNative_chartAt_center A hP hV x,facetZeroFixedModelChart_ambientInv_smooth A hP hV x⟩

#print axioms raw_native_fderiv_common_rank
#print axioms raw_fixed_model_equiv_derived
#print axioms raw_no_changed_topology
#print axioms raw_has_actual_native_charted
#print axioms raw_source_is_actual_inherited_window
#print axioms raw_chart_unique_actual_inverse
#print axioms raw_exact_two_smooth_directions
#print axioms raw_actual_native_manifold
#print axioms raw_actual_global_chart_family
#print axioms raw_center_and_ambient_smooth_inverse
end RawActualFacetZeroNativeAtlas
