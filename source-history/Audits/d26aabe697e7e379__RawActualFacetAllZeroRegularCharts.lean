import CannasHarness.Chapter29ActualFacetAllZeroRegularCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff
namespace RawActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P)

local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

local instance rawAllZeroTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance rawAllZeroTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

include hP in
theorem raw_actual_same_row_labels_at_true_vertex (q : V) (hq : q ∈ P) :
    ∃ v ∈ P.extremePoints ℝ, ∃ f : facetPhysicalActive A q ↪ facetPhysicalActive A v,
      ∀ i, (f i).val = i.val :=
  facetActualActiveEmbedding_to_original_vertex A hP q hq

theorem raw_native_zero_has_original_radius_equations (x : ↥A.indices → ℂ) :
    facetRestrictedMoment A x = 0 ↔ ∃ q ∈ P, ∀ i : ↥A.indices,
      Complex.normSq (x i) = 2 * (A.bounds i.val - q (realRow (A.rows i.val))) :=
  facetRestrictedMoment_zero_iff_exists_physical_graph A x

include hP in
theorem raw_unique_physical_covector_from_true_native_zero (x : ↥A.indices → ℂ)
    (hx : facetRestrictedMoment A x = 0) :
    ∃! q : V, q ∈ P ∧ ∀ i : ↥A.indices,
      Complex.normSq (x i) = 2 * (A.bounds i.val - q (realRow (A.rows i.val))) := by
  obtain ⟨q,hq⟩ := (facetRestrictedMoment_zero_iff_exists_physical_graph A x).mp hx
  exact ⟨q,hq,fun r hr ↦ facetFeasibleCovectorGraph_unique A hP x r q hr hq⟩

include hP in
theorem raw_native_physical_readout_exact_original_range :
    range (facetPhysicalMomentAtZero A) = P :=
  facetPhysicalMomentAtZero_range A hP

include hP in
theorem raw_native_readout_correct_for_same_actual_phase (x : facetLevel A)
    (g : (facetPhaseNormal A).ker) :
    facetPhysicalMomentAtZero A (facetLevelRotation A g.val x) = facetPhysicalMomentAtZero A x :=
  facetPhysicalMomentAtZero_phase A hP x g.val

variable (hV : ∀ v ∈ P.extremePoints ℝ, LinearIndependent ℝ
  (fun i : facetPhysicalActive A v ↦ realRow (A.rows i.val.val)))

include hP hV in
theorem raw_only_global_vertex_assumption_native_onto (x : ↥A.indices → ℂ)
    (hx : facetRestrictedMoment A x = 0) :
    Surjective (fderiv ℝ (facetRestrictedMoment A) x) :=
  facetAllNativeZero_fderiv_onto A hP hV x hx

include hP hV in
theorem raw_actual_IFT_chart_at_every_same_zero (x : facetLevel A) :
    Nonempty (FacetRegularChart A x) :=
  ⟨facetAllNativeZeroRegularChart A hP hV x⟩

variable (B : ActualPrimitiveFacetPresentation K J P) (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

include hP in
theorem raw_unrenamed_covector_after_actual_normal_relabeling (x : facetLevel A) :
    facetPhysicalMomentAtZero B (facetLevelHomeomorph A B e he x) = facetPhysicalMomentAtZero A x :=
  facetPhysicalMomentAtZero_relabel A B e he hP x

include hP hV in
theorem raw_actual_pair_of_all_zero_IFT_charts (x : facetLevel A) :
    Nonempty (FacetRegularChart A x × FacetRegularChart B (facetLevelHomeomorph A B e he x)) :=
  ⟨facetAllNativeZeroRegularChart_pair A B e he hP hV x⟩

#print axioms raw_actual_same_row_labels_at_true_vertex
#print axioms raw_native_zero_has_original_radius_equations
#print axioms raw_unique_physical_covector_from_true_native_zero
#print axioms raw_native_physical_readout_exact_original_range
#print axioms raw_native_readout_correct_for_same_actual_phase
#print axioms raw_only_global_vertex_assumption_native_onto
#print axioms raw_actual_IFT_chart_at_every_same_zero
#print axioms raw_unrenamed_covector_after_actual_normal_relabeling
#print axioms raw_actual_pair_of_all_zero_IFT_charts
end RawActualFacetAllZeroRegularCharts
