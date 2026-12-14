import CannasHarness.Chapter29ActualFacetRegularFromActiveSupport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff
namespace RawActualFacetConstructedRegularChart
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetRegularFiniteSplit
open CannasHarness.Chapter29ActualFacetConstructedRegularChart
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local instance rawRegularTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance
local instance rawRegularTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

variable (z : facetLevel A) (h : Surjective (fderiv ℝ (facetRestrictedMoment A) z.val))

include h in
private theorem rawNativeSurj : Surjective (facetRestrictedMomentJet A z.val) := by
  rw [← facetRestrictedMoment_fderiv]
  exact h

local notation "C" => facetConstructedRegularChart A z (rawNativeSurj A z h)

def raw_make_native_regular_chart : FacetRegularChart A z := C

theorem raw_constructed_chart_uses_exact_native_moment (x : ↥A.indices → ℂ) :
    ((C).coordinates x).1 = facetRestrictedMoment A x :=
  (C).moment_coordinate x

theorem raw_constructed_chart_inverse_slice_jet :
    HasFDerivAt (fun u ↦ (C).coordinates.symm (0,u))
      (facetLevelTangentKernel A z.val).subtypeL 0 :=
  (C).inverse_slice_jet

theorem raw_constructed_inverse_smooth_on_entire_target :
    ContDiffOn ℝ ∞ ((C).coordinates.symm) ((C).coordinates.target) :=
  (C).inverse_smooth

theorem raw_constructed_chart_exact_allowed_slice
    (x : ↥A.indices → ℂ) (hx : x ∈ (C).coordinates.source) :
    facetAffineKernelLevel A x ↔ ∃ u : facetLevelTangentKernel A z.val,
      (0,u) ∈ (C).coordinates.target ∧ (C).coordinates.symm (0,u) = x := by
  constructor
  · intro hz
    let H := (C).coordinates
    have h0 := (facetConstructedRegularChart_exact_zero_slice A z (rawNativeSurj A z h) x).mp hz
    have he : H x = (0,(H x).2) := Prod.ext h0 rfl
    exact ⟨(H x).2,he ▸ H.map_source hx,he ▸ H.left_inv hx⟩
  · rintro ⟨u,hu,hux⟩
    apply (facetConstructedRegularChart_exact_zero_slice A z (rawNativeSurj A z h) x).mpr
    rw [← hux,(C).coordinates.right_inv hu]

variable (B : ActualPrimitiveFacetPresentation K J P) (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

def raw_paired_actual_charts_from_one_native_regular_point :
    FacetRegularChart A z × FacetRegularChart B (facetLevelHomeomorph A B e he z) :=
  facetConstructedRegularChart_pair A z (rawNativeSurj A z h) B e he

theorem raw_active_independence_suffices_for_actual_native_surjectivity
    (x : ↥A.indices → ℂ) (q : (K → ℝ) →L[ℝ] ℝ)
    (hGraph : facetFeasibleCovectorGraph A x q)
    (hActive : LinearIndependent ℝ (fun i : facetPhysicalActive A q ↦ realRow (A.rows i.val.val))) :
    Surjective (fderiv ℝ (facetRestrictedMoment A) x) := by
  rw [facetRestrictedMoment_fderiv]
  exact facetRestrictedMomentJet_onto_of_physical_active A x q hGraph hActive

theorem raw_actual_feasible_radii_and_actual_active_support_make_chart
    (x : ↥A.indices → ℂ) (q : (K → ℝ) →L[ℝ] ℝ)
    (hGraph : facetFeasibleCovectorGraph A x q)
    (hActive : LinearIndependent ℝ (fun i : facetPhysicalActive A q ↦ realRow (A.rows i.val.val))) :
    Nonempty (FacetRegularChart A ⟨x,facetFeasibleGraph_native_zero A x q hGraph⟩) :=
  ⟨facetConstructedRegularChart_of_actual_active_support A x q hGraph hActive⟩

#print axioms raw_make_native_regular_chart
#print axioms raw_constructed_chart_uses_exact_native_moment
#print axioms raw_constructed_chart_inverse_slice_jet
#print axioms raw_constructed_inverse_smooth_on_entire_target
#print axioms raw_constructed_chart_exact_allowed_slice
#print axioms raw_paired_actual_charts_from_one_native_regular_point
#print axioms raw_active_independence_suffices_for_actual_native_surjectivity
#print axioms raw_actual_feasible_radii_and_actual_active_support_make_chart
end RawActualFacetConstructedRegularChart
