import CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace RawActualFacetAuthorPositiveVertexWindow
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
open CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut
open CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (Bint : FacetVertexIntegralDual A v)
local notation "J" => facetPhysicalActive A v
local notation "J₀" => facetPhysicalInactive A v
local notation "U" => (J → ℂ)
local notation "W" => facetAuthorLevel A
local notation "WW" => facetAuthorVertexLevelWindow A v
local notation "QW" => Quotient (facetAuthorOrbitRel A)
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : W → QW)
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "WQ" => facetAuthorVertexAffineCovector A v hv Bint
local notation "ZQ" => facetVertexAffineCovector A v hv Bint
local notation "WB" => facetAuthorVertexRadialBase A v hv Bint
local notation "HW" => facetAuthorVertexWindowHomeomorph A v
local notation "SW" => facetAuthorVertexPositiveSection A v hv Bint
local notation "PW" => facetAuthorVertexWindowPhases A v
local notation "GW" => facetAuthorVertexWindowGauge A v Bint
local notation "NW" => facetAuthorVertexWindowNormalize A v Bint
local notation "CW" => facetAuthorVertexWindowCut A v Bint hv
local notation "ChW" => facetAuthorVertexQuotientChart A v hv Bint

theorem raw_actual_author_affine_coordinate (u : U) (i : J) :
    WQ u (realRow (A.rows i.val.val)) = A.bounds i.val.val - Real.pi * Complex.normSq (u i) :=
  facetAuthorVertexAffineCovector_active A v hv Bint u i

theorem raw_same_physical_q_under_actual_active_scale (u : U) :
    WQ u = ZQ (fun i : J ↦ Real.sqrt (2 * Real.pi) • u i) :=
  facetAuthorVertexAffineCovector_eq_normalized A v hv Bint u

theorem raw_positive_section_actual_author_active_values (u : ↥WB) (i : J) :
    (SW u).val.val i.val = u.val i :=
  facetAuthorVertexPositiveSection_active A v hv Bint u i

theorem raw_positive_section_actual_author_inactive_formula (u : ↥WB) (i : J₀) :
    (SW u).val.val i.val =
      (Real.sqrt ((A.bounds i.val.val - WQ u.val (realRow (A.rows i.val.val))) / Real.pi) : ℂ) :=
  facetAuthorVertexPositiveSection_inactive A v hv Bint u i

theorem raw_positive_section_on_same_P (u : ↥WB) :
    WQ u.val ∈ P ∧ ∀ i : ↥A.indices, WQ u.val (realRow (A.rows i.val)) =
      A.bounds i.val - Real.pi * Complex.normSq ((SW u).val.val i) :=
  facetAuthorVertexRadialTuple_physicalGraph A v hv Bint u

theorem raw_inactive_phase_literal (w : ↥WW) (i : J₀) :
    (PW w i : ℂ) = w.val.val i.val / (‖w.val.val i.val‖ : ℂ) := rfl

theorem raw_actual_original_kernel_gauge_preserved (w : ↥WW) :
    facetVertexWindowGauge A v Bint (HW w) = GW w :=
  facetAuthorVertexWindowGauge_dilation A v Bint w

theorem raw_positive_section_is_gauge_fixed (u : ↥WB) : GW (SW u) = 1 :=
  facetAuthorVertexWindowGauge_section A v Bint hv u

theorem raw_author_cut_detects_same_actual_orbits (w w' : ↥WW) :
    CW w = CW w' ↔ (facetAuthorOrbitRel A).r w.val w'.val :=
  facetAuthorVertexWindowCut_eq_iff_originalOrbit A v Bint hv w w'

theorem raw_author_projected_true_window_open :
    IsOpen (πw '' WW) :=
  facetAuthorVertexQuotientWindow_isOpen A v

theorem raw_author_projected_true_window_saturated :
    πw ⁻¹' (πw '' WW) = WW :=
  facetAuthorVertexQuotientWindow_saturated A v

theorem raw_author_chart_on_same_original_projection (w : ↥WW) (i : J) :
    ChW (πw w.val) i = (NW w).val.val i.val :=
  congrFun (facetAuthorVertexQuotientChart_on_projection A v hv Bint w) i

theorem raw_author_chart_inverse_uses_true_author_section (u : ↥WB) :
    (ChW).symm u.val = πw (SW u).val :=
  facetAuthorVertexQuotientChart_symm_apply A v hv Bint u

theorem raw_author_chart_is_exactly_positive_scalar_rescaled (q : QW) (i : J) :
    Real.sqrt (2 * Real.pi) • ChW q i = facetVertexQuotientChart A v hv Bint (FQ q) i :=
  congrFun (facetAuthorVertexQuotientChart_dilation A v hv Bint q) i

#print axioms raw_actual_author_affine_coordinate
#print axioms raw_same_physical_q_under_actual_active_scale
#print axioms raw_positive_section_actual_author_active_values
#print axioms raw_positive_section_actual_author_inactive_formula
#print axioms raw_positive_section_on_same_P
#print axioms raw_inactive_phase_literal
#print axioms raw_actual_original_kernel_gauge_preserved
#print axioms raw_positive_section_is_gauge_fixed
#print axioms raw_author_cut_detects_same_actual_orbits
#print axioms raw_author_projected_true_window_open
#print axioms raw_author_projected_true_window_saturated
#print axioms raw_author_chart_on_same_original_projection
#print axioms raw_author_chart_inverse_uses_true_author_section
#print axioms raw_author_chart_is_exactly_positive_scalar_rescaled
end RawActualFacetAuthorPositiveVertexWindow
