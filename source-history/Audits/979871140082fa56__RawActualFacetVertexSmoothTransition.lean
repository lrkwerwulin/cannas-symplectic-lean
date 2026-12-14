import CannasHarness.Chapter29ActualFacetVertexSmoothTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetVertexQuotientTransition
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge
open CannasHarness.Chapter29ActualFacetVertexSmoothTransition

namespace RawActualFacetVertexSmoothTransition

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v w : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (hw : w ∈ P.extremePoints ℝ) (D : FacetVertexIntegralDual A v)
  (D' : FacetVertexIntegralDual A w)

theorem raw_polynomial_physicalCovector :
    ContDiff ℝ ∞ (fun u : facetPhysicalActive A v → ℂ ↦ facetVertexAffineCovector A v hv D u) :=
  facetVertexAffineCovector_contDiff A v hv D

theorem raw_real_inactive_sqrt (j : facetPhysicalInactive A v) :
    ContDiffOn ℝ ∞ (fun u : facetPhysicalActive A v → ℂ ↦ Real.sqrt
      (2 * (A.bounds j.val.val - facetVertexAffineCovector A v hv D u (realRow (A.rows j.val.val)))))
      (facetVertexRadialBase A v hv D) :=
  facetVertexInactiveRadius_contDiffOn A v hv D j

theorem raw_positive_rep_smooth (hP : IsCompact P) (hV : FacetVertexActiveIndependent A) :
    letI := facetZeroNativeChartedSpace A hP hV
    ContMDiff 𝓘(ℝ,facetPhysicalActive A v → ℂ) 𝓘(ℝ,facetZeroModel A) ∞
      (fun u : facetVertexRadialOpens A v hv D ↦ (facetVertexPositiveSection A v hv D u).val) :=
  facetVertexPositiveSection_contMDiff_level A v hv D hP hV

theorem raw_ambient_cut_same_gauge (z : facetVertexLevelWindow A v) :
    (fun i : facetPhysicalActive A v ↦
        ((((facetVertexAmbientGauge A v D ⟨z.val.val,z.property⟩).val i.val)⁻¹ : Circle) : ℂ) *
           z.val.val i.val) = (facetVertexWindowCut A v hv D z).val :=
  facetVertexAmbientCut_on_level A v D hv z

theorem raw_transition_actual_full_domain :
    ContDiffOn ℝ ∞
      (fun u ↦ (facetVertexQuotientChart A w hw D') ((facetVertexQuotientChart A v hv D).symm u))
      {u | u ∈ facetVertexRadialBase A v hv D ∧ ∀ j : facetPhysicalInactive A w,
        facetVertexRadialTuple A v hv D u j.val ≠ 0} := by
  rw [← facetVertexQuotientTransition_source A v w hv hw D D']
  exact facetVertexQuotientTransition_contDiffOn A v w hv hw D D'

theorem raw_transition_actual_inverse :
    ContDiffOn ℝ ∞
      (fun u ↦ (facetVertexQuotientChart A v hv D) ((facetVertexQuotientChart A w hw D').symm u))
      ((facetVertexQuotientChart A v hv D).symm.trans (facetVertexQuotientChart A w hw D')).target :=
  facetVertexQuotientTransition_symm_contDiffOn A v w hv hw D D'

#print axioms raw_polynomial_physicalCovector
#print axioms raw_real_inactive_sqrt
#print axioms raw_positive_rep_smooth
#print axioms raw_ambient_cut_same_gauge
#print axioms raw_transition_actual_full_domain
#print axioms raw_transition_actual_inverse
end RawActualFacetVertexSmoothTransition
