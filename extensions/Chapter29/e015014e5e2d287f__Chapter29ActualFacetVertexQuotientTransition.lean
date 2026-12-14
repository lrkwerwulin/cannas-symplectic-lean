import CannasHarness.Chapter29ActualFacetVertexQuotientChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetVertexQuotientTransition
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetVertexQuotientChart

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v w : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (hw : w ∈ P.extremePoints ℝ) (D : FacetVertexIntegralDual A v) (D' : FacetVertexIntegralDual A w)

local notation "V" => (facetPhysicalActive A v → ℂ)
local notation "W" => (facetPhysicalActive A w → ℂ)
local notation "Bv" => facetVertexRadialBase A v hv D
local notation "Gv" => facetVertexRadialTuple A v hv D
local notation "Sv" => facetVertexPositiveSection A v hv D
local notation "Chv" => facetVertexQuotientChart A v hv D
local notation "Chw" => facetVertexQuotientChart A w hw D'

/-- Actual chart transition on the same original quotient. -/
def facetVertexQuotientTransition : OpenPartialHomeomorph V W :=
  (Chv).symm.trans Chw

local notation "T" => facetVertexQuotientTransition A v w hv hw D D'

/-- Domain readout: the positive representative in the first chart must lie
in the second genuine lifted vertex window. These are exactly the required
nonzero coordinates; no arbitrary intersection of replaced quotients. -/
theorem facetVertexQuotientTransition_source :
    (T).source = {u : V | u ∈ Bv ∧ ∀ j : facetPhysicalInactive A w, Gv u j.val ≠ 0} := by
  ext u
  rw [facetVertexQuotientTransition,OpenPartialHomeomorph.trans_source]
  change (u ∈ Bv ∧ (Chv).symm u ∈ facetVertexQuotientWindow A w) ↔
    (u ∈ Bv ∧ ∀ j : facetPhysicalInactive A w, Gv u j.val ≠ 0)
  constructor
  · rintro ⟨hu,hw'⟩
    rw [facetVertexQuotientChart_symm_apply A v hv D hu] at hw'
    exact ⟨hu,(facetActualOrbitProject_mem_vertexWindow A w (Sv ⟨u,hu⟩).val).mp hw'⟩
  · rintro ⟨hu,hσ⟩
    refine ⟨hu,?_⟩
    rw [facetVertexQuotientChart_symm_apply A v hv D hu]
    exact (facetActualOrbitProject_mem_vertexWindow A w (Sv ⟨u,hu⟩).val).mpr hσ

/-- The transition is literally re-normalization and active readout in the
other window, applied to the same positive representative. -/
theorem facetVertexQuotientTransition_apply {u : V} (hu : u ∈ Bv)
    (hσ : (Sv ⟨u,hu⟩).val ∈ facetVertexLevelWindow A w) :
    T u = (facetVertexWindowCut A w hw D' ⟨(Sv ⟨u,hu⟩).val,hσ⟩).val := by
  change Chw ((Chv).symm u) = _
  rw [facetVertexQuotientChart_symm_apply A v hv D hu]
  exact facetVertexQuotientChart_on_projection A w hw D' ⟨(Sv ⟨u,hu⟩).val,hσ⟩

theorem facetVertexQuotientTransition_symm :
    (T).symm = facetVertexQuotientTransition A w v hw hv D' D := by
  exact OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm _ _

#print axioms facetVertexQuotientTransition
#print axioms facetVertexQuotientTransition_source
#print axioms facetVertexQuotientTransition_apply
#print axioms facetVertexQuotientTransition_symm
end CannasHarness.Chapter29ActualFacetVertexQuotientTransition
