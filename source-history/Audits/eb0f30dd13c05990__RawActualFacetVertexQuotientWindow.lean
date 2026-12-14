import CannasHarness.Chapter29ActualFacetVertexQuotientTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetVertexQuotientTransition

namespace RawActualFacetVertexQuotientWindow

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v w : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (hw : w ∈ P.extremePoints ℝ) (D : FacetVertexIntegralDual A v)
  (D' : FacetVertexIntegralDual A w)

theorem raw_open_image :
    IsOpen (facetActualOrbitProject A '' facetVertexLevelWindow A v) :=
  facetVertexQuotientWindow_isOpen A v

theorem raw_exact_saturation (z : facetLevel A) :
    facetActualOrbitProject A z ∈ facetActualOrbitProject A '' facetVertexLevelWindow A v ↔
      ∀ j : facetPhysicalInactive A v, z.val j.val ≠ 0 :=
  facetActualOrbitProject_mem_vertexWindow A v z

theorem raw_same_projection_open :
    IsOpenQuotientMap (fun z : facetVertexLevelWindow A v ↦
      (⟨facetActualOrbitProject A z.val,⟨z.val,z.property,rfl⟩⟩ :
        facetActualOrbitProject A '' facetVertexLevelWindow A v)) :=
  facetVertexWindowProject_isOpenQuotientMap A v

theorem raw_enough_original_vertices (hP : IsCompact P) (hI : FacetVertexActiveIntegerReadouts A)
    (x : facetQuotient A) :
    ∃ w, ∃ _ : w ∈ P.extremePoints ℝ, ∃ _ : FacetVertexIntegralDual A w,
      x ∈ facetActualOrbitProject A '' facetVertexLevelWindow A w :=
  facetVertexQuotientWindow_chart_data A hP hI x

def raw_same_quotient_window_homeo :
    (facetActualOrbitProject A '' facetVertexLevelWindow A v) ≃ₜ
      facetVertexRadialBase A v hv D :=
  facetVertexQuotientWindowHomeomorph A v hv D

theorem raw_exact_chart_sets :
    (facetVertexQuotientChart A v hv D).source =
      facetActualOrbitProject A '' facetVertexLevelWindow A v ∧
    (facetVertexQuotientChart A v hv D).target =
      {u | ∀ i : facetPhysicalInactive A v,
        facetVertexAffineCovector A v hv D u (realRow (A.rows i.val.val)) < A.bounds i.val.val} :=
  ⟨rfl,rfl⟩

theorem raw_chart_actual_project (z : facetVertexLevelWindow A v) :
    facetVertexQuotientChart A v hv D (facetActualOrbitProject A z.val) =
      (facetVertexWindowCut A v hv D z).val :=
  facetVertexQuotientChart_on_projection A v hv D z

theorem raw_inverse_actual_positive_tuple (u : facetVertexRadialBase A v hv D) :
    (facetVertexQuotientChart A v hv D).symm u.val =
      facetActualOrbitProject A (facetVertexPositiveSection A v hv D u).val :=
  facetVertexQuotientChart_symm_apply A v hv D u.property

theorem raw_exact_overlap_formula :
    ((facetVertexQuotientChart A v hv D).symm.trans (facetVertexQuotientChart A w hw D')).source =
      {u | u ∈ facetVertexRadialBase A v hv D ∧
        ∀ i : facetPhysicalInactive A w, facetVertexRadialTuple A v hv D u i.val ≠ 0} :=
  facetVertexQuotientTransition_source A v w hv hw D D'

theorem raw_transition_read_positive (u : facetVertexRadialBase A v hv D)
    (hu : (facetVertexPositiveSection A v hv D u).val ∈ facetVertexLevelWindow A w) :
    facetVertexQuotientChart A w hw D' ((facetVertexQuotientChart A v hv D).symm u.val) =
      (facetVertexWindowCut A w hw D' ⟨(facetVertexPositiveSection A v hv D u).val,hu⟩).val :=
  facetVertexQuotientTransition_apply A v w hv hw D D' u.property hu

#print axioms raw_open_image
#print axioms raw_exact_saturation
#print axioms raw_same_projection_open
#print axioms raw_enough_original_vertices
#print axioms raw_same_quotient_window_homeo
#print axioms raw_exact_chart_sets
#print axioms raw_chart_actual_project
#print axioms raw_inverse_actual_positive_tuple
#print axioms raw_exact_overlap_formula
#print axioms raw_transition_read_positive

end RawActualFacetVertexQuotientWindow
