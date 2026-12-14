import CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut
import CannasHarness.Chapter29ActualFacetVertexQuotientChart
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualFacetVertexQuotientChart
open CannasHarness.Chapter29ActualFacetAuthorVertexAffineRadius
open CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29ActualFacetAuthorVertexPhaseCut

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (v : (K → ℝ) →L[ℝ] ℝ)
local notation "W" => facetAuthorLevel A
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "U" => (facetPhysicalActive A v → ℂ)
local notation "C" => facetAuthorVertexActiveDilation A v
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : W → QW)
local notation "πz" => facetActualOrbitProject A
local notation "WW" => facetAuthorVertexLevelWindow A v
local notation "HW" => facetAuthorVertexWindowHomeomorph A v
local notation "QWinZ" => facetVertexQuotientWindow A v

/-- Actual image of the actual author's open window under its original
orbit projection, not a substituted local quotient. -/
def facetAuthorVertexQuotientWindow : Set QW := πw '' WW

local notation "QWinW" => facetAuthorVertexQuotientWindow A v

theorem facetAuthorVertexQuotientWindow_eq_preimage : QWinW = FQ ⁻¹' QWinZ := by
  ext q
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨L w,(facetAuthorVertexLevelWindow_mem_iff A v w).mp hw,
      (facetAuthorQuotientHomeomorph_mk A w).symm⟩
  · rintro ⟨z,hz,h⟩
    refine ⟨(L).symm z,(facetAuthorVertexLevelWindow_mem_iff A v _).mpr (by
      rw [(L).apply_symm_apply]
      exact hz),(FQ).injective ?_⟩
    rw [facetAuthorQuotientHomeomorph_mk,(L).apply_symm_apply]
    exact h

theorem facetAuthorVertexQuotientWindow_isOpen : IsOpen QWinW := by
  rw [facetAuthorVertexQuotientWindow_eq_preimage]
  exact (facetVertexQuotientWindow_isOpen A v).preimage (FQ).continuous

theorem facetAuthorVertexQuotientWindow_saturated :
    πw ⁻¹' QWinW = WW := by
  ext w
  rw [mem_preimage,facetAuthorVertexQuotientWindow_eq_preimage,mem_preimage,
    facetAuthorQuotientHomeomorph_mk]
  change πz (L w) ∈ QWinZ ↔ w ∈ WW
  rw [facetActualOrbitProject_mem_vertexWindow]
  exact (facetAuthorVertexLevelWindow_mem_iff A v w).symm

omit v in
theorem facetAuthorVertexQuotientWindow_cover (hP : IsCompact P) (q : QW) :
    ∃ v ∈ P.extremePoints ℝ, q ∈ facetAuthorVertexQuotientWindow A v := by
  obtain ⟨v,hv,hq⟩ := facetVertexQuotientWindow_cover A hP (FQ q)
  refine ⟨v,hv,?_⟩
  rwa [facetAuthorVertexQuotientWindow_eq_preimage]

variable (hv : v ∈ P.extremePoints ℝ) (Bint : FacetVertexIntegralDual A v)
local notation "WB" => facetAuthorVertexRadialBase A v hv Bint
local notation "BH" => facetAuthorVertexBaseHomeomorph A v hv Bint
local notation "CZ" => facetVertexQuotientChart A v hv Bint
local notation "CW" => facetAuthorVertexWindowCut A v Bint hv
local notation "SW" => facetAuthorVertexPositiveSection A v hv Bint
local notation "SZ" => facetVertexPositiveSection A v hv Bint

/-- The literal author's quotient chart: take the true normalized
quotient chart on this same orbit, then divide its active coordinates
by the positive scalar. The forward/inverse formulas below identify it
with the author's independently constructed cut and positive section. -/
def facetAuthorVertexQuotientChart : OpenPartialHomeomorph QW U :=
  ((FQ).transOpenPartialHomeomorph CZ).transHomeomorph (C).symm.toHomeomorph

local notation "ChW" => facetAuthorVertexQuotientChart A v hv Bint

theorem facetAuthorVertexQuotientChart_source : (ChW).source = QWinW := by
  change FQ ⁻¹' (CZ).source = QWinW
  rw [facetVertexQuotientChart_source,facetAuthorVertexQuotientWindow_eq_preimage]

theorem facetAuthorVertexQuotientChart_target : (ChW).target = WB := by
  change C ⁻¹' (CZ).target = WB
  rw [facetVertexQuotientChart_target,facetAuthorVertexRadialBase_eq_preimage]

theorem facetAuthorVertexQuotientChart_dilation (q : QW) :
    C (ChW q) = CZ (FQ q) :=
  (C).apply_symm_apply _

theorem facetAuthorVertexQuotientChart_on_projection (w : ↥WW) :
    ChW (πw w.val) = (CW w).val := by
  apply (C).injective
  rw [facetAuthorVertexQuotientChart_dilation,facetAuthorQuotientHomeomorph_mk]
  change CZ (πz (HW w).val) = (BH (CW w)).val
  rw [facetVertexQuotientChart_on_projection,facetAuthorVertexWindowCut_dilation]

theorem facetAuthorVertexQuotientChart_symm_apply (u : ↥WB) :
    (ChW).symm u.val = πw (SW u).val := by
  apply (FQ).injective
  change FQ ((FQ).symm ((CZ).symm (C u.val))) = FQ (πw (SW u).val)
  rw [(FQ).apply_symm_apply,facetAuthorQuotientHomeomorph_mk]
  change (CZ).symm (BH u).val = πz (HW (SW u)).val
  rw [facetVertexQuotientChart_symm_apply A v hv Bint (BH u).property,
    facetAuthorVertexPositiveSection_dilation A v hv Bint u]

#print axioms facetAuthorVertexQuotientWindow_eq_preimage
#print axioms facetAuthorVertexQuotientWindow_isOpen
#print axioms facetAuthorVertexQuotientWindow_saturated
#print axioms facetAuthorVertexQuotientWindow_cover
#print axioms facetAuthorVertexQuotientChart
#print axioms facetAuthorVertexQuotientChart_source
#print axioms facetAuthorVertexQuotientChart_target
#print axioms facetAuthorVertexQuotientChart_dilation
#print axioms facetAuthorVertexQuotientChart_on_projection
#print axioms facetAuthorVertexQuotientChart_symm_apply
end CannasHarness.Chapter29ActualFacetAuthorVertexQuotientWindow
