import CannasHarness.Chapter29ActualFacetVertexQuotientTransition
import CannasHarness.Chapter29ActualFacetVertexSmoothRadial
import CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetVertexSmoothTransition
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexQuotientTransition
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetVertexSmoothAmbientGauge

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (v w : (K → ℝ) →L[ℝ] ℝ) (hv : v ∈ P.extremePoints ℝ)
  (hw : w ∈ P.extremePoints ℝ) (D : FacetVertexIntegralDual A v) (D' : FacetVertexIntegralDual A w)

local notation "V" => (facetPhysicalActive A v → ℂ)
local notation "W" => (facetPhysicalActive A w → ℂ)
local notation "E" => (↥A.indices → ℂ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)
local notation "IE" => 𝓘(ℝ,E)
local notation "Bv" => facetVertexRadialBase A v hv D
local notation "Gv" => facetVertexRadialTuple A v hv D
local notation "Sv" => facetVertexPositiveSection A v hv D
local notation "Aw" => facetVertexAmbientWindow A w
local notation "T" => facetVertexQuotientTransition A v w hv hw D D'

def facetVertexTransitionOpenSource : Opens V := ⟨(T).source,(T).open_source⟩

local notation "S" => facetVertexTransitionOpenSource A v w hv hw D D'

theorem facetVertexTransitionOpenSource_mem {u : V} (hu : u ∈ S) :
    u ∈ Bv ∧ Gv u ∈ Aw := by
  exact (Set.ext_iff.mp (facetVertexQuotientTransition_source A v w hv hw D D') u).mp hu

/-- The positive first representative lands in the actual ambient domain
needed by the second gauge precisely on the already verified overlap. -/
def facetVertexTransitionAmbientRepresentative (u : S) : Aw :=
  ⟨Gv u.val,(facetVertexTransitionOpenSource_mem A v w hv hw D D' u.property).2⟩

local notation "Rep" => facetVertexTransitionAmbientRepresentative A v w hv hw D D'

theorem facetVertexTransitionAmbientRepresentative_contMDiff :
    ContMDiff IV IE ∞ Rep := by
  apply (ContMDiff.subtypeVal_comp_iff Aw Rep).mp
  intro u
  have hu := (facetVertexTransitionOpenSource_mem A v w hv hw D D' u.property).1
  have hG := (facetVertexRadialTuple_contDiffOn A v hv D).contDiffAt
    ((facetVertexRadialBase_isOpen A v hv D).mem_nhds hu)
  exact contMDiffAt_subtype_iff.mpr (contMDiffAt_iff_contDiffAt.mpr hG)

/-- Formula for the entire transition in terms of the exact same checked
positive section and the signed ambient normalization at the second vertex. -/
theorem facetVertexTransition_eq_ambientCut (u : S) :
    T u.val = facetVertexAmbientCut A w D' (Rep u) := by
  have hu := facetVertexTransitionOpenSource_mem A v w hv hw D D' u.property
  have hs : (Sv ⟨u.val,hu.1⟩).val ∈ facetVertexLevelWindow A w := hu.2
  rw [facetVertexQuotientTransition_apply A v w hv hw D D' hu.1 hs]
  exact (facetVertexAmbientCut_on_level A w D' hw ⟨(Sv ⟨u.val,hu.1⟩).val,hs⟩).symm

theorem facetVertexTransition_restrict_contMDiff :
    ContMDiff IV IW ∞ (fun u : S ↦ T u.val) := by
  have he : (fun u : S ↦ T u.val) = facetVertexAmbientCut A w D' ∘ Rep :=
    funext (facetVertexTransition_eq_ambientCut A v w hv hw D D')
  rw [he]
  exact (facetVertexAmbientCut_contMDiff A w D').comp
    (facetVertexTransitionAmbientRepresentative_contMDiff A v w hv hw D D')

/-- Native smoothness on the entire actual overlap, even where some of the
other genuine active coordinates collapse. Inactive denominators alone
occur and are nonzero by the exact source computation. -/
theorem facetVertexQuotientTransition_contDiffOn :
    ContDiffOn ℝ ∞ (T : V → W) (T).source := by
  intro u hu
  let x : S := ⟨u,hu⟩
  have hm := facetVertexTransition_restrict_contMDiff A v w hv hw D D' x
  exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hm)).contDiffWithinAt

theorem facetVertexQuotientTransition_symm_contDiffOn :
    ContDiffOn ℝ ∞ ((T).symm : W → V) (T).target := by
  have h := facetVertexQuotientTransition_contDiffOn A w v hw hv D' D
  rw [← facetVertexQuotientTransition_symm A v w hv hw D D'] at h
  exact h

#print axioms facetVertexTransitionOpenSource_mem
#print axioms facetVertexTransitionAmbientRepresentative_contMDiff
#print axioms facetVertexTransition_eq_ambientCut
#print axioms facetVertexTransition_restrict_contMDiff
#print axioms facetVertexQuotientTransition_contDiffOn
#print axioms facetVertexQuotientTransition_symm_contDiffOn
end CannasHarness.Chapter29ActualFacetVertexSmoothTransition
