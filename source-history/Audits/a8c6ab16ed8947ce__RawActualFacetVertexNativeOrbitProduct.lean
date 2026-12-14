import CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient

namespace RawActualFacetVertexNativeOrbitProduct

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "H" => (facetPhaseNormal A).ker
local notation "Lv" => facetQuotientLevelOpens A m
local notation "Ov" => facetQuotientChartOpens A m
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Ih" => 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A m.vertex))
local notation "Ir" => 𝓘(ℝ,facetPhysicalActive A m.vertex → ℂ)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "ZA" => facetZeroNativeChartedSpace A hP
  (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "HA" => facetKernelNativeChartedSpace A m.vertex m.dual
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Φ" => facetVertexWindowOrbitDiffeomorph A m hP hInt
local notation "Ψ" => facetVertexQuotientWindowDiffeomorph A m hP hInt

def raw_original_product :
    letI := ZA
    letI := HA
    Diffeomorph Iz ((Ih).prod Ir) Lv (H × Rv) ∞ :=
  Φ

theorem raw_original_forward (z : Lv) :
    letI := ZA
    letI := HA
    Φ z = (facetVertexWindowGauge A m.vertex m.dual z,
      (facetVertexWindowCut A m.vertex m.isVertex m.dual z : Rv)) :=
  facetVertexWindowOrbitDiffeomorph_apply A m hP hInt z

theorem raw_original_inverse (g : H) (u : Rv) :
    letI := ZA
    letI := HA
    ((Φ).symm (g,u)).val = facetLevelRotation A g.val
      (facetVertexPositiveSection A m.vertex m.isVertex m.dual u).val :=
  rfl

theorem raw_original_group_translation (g : H) (z : Lv) :
    letI := ZA
    letI := HA
    Φ (facetVertexRotateWindow A m.vertex g z) = (g * (Φ z).1,(Φ z).2) :=
  facetVertexWindowOrbitDiffeomorph_equivariant A m hP hInt g z

def raw_original_native_base :
    letI := QA
    Diffeomorph Iq Ir Ov Rv ∞ :=
  Ψ

theorem raw_original_local_projection_is_snd (z : Lv) :
    letI := ZA
    letI := QA
    letI := HA
    Ψ (facetQuotientProjectedLevelWindowPoint A m z) = (Φ z).2 :=
  facetVertexNativeProduct_over_projection A m hP hInt z

theorem raw_original_local_projection_smooth :
    letI := ZA
    letI := QA
    ContMDiff Iz Iq ∞ (fun z : Lv ↦ facetQuotientProjectedLevelWindowPoint A m z) :=
  facetVertexProjectedLevelWindowPoint_contMDiff A m hP hInt

theorem raw_original_base_inverse_project (u : Rv) :
    letI := QA
    ((Ψ).symm u).val =
      Quotient.mk (facetOrbitRel A) (facetVertexPositiveSection A m.vertex m.isVertex m.dual u).val :=
  facetVertexQuotientWindowDiffeomorph_symm_project A m hP hInt u

#print axioms raw_original_product
#print axioms raw_original_forward
#print axioms raw_original_inverse
#print axioms raw_original_group_translation
#print axioms raw_original_native_base
#print axioms raw_original_local_projection_is_snd
#print axioms raw_original_local_projection_smooth
#print axioms raw_original_base_inverse_project
end RawActualFacetVertexNativeOrbitProduct
