import CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit

namespace RawActualFacetOriginalQuotientProjectionSplit

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
  (m : FacetQuotientVertexMark A)

local notation "Iz" => 𝓘(ℝ,facetZeroModel A)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "ZA" => facetZeroNativeChartedSpace A hP
  (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "π" => facetActualOrbitProject A
local notation "Mk" => (Quotient.mk (facetOrbitRel A) : facetLevel A → facetQuotient A)

theorem raw_literal_mk_is_smooth :
    letI := ZA
    letI := QA
    ContMDiff Iz Iq ∞ Mk :=
  facetActualOrbitProject_contMDiff A hP hInt

theorem raw_actual_window_section_covers (z : facetQuotientLevelOpens A m)
    (x : facetQuotientChartOpens A m) :
    Mk (facetQuotientPointedSection A m z x) = x.val :=
  facetQuotientPointedSection_project A m z x

theorem raw_actual_window_section_through_given_level (z : facetQuotientLevelOpens A m) :
    facetQuotientPointedSection A m z (facetQuotientProjectedLevelWindowPoint A m z) = z.val :=
  facetQuotientPointedSection_at_projected A m z

theorem raw_actual_window_section_smooth (z : facetQuotientLevelOpens A m) :
    letI := ZA
    letI := QA
    ContMDiff Iq Iz ∞ (facetQuotientPointedSection A m z) :=
  facetQuotientPointedSection_contMDiff A m hP hInt z

theorem raw_literal_mk_split_native_tangent (z : facetLevel A) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq Mk z).comp (facetActualOrbitProjectionSplitLinear A hP hInt z) =
      ContinuousLinearMap.id ℝ (TangentSpace Iq (Mk z)) :=
  facetActualOrbitProjectionSplitLinear_comp A hP hInt z

theorem raw_literal_mk_native_tangent_onto (z : facetLevel A) :
    letI := ZA
    letI := QA
    Surjective (mfderiv Iz Iq Mk z) :=
  facetActualOrbitProject_mfderiv_surjective A hP hInt z

theorem raw_literal_mk_real_rank (z : facetLevel A) :
    letI := ZA
    letI := QA
    Module.finrank ℝ (mfderiv Iz Iq Mk z).toLinearMap.range = 2 * Fintype.card K :=
  facetActualOrbitProject_mfderiv_realRank A hP hInt z

#print axioms raw_literal_mk_is_smooth
#print axioms raw_actual_window_section_covers
#print axioms raw_actual_window_section_through_given_level
#print axioms raw_actual_window_section_smooth
#print axioms raw_literal_mk_split_native_tangent
#print axioms raw_literal_mk_native_tangent_onto
#print axioms raw_literal_mk_real_rank
end RawActualFacetOriginalQuotientProjectionSplit
