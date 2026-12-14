import CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas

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
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas

namespace RawActualFacetOriginalQuotientNativeAtlas

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A) (m n : FacetQuotientVertexMark A)

theorem raw_exact_original_chart_source :
    (facetQuotientFixedComplexChart A m).source =
      facetActualOrbitProject A '' facetVertexLevelWindow A m.vertex :=
  facetQuotientFixedComplexChart_source A m

theorem raw_reindex_actual_cut (z : facetVertexLevelWindow A m.vertex) (k : K) :
    facetQuotientFixedComplexChart A m (facetActualOrbitProject A z.val) k =
      (facetVertexWindowCut A m.vertex m.isVertex m.dual z).val
        ((facetQuotientActiveIndexEquiv A m).symm k) := by
  rw [facetQuotientFixedComplexChart_project,facetQuotientComplexCoordinates_apply]

theorem raw_full_fixed_overlap :
    ContDiffOn ℝ ∞
      ((facetQuotientFixedComplexChart A m).symm.trans (facetQuotientFixedComplexChart A n) :
        (K → ℂ) → K → ℂ)
      ((facetQuotientFixedComplexChart A m).symm.trans (facetQuotientFixedComplexChart A n)).source :=
  facetQuotientFixedComplexChange_contDiffOn A m n

theorem raw_same_carrier_native_manifold :
    letI := facetQuotientOriginalChartedSpace A hP hInt
    IsManifold 𝓘(ℝ,K → ℂ) ∞ (facetQuotient A) :=
  facetQuotientOriginal_isManifold A hP hInt

theorem raw_all_actual_charts_in_one_atlas :
    letI := facetQuotientOriginalChartedSpace A hP hInt
    facetQuotientFixedComplexChart A m ∈ atlas (K → ℂ) (facetQuotient A) :=
  facetQuotientFixedComplexChart_mem_atlas A hP hInt m

theorem raw_same_quotient_second_countable : SecondCountableTopology (facetQuotient A) :=
  facetQuotientOriginal_secondCountableTopology A

theorem raw_chart_native_smooth :
    letI := facetQuotientOriginalChartedSpace A hP hInt
    ContMDiffOn 𝓘(ℝ,K → ℂ) 𝓘(ℝ,K → ℂ) ∞ (facetQuotientFixedComplexChart A m)
      (facetQuotientFixedComplexChart A m).source :=
  facetQuotientFixedComplexChart_contMDiffOn A hP hInt m

theorem raw_chart_inv_native_smooth :
    letI := facetQuotientOriginalChartedSpace A hP hInt
    ContMDiffOn 𝓘(ℝ,K → ℂ) 𝓘(ℝ,K → ℂ) ∞ (facetQuotientFixedComplexChart A m).symm
      (facetQuotientFixedComplexChart A m).target :=
  facetQuotientFixedComplexChart_symm_contMDiffOn A hP hInt m

#print axioms raw_exact_original_chart_source
#print axioms raw_reindex_actual_cut
#print axioms raw_full_fixed_overlap
#print axioms raw_same_carrier_native_manifold
#print axioms raw_all_actual_charts_in_one_atlas
#print axioms raw_same_quotient_second_countable
#print axioms raw_chart_native_smooth
#print axioms raw_chart_inv_native_smooth
end RawActualFacetOriginalQuotientNativeAtlas
