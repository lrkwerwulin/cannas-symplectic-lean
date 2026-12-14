import CannasHarness.Chapter29ActualFacetAuthorQuotientSmoothSections

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace RawActualFacetAuthorQuotientSmooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorVertexPositiveSection
open CannasHarness.Chapter29ActualFacetAuthorQuotientFixedScale
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
open CannasHarness.Chapter29ActualFacetAuthorQuotientSmoothSections
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "W" => facetAuthorLevel A
local notation "QW" => Quotient (facetAuthorOrbitRel A)
local notation "QZ" => Quotient (facetOrbitRel A)
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : W → QW)
local notation "πz" => facetActualOrbitProject A
local notation "IL" => 𝓘(ℝ,facetZeroModel A)
local notation "IQ" => 𝓘(ℝ,K → ℂ)
local notation "AW" => facetAuthorZeroChartedSpace A hP hV
local notation "ZW" => facetZeroNativeChartedSpace A hP hV
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "FD" => facetAuthorQuotientDiffeomorph A hP hInt
local notation "WC" => facetAuthorQuotientFixedChart A
local notation "Mark" => FacetQuotientVertexMark A
local notation "At" => facetQuotientActualMarkAt A hP hInt

theorem raw_author_original_quotient_has_native_manifold :
    letI := AQ
    IsManifold IQ ∞ QW :=
  facetAuthorQuotientNative_isManifold A hP hInt

theorem raw_exact_earlier_F_author_native_smooth :
    letI := AQ
    letI := ZQ
    ContMDiff IQ IQ ∞ (FQ : QW → QZ) := by
  letI := AQ
  letI := ZQ
  exact (FD).contMDiff

theorem raw_exact_earlier_F_inverse_author_native_smooth :
    letI := AQ
    letI := ZQ
    ContMDiff IQ IQ ∞ ((FQ).symm : QZ → QW) := by
  letI := AQ
  letI := ZQ
  exact (FD).symm.contMDiff

theorem raw_author_preferred_chart_explicit_coordinates (x y : QW) (k : K) :
    letI := AQ
    chartAt (K → ℂ) x y k = Real.sqrt (2 * Real.pi) • WC (At (FQ x)) y k := by
  letI := AQ
  exact congrFun (facetAuthorQuotientNative_chartAt_value A hP hInt x y) k

theorem raw_actual_authored_fixed_chart_native_smooth (m : Mark) :
    letI := AQ
    ContMDiffOn IQ IQ ∞ (WC m) (WC m).source :=
  facetAuthorQuotientFixedChart_contMDiffOn A hP hInt m

theorem raw_actual_authored_fixed_chart_native_inverse_smooth (m : Mark) :
    letI := AQ
    ContMDiffOn IQ IQ ∞ (WC m).symm (WC m).target :=
  facetAuthorQuotientFixedChart_symm_contMDiffOn A hP hInt m

theorem raw_authors_literal_projection_is_native_smooth :
    letI := AW
    letI := AQ
    ContMDiff IL IQ ∞ πw :=
  facetAuthorOrbitProjection_contMDiff A hP hInt

theorem raw_authors_literal_projection_native_differential_conjugacy (w : W) :
    letI := AW
    letI := AQ
    letI := ZW
    letI := ZQ
    (mfderiv IQ IQ (FQ : QW → QZ) (πw w)).comp (mfderiv IL IQ πw w) =
      (mfderiv IL IQ πz (L w)).comp (mfderiv IL IL (L : W → facetLevel A) w) :=
  facetAuthorOrbitProjection_mfderiv_compare A hP hInt w

theorem raw_authors_literal_projection_native_differential_onto (w : W) :
    letI := AW
    letI := AQ
    Surjective (mfderiv IL IQ πw w) :=
  facetAuthorOrbitProjection_mfderiv_surjective A hP hInt w

theorem raw_authors_literal_positive_radial_parameter_native_smooth (m : Mark) :
    letI := AW
    ContMDiff 𝓘(ℝ,(facetPhysicalActive A m.vertex → ℂ)) IL ∞
      (fun u : facetAuthorQuotientRadialOpens A m ↦
        (facetAuthorVertexPositiveSection A m.vertex m.isVertex m.dual u).val) :=
  facetAuthorVertexPositiveSection_contMDiff A hP hInt m

theorem raw_authors_actual_local_section_through_arbitrary_point (w : W) :
    letI := AW
    letI := AQ
    ∃ (m : Mark) (q : facetAuthorQuotientChartOpens A m)
      (s : facetAuthorQuotientChartOpens A m → W),
      q.val = πw w ∧ ContMDiff IQ IL ∞ s ∧ s q = w ∧ ∀ y, πw (s y) = y.val :=
  facetAuthorOrbitProjection_exists_pointedSection A hP hInt w

theorem raw_authors_rescaled_fixed_model_chart_inverse (m : Mark) (u : K → ℂ) :
    FQ ((WC m).symm u) =
      (facetQuotientFixedComplexChart A m).symm (Real.sqrt (2 * Real.pi) • u) :=
  facetAuthorQuotientFixedChart_symm_dilation A m u

#print axioms raw_author_original_quotient_has_native_manifold
#print axioms raw_exact_earlier_F_author_native_smooth
#print axioms raw_exact_earlier_F_inverse_author_native_smooth
#print axioms raw_author_preferred_chart_explicit_coordinates
#print axioms raw_actual_authored_fixed_chart_native_smooth
#print axioms raw_actual_authored_fixed_chart_native_inverse_smooth
#print axioms raw_authors_literal_projection_is_native_smooth
#print axioms raw_authors_literal_projection_native_differential_conjugacy
#print axioms raw_authors_literal_projection_native_differential_onto
#print axioms raw_authors_literal_positive_radial_parameter_native_smooth
#print axioms raw_authors_actual_local_section_through_arbitrary_point
#print axioms raw_authors_rescaled_fixed_model_chart_inverse
end RawActualFacetAuthorQuotientSmooth
