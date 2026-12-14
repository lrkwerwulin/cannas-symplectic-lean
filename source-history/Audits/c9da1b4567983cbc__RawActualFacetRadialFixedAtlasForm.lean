import CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace RawActualFacetRadialFixedAtlasForm
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetVertexSmoothRadial
open CannasHarness.Chapter29ActualFacetPositiveSectionAmbientJets
open CannasHarness.Chapter29ActualFacetRadialReducedFormCoefficients
open CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (m : FacetQuotientVertexMark A)
local notation "J" => facetPhysicalActive A m.vertex
local notation "J₀" => facetPhysicalInactive A m.vertex
local notation "X" => (J → ℂ)
local notation "E" => (↥A.indices → ℂ)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Ix" => 𝓘(ℝ,X)
local notation "Ia" => 𝓘(ℝ,E)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Rv" => facetVertexRadialOpens A m.vertex m.isVertex m.dual
local notation "r" => facetVertexRadialTuple A m.vertex m.isVertex m.dual
local notation "S" => facetVertexPositiveSection A m.vertex m.isVertex m.dual
local notation "L" => facetQuotientComplexCoordinates A m
local notation "C" => facetQuotientFixedComplexChart A m
local notation "σ" => facetActualVertexPositiveLevelSection A m
local notation "Inc" => facetZeroAmbientInclusion A
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)

theorem raw_radial_full_derivative_moving_active_coordinate (u : Rv) (a : X) (i : J) :
    (fderiv ℝ r u.val a) i.val = a i :=
  facetActualVertexRadialDerivative_active A m u a i

theorem raw_radial_full_derivative_inactive_im_vanishes (u : Rv) (a : X) (i : J₀) :
    ((fderiv ℝ r u.val a) i.val).im = 0 :=
  facetActualVertexRadialDerivative_inactive_im_zero A m u a i

theorem raw_inverse_at_true_positive_representative (u : Rv) :
    (C).symm (L u.val) = π (S u).val :=
  facetActualVertexFixedChart_positive_inverse A m u

theorem raw_fixed_chart_contains_every_active_coordinate_zero : (0 : Ered) ∈ (C).target :=
  facetActualVertexFixedChart_zero_mem_target A m

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "ZA" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Ω" => facetActualReducedTwoFormAt A hP hInt

theorem raw_original_native_section_ambient_active_jet (u : Rv) (a : X) (i : J) :
    letI := ZA
    (mfderiv Iz Ia Inc (σ u) (mfderiv Ix Iz σ u a)) i.val =
      (mfderiv Ix Ix (Subtype.val : Rv → X) u a) i := by
  letI := ZA
  have h := DFunLike.congr_fun (facetActualVertexPositiveLevelSection_ambientJet A m hP hInt u) a
  change mfderiv Iz Ia Inc (σ u) (mfderiv Ix Iz σ u a) =
    fderiv ℝ r u.val (mfderiv Ix Ix (Subtype.val : Rv → X) u a) at h
  rw [h]
  exact facetActualVertexRadialDerivative_active A m u _ i

theorem raw_actual_book_coefficient_at_every_fixed_chart_coordinate
    (y : Ered) (hy : y ∈ (C).target) (v : Fin 2 → Ered) :
    letI := QA
    Ω ((C).symm y) (fun i ↦ mfderiv Iq Iq ((C).symm : Ered → Q) y (v i)) =
      (2 * Real.pi)⁻¹ * (∑ k : K, ((v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re)) :=
  facetActualReducedTwoForm_in_fixedChart_formula A m hP hInt y hy v

theorem raw_same_ambient_coefficients_at_collapsed_and_general_coordinate
    (y : Ered) (hy : y ∈ (C).target) (v : Fin 2 → Ered) :
    letI := QA
    Ω ((C).symm 0) (fun i ↦ mfderiv Iq Iq ((C).symm : Ered → Q) 0 (v i)) =
      Ω ((C).symm y) (fun i ↦ mfderiv Iq Iq ((C).symm : Ered → Q) y (v i)) := by
  letI := QA
  exact (raw_actual_book_coefficient_at_every_fixed_chart_coordinate A m hP hInt 0
    (raw_fixed_chart_contains_every_active_coordinate_zero A m) v).trans
    (raw_actual_book_coefficient_at_every_fixed_chart_coordinate A m hP hInt y hy v).symm

#print axioms raw_radial_full_derivative_moving_active_coordinate
#print axioms raw_radial_full_derivative_inactive_im_vanishes
#print axioms raw_inverse_at_true_positive_representative
#print axioms raw_fixed_chart_contains_every_active_coordinate_zero
#print axioms raw_original_native_section_ambient_active_jet
#print axioms raw_actual_book_coefficient_at_every_fixed_chart_coordinate
#print axioms raw_same_ambient_coefficients_at_collapsed_and_general_coordinate
end RawActualFacetRadialFixedAtlasForm
