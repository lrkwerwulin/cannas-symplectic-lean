import CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
import CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace RawActualFacetOriginalResidualMoment
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29ActualFacetVertexAffineRadialReadout
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "Z" => facetLevel A
local notation "Q" => Quotient (facetOrbitRel A)
local notation "E" => (K → ℂ)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "T" => (K → Circle)
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "μ" => facetActualResidualMoment A hP
local notation "Chart" => facetQuotientFixedComplexChart A
local notation "L" => facetQuotientComplexCoordinates A

theorem raw_factors_through_literal_orbit_quotient :
    μ ∘ π = facetPhysicalMomentAtZero A :=
  facetActualResidualMoment_comp_project A hP

theorem raw_original_rows_half_squares (z : Z) (i : ↥A.indices) :
    μ (π z) (realRow (A.rows i.val)) = A.bounds i.val - Complex.normSq (z.val i) / 2 :=
  facetActualResidualMoment_project_row A hP z i

theorem raw_full_original_real_normal_pairing (z : Z) (a : ↥A.indices → ℝ) :
    μ (π z) (∑ i, a i • realRow (A.rows i.val)) =
      ∑ i, a i * (A.bounds i.val - Complex.normSq (z.val i) / 2) :=
  facetActualResidualMoment_project_realNormal A hP z a

theorem raw_original_physical_image : range μ = P :=
  facetActualResidualMoment_range A hP

include hP in
theorem raw_original_physical_map_unique :
    ∃! F : Q → V, ∀ (z : Z) (i : ↥A.indices),
      F (π z) (realRow (A.rows i.val)) = A.bounds i.val - Complex.normSq (z.val i) / 2 :=
  ⟨μ,facetActualResidualMoment_project_row A hP,facetActualResidualMoment_unique A hP⟩

theorem raw_same_native_inverse_chart_affine_readout (m : FacetQuotientVertexMark A) (u : E)
    (hu : u ∈ (Chart m).target) :
    μ ((Chart m).symm u) =
      facetVertexAffineCovector A m.vertex m.isVertex m.dual ((L m).symm u) :=
  facetActualResidualMoment_in_fixedChart A hP m hu

theorem raw_same_native_chart_at_coefficients_smooth (q : Q) :
    letI := QA
    ContDiffOn ℝ ∞ (μ ∘ (chartAt E q).symm) (chartAt E q).target := by
  letI := QA
  rw [facetQuotientOriginal_chartAt A hP hInt q]
  exact facetActualResidualMoment_in_fixedChart_contDiffOn A hP _

theorem raw_native_global_residual_moment_smooth :
    letI := QA
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ μ :=
  facetActualResidualMoment_contMDiff A hP hInt

theorem raw_invariant_actual_residual_torus (t : T) (q : Q) :
    letI := facetActualResidualMulAction A hP hInt
    μ (t • q) = μ q :=
  facetActualResidualMoment_invariant A hP hInt t q

#print axioms raw_factors_through_literal_orbit_quotient
#print axioms raw_original_rows_half_squares
#print axioms raw_full_original_real_normal_pairing
#print axioms raw_original_physical_image
#print axioms raw_original_physical_map_unique
#print axioms raw_same_native_inverse_chart_affine_readout
#print axioms raw_same_native_chart_at_coefficients_smooth
#print axioms raw_native_global_residual_moment_smooth
#print axioms raw_invariant_actual_residual_torus
end RawActualFacetOriginalResidualMoment
