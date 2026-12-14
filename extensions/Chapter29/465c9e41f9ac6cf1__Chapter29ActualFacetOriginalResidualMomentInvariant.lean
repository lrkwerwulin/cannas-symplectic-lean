import CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
import CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
namespace CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P)

local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Q" => facetQuotient A
local notation "π" => facetActualOrbitProject A
local notation "μ" => facetActualResidualMoment A hP
local notation "R" => facetActualQuotientStockRotation A

/-- The descended covector is invariant under the unchanged full stock
coordinate action: this is the original affine graph invariance. -/
theorem facetActualResidualMoment_stock_invariant (g : G) (q : Q) :
    μ (R g q) = μ q := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  change μ (R g (π z)) = μ (π z)
  rw [facetActualQuotientStockRotation_project,facetActualResidualMoment_project,
    facetActualResidualMoment_project]
  exact facetPhysicalMomentAtZero_phase A hP z g

variable (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Ares" => facetActualResidualRotation A hP hInt

/-- Invariance for the actual induced physical torus, not a replacement
group or an identification with a different realization. -/
theorem facetActualResidualMoment_invariant (t : T) (q : Q) :
    μ (Ares t q) = μ q := by
  let m := facetQuotientActualMarkAt A hP hInt q
  rw [facetActualResidualRotation_eq_section A hP hInt m t q]
  exact facetActualResidualMoment_stock_invariant A hP _ q

#print axioms facetActualResidualMoment_stock_invariant
#print axioms facetActualResidualMoment_invariant
end CannasHarness.Chapter29ActualFacetOriginalResidualMomentInvariant
