import CannasHarness.CodexAIGCChapter01Manifold
import CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Smooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29ActualFacetRadialReducedFormCoefficients
open CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Q" => facetQuotient A
local notation "Ered" => (K → ℂ)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "M(" x ")" => facetQuotientActualMarkAt A hP hInt x
local notation "C(" x ")" => facetQuotientFixedComplexChart A (M(x))
local notation "R(" x ")" => facetQuotientComplexCoordinates A (M(x))

/-- The actual pointwise two-form, used verbatim in the original
quotient atlas as the canonical Cannas native form type. -/
def facetActualReducedNativeForm :
    letI := QA
    Form Ered Q 2 :=
  facetActualReducedTwoFormAt A hP hInt

local notation "Ω" => facetActualReducedNativeForm A hP hInt

/-- The original atlas chooses a true marked chart at each q. Its
actual coefficient field is the same verified constant tensor in
the fixed model, with the precise previously proved reindexing. -/
theorem facetActualReducedNativeForm_inChart_eqOn (q : Q) :
    letI := QA
    EqOn (Form.inChart Ω q)
      (fun _ : Ered ↦ (facetActualVertexConstantBookTwoForm A (M(q))).compContinuousLinearMap
        (R(q)).symm.toContinuousLinearMap) (chartAt Ered q).target := by
  letI := QA
  intro y hy
  have hc : chartAt Ered q = C(q) := facetQuotientOriginal_chartAt A hP hInt q
  have hy' : y ∈ (C(q)).target := hc ▸ hy
  change (Ω ((chartAt Ered q).symm y)).compContinuousLinearMap
    (mfderiv Iq Iq ((chartAt Ered q).symm : Ered → Q) y) = _
  rw [hc]
  exact facetActualReducedTwoForm_in_fixedChart_constant A (M(q)) hP hInt y hy'

theorem facetActualReducedNativeForm_isSmooth :
    letI := QA
    Form.IsSmooth Ω := by
  letI := QA
  intro q
  let B : Ered [⋀^Fin 2]→L[ℝ] ℝ :=
    (facetActualVertexConstantBookTwoForm A (M(q))).compContinuousLinearMap (R(q)).symm.toContinuousLinearMap
  have hc : ContDiffOn ℝ ∞ (fun _ : Ered ↦ B) (chartAt Ered q).target :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Ered ↦ B)).contDiffOn
  exact hc.congr (facetActualReducedNativeForm_inChart_eqOn A hP hInt q)

theorem facetActualReducedNativeForm_isClosed :
    letI := QA
    Form.IsClosed Ω := by
  letI := QA
  intro q y hy
  let B : Ered [⋀^Fin 2]→L[ℝ] ℝ :=
    (facetActualVertexConstantBookTwoForm A (M(q))).compContinuousLinearMap (R(q)).symm.toContinuousLinearMap
  rw [extDerivWithin_congr' (facetActualReducedNativeForm_inChart_eqOn A hP hInt q) hy]
  change extDerivWithin (Function.const Ered B) (chartAt Ered q).target y = 0
  rw [extDerivWithin, fderivWithin_const]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Ered ℝ).map_zero

#print axioms facetActualReducedNativeForm
#print axioms facetActualReducedNativeForm_inChart_eqOn
#print axioms facetActualReducedNativeForm_isSmooth
#print axioms facetActualReducedNativeForm_isClosed
end CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
