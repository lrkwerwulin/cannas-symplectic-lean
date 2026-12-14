import CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace RawActualFacetOriginalReducedSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetFixedAtlasReducedFormCoefficients
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetReducedNativeNondegenerate
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "ZA" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "QM" => facetQuotientOriginal_isManifold A hP hInt
local notation "Inc" => (Subtype.val : Z → Eamb)
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)
local notation "ω₀" => facetBookAmbientNativeForm A
local notation "Ω" => facetActualReducedNativeForm A hP hInt
local notation "W" => facetActualReducedNativeSymplecticForm A hP hInt

theorem raw_chartAt_coefficients_unchanged (x : Q) (y : Ered) (v : Fin 2 → Ered) :
    letI := QA
    y ∈ (chartAt Ered x).target →
    Form.inChart Ω x y v =
      (2 * Real.pi)⁻¹ * (∑ k : K, ((v 0 k).re * (v 1 k).im - (v 0 k).im * (v 1 k).re)) := by
  letI := QA
  intro hy
  let m := facetQuotientActualMarkAt A hP hInt x
  have hc := facetQuotientOriginal_chartAt A hP hInt x
  have ht : y ∈ (CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts.facetQuotientFixedComplexChart A m).target :=
    hc ▸ hy
  change (Ω ((chartAt Ered x).symm y)).compContinuousLinearMap
    (mfderiv Iq Iq ((chartAt Ered x).symm : Ered → Q) y) v = _
  rw [hc]
  exact facetActualReducedTwoForm_in_fixedChart_formula A m hP hInt y ht v

theorem raw_true_chart_target_CInfinity (x : Q) :
    letI := QA
    ContDiffOn ℝ ∞ (Form.inChart Ω x) (chartAt Ered x).target :=
  facetActualReducedNativeForm_isSmooth A hP hInt x

theorem raw_native_exteriorDerivative_zero (x : Q) :
    letI := QA
    Form.exteriorDerivative Ω x = 0 := by
  letI := QA
  let c := chartAt Ered x
  have hx : c x ∈ c.target := c.map_source (mem_chart_source Ered x)
  let D : Ered →L[ℝ] Ered := mfderiv Iq Iq (c : Q → Ered) x
  have h := facetActualReducedNativeForm_isClosed A hP hInt x (c x) hx
  change (extDerivWithin (Form.inChart Ω x) c.target (c x)).compContinuousLinearMap D = 0
  calc
    _ = (0 : Ered [⋀^Fin 3]→L[ℝ] ℝ).compContinuousLinearMap D :=
      congrArg (fun β : Ered [⋀^Fin 3]→L[ℝ] ℝ ↦ β.compContinuousLinearMap D) h
    _ = 0 := by apply ContinuousAlternatingMap.ext; intro v; rfl

theorem raw_actual_native_ND (x : Q) :
    letI := QA
    ∀ u : TangentSpace Iq x, (∀ v, Form.eval₂ Ω x u v = 0) → u = 0 :=
  facetActualReducedNativeForm_isNondegenerate A hP hInt x

theorem raw_original_native_symplectic_form :
    letI := QA
    letI := QM
    Nonempty (SymplecticForm Ered Q) :=
  ⟨W⟩

theorem raw_original_projection_pulls_full_symplectic_form_to_j_restriction :
    letI := ZA
    letI := QA
    letI := QM
    Form.pullback (E := Ez) (F := Ered) π (W).form =
      Form.pullback (E := Ez) (F := Eamb) Inc ω₀ :=
  facetActualReducedNativeSymplecticForm_pullback A hP hInt

theorem raw_authentic_original_ambient_book_normalization (z u v : Eamb) :
    Form.eval₂ ω₀ z u v =
      (2 * Real.pi)⁻¹ * (∑ k : ↥A.indices, ((u k).re * (v k).im - (u k).im * (v k).re)) :=
  facetBookAmbientNativeForm_eval A z u v

theorem raw_literal_pi_j_unique_form :
    letI := ZA
    letI := QA
    ∃! Γ : Form Ered Q 2,
      Form.pullback (E := Ez) (F := Ered) π Γ =
        Form.pullback (E := Ez) (F := Eamb) Inc ω₀ :=
  facetActualReducedNativeForm_existsUnique A hP hInt

#print axioms raw_chartAt_coefficients_unchanged
#print axioms raw_true_chart_target_CInfinity
#print axioms raw_native_exteriorDerivative_zero
#print axioms raw_actual_native_ND
#print axioms raw_original_native_symplectic_form
#print axioms raw_original_projection_pulls_full_symplectic_form_to_j_restriction
#print axioms raw_authentic_original_ambient_book_normalization
#print axioms raw_literal_pi_j_unique_form
end RawActualFacetOriginalReducedSymplectic
