import CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
import CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
import CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "πz" => facetActualOrbitProject A

/-- The actual projection from the literal author-level orbit quotient. -/
def facetAuthorOrbitProjection : W → QW := Quotient.mk (facetAuthorOrbitRel A)

local notation "πw" => facetAuthorOrbitProjection A

theorem facetAuthorOrbitProjection_eq_comp :
    πw = (FQ).symm ∘ πz ∘ (L : W → Z) := by
  funext w
  apply (FQ).injective
  exact (facetAuthorQuotientHomeomorph_mk A w).trans ((FQ).apply_symm_apply _).symm

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "IL" => 𝓘(ℝ,facetZeroModel A)
local notation "IQ" => 𝓘(ℝ,K → ℂ)
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "FD" => facetAuthorQuotientDiffeomorph A hP hInt
local notation "LD" => facetAuthorZeroDiffeomorph A hP hV

theorem facetAuthorOrbitProjection_contMDiff :
    letI := WA
    letI := AQ
    ContMDiff IL IQ ∞ πw := by
  letI := WA
  letI := AQ
  letI := ZA
  letI := ZQ
  rw [facetAuthorOrbitProjection_eq_comp]
  exact (FD).symm.contMDiff.comp
    ((facetActualOrbitProject_contMDiff A hP hInt).comp (LD).contMDiff)

/-- The exact compatibility of the true manifold derivatives on the
same underlying quotients and author-level point. -/
theorem facetAuthorOrbitProjection_mfderiv_compare (w : W) :
    letI := WA
    letI := AQ
    letI := ZA
    letI := ZQ
    (mfderiv IQ IQ (FQ : QW → QZ) (πw w)).comp (mfderiv IL IQ πw w) =
      (mfderiv IL IQ πz (L w)).comp (mfderiv IL IL (L : W → Z) w) := by
  letI := WA
  letI := AQ
  letI := ZA
  letI := ZQ
  have hF : MDifferentiableAt IQ IQ (FQ : QW → QZ) (πw w) :=
    (FD).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hW : MDifferentiableAt IL IQ πw w :=
    (facetAuthorOrbitProjection_contMDiff A hP hInt).contMDiffAt.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt IL IL (L : W → Z) w :=
    (LD).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hZ : MDifferentiableAt IL IQ πz (L w) :=
    (facetActualOrbitProject_contMDiff A hP hInt).contMDiffAt.mdifferentiableAt (by simp)
  have h : (FQ : QW → QZ) ∘ πw = πz ∘ (L : W → Z) :=
    funext (facetAuthorQuotientHomeomorph_mk A)
  rw [← mfderiv_comp w hF hW,h,mfderiv_comp w hZ hL]

/-- Pointwise onto for the actual native author projection, with no
extra regularity assumption on an individual quotient fiber. -/
theorem facetAuthorOrbitProjection_mfderiv_surjective (w : W) :
    letI := WA
    letI := AQ
    Surjective (mfderiv IL IQ πw w) := by
  letI := WA
  letI := AQ
  letI := ZA
  letI := ZQ
  have hF : Injective (mfderiv IQ IQ (FQ : QW → QZ) (πw w)) :=
    ((FD).mfderivToContinuousLinearEquiv (by simp) (πw w)).injective
  have hL : Surjective (mfderiv IL IL (L : W → Z) w) :=
    ((LD).mfderivToContinuousLinearEquiv (by simp) w).surjective
  have hZ := facetActualOrbitProject_mfderiv_surjective A hP hInt (L w)
  have h : Surjective ((mfderiv IL IQ πz (L w)).comp (mfderiv IL IL (L : W → Z) w)) :=
    hZ.comp hL
  rw [← facetAuthorOrbitProjection_mfderiv_compare A hP hInt w] at h
  intro t
  obtain ⟨u,hu⟩ := h (mfderiv IQ IQ (FQ : QW → QZ) (πw w) t)
  exact ⟨u,hF hu⟩

#print axioms facetAuthorOrbitProjection_eq_comp
#print axioms facetAuthorOrbitProjection_contMDiff
#print axioms facetAuthorOrbitProjection_mfderiv_compare
#print axioms facetAuthorOrbitProjection_mfderiv_surjective
end CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
