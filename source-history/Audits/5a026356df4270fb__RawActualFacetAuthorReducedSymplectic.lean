import CannasHarness.Chapter29ActualFacetAuthorReducedPullback

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped BigOperators ContDiff Manifold
namespace RawActualFacetAuthorReducedSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
open CannasHarness.Chapter29ActualFacetAuthorReducedPullback

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "EA" => (↥A.indices → ℂ)
local notation "EM" => (K → ℂ)
local notation "EL" => facetZeroModel A
local notation "IQ" => 𝓘(ℝ,EM)
local notation "W" => facetAuthorLevel A
local notation "QW" => Quotient (facetAuthorOrbitRel A)
local notation "QZ" => Quotient (facetOrbitRel A)
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "D" => facetAuthorDilation A
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : W → QW)
local notation "πz" => facetActualOrbitProject A
local notation "jw" => (Subtype.val : W → EA)
local notation "jz" => (Subtype.val : facetLevel A → EA)
local notation "ωW" => facetAuthorAmbientNativeForm A
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "ΩW" => facetAuthorReducedNativeForm A hP hInt
local notation "ΩZ" => facetActualReducedNativeForm A hP hInt
local notation "WF" => facetAuthorReducedNativeSymplecticForm A hP hInt

theorem raw_authors_actual_projection_square :
    (FQ : QW → QZ) ∘ πw = πz ∘ (L : W → facetLevel A) :=
  facetAuthorReduction_projection_square A

theorem raw_authors_actual_inclusion_square :
    (D : EA → EA) ∘ jw = jz ∘ (L : W → facetLevel A) :=
  facetAuthorReduction_inclusion_square A

theorem raw_authors_literal_standard_area (w a b : EA) :
    Form.eval₂ ωW w a b = ∑ i, ((a i).re * (b i).im - (a i).im * (b i).re) :=
  facetAuthorAmbientNativeForm_eval A w a b

theorem raw_authors_actual_reduced_closed_smooth_nondegenerate :
    letI := AQ
    Form.IsSymplectic ΩW :=
  ⟨facetAuthorReducedNativeForm_isSmooth A hP hInt,
    facetAuthorReducedNativeForm_isClosed A hP hInt,
    facetAuthorReducedNativeForm_isNondegenerate A hP hInt⟩

theorem raw_authors_actual_reduced_F_pullback :
    letI := AQ
    letI := ZQ
    Form.pullback (E := EM) (F := EM) (FQ : QW → QZ) ΩZ = ΩW := rfl

theorem raw_authors_actual_reduced_diffeomorphism_is_symplectic :
    letI := AQ
    letI := ZQ
    letI := facetAuthorQuotientNative_isManifold A hP hInt
    letI := facetQuotientOriginal_isManifold A hP hInt
    IsSymplectomorphism WF (facetActualReducedNativeSymplecticForm A hP hInt)
      (facetAuthorQuotientDiffeomorph A hP hInt) :=
  facetAuthorReducedDiffeomorph_isSymplectomorphism A hP hInt

theorem raw_authors_literal_projection_reduction_identity :
    letI := WA
    letI := AQ
    letI := facetAuthorQuotientNative_isManifold A hP hInt
    Form.pullback (E := EL) (F := EM) πw (WF).form =
      Form.pullback (E := EL) (F := EA) jw ωW :=
  facetAuthorReducedNativeSymplecticForm_pullback A hP hInt

theorem raw_authors_literal_projection_reduction_exists_unique :
    letI := WA
    letI := AQ
    ∃! η : Form EM QW 2, Form.pullback (E := EL) (F := EM) πw η =
      Form.pullback (E := EL) (F := EA) jw ωW :=
  facetAuthorReducedNativeForm_existsUnique A hP hInt

#print axioms raw_authors_actual_projection_square
#print axioms raw_authors_actual_inclusion_square
#print axioms raw_authors_literal_standard_area
#print axioms raw_authors_actual_reduced_closed_smooth_nondegenerate
#print axioms raw_authors_actual_reduced_F_pullback
#print axioms raw_authors_actual_reduced_diffeomorphism_is_symplectic
#print axioms raw_authors_literal_projection_reduction_identity
#print axioms raw_authors_literal_projection_reduction_exists_unique
end RawActualFacetAuthorReducedSymplectic
