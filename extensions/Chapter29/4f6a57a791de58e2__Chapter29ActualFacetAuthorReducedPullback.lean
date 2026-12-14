import CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
import CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
import CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
import CannasHarness.Chapter29ActualFacetAuthorQuotientProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorReducedPullback
open CannasHarness.Smooth
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
open CannasHarness.Chapter29AuthorReducedNativePullbackCalculus

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "EA" => (↥A.indices → ℂ)
local notation "EM" => (K → ℂ)
local notation "EL" => facetZeroModel A
local notation "IA" => 𝓘(ℝ,EA)
local notation "IQ" => 𝓘(ℝ,EM)
local notation "IL" => 𝓘(ℝ,EL)
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "D" => facetAuthorDilation A
local notation "πw" => facetAuthorOrbitProjection A
local notation "πz" => facetActualOrbitProject A
local notation "jw" => facetAuthorZeroAmbientInclusion A
local notation "jz" => facetZeroAmbientInclusion A
local notation "ωW" => facetAuthorAmbientNativeForm A
local notation "ωZ" => facetBookAmbientNativeForm A

theorem facetAuthorReduction_projection_square :
    (FQ : QW → QZ) ∘ πw = πz ∘ (L : W → Z) :=
  funext (facetAuthorQuotientHomeomorph_mk A)

theorem facetAuthorReduction_inclusion_square :
    (D : EA → EA) ∘ jw = jz ∘ (L : W → Z) := rfl

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "DF" => facetAuthorQuotientDiffeomorph A hP hInt
local notation "LD" => facetAuthorZeroDiffeomorph A hP hV
local notation "ΩW" => facetAuthorReducedNativeForm A hP hInt
local notation "ΩZ" => facetActualReducedNativeForm A hP hInt

/-- The literal author-coordinate reduction formula on the actual zero
carrier, for the actual orbit projection and the true standard w form.
Both compositions respect the already verified physical dilation. -/
theorem facetAuthorReducedNativeForm_pullback :
    letI := WA
    letI := AQ
    Form.pullback (E := EL) (F := EM) πw ΩW =
      Form.pullback (E := EL) (F := EA) jw ωW := by
  letI := WA
  letI := ZA
  letI := AQ
  letI := ZQ
  have hF : ContMDiff IQ IQ ∞ (FQ : QW → QZ) := (DF).contMDiff
  have hL : ContMDiff IL IL ∞ (L : W → Z) := (LD).contMDiff
  have hD : ContMDiff IA IA ∞ (D : EA → EA) := (D).toContinuousLinearMap.contDiff.contMDiff
  have hpw := facetAuthorOrbitProjection_contMDiff A hP hInt
  have hpz := facetActualOrbitProject_contMDiff A hP hInt
  have hjw := facetAuthorZeroAmbientInclusion_contMDiff A hP hV
  have hjz := facetZeroAmbientInclusion_contMDiff A hP hV
  change Form.pullback (E := EL) (F := EM) πw
    (Form.pullback (E := EM) (F := EM) (FQ : QW → QZ) ΩZ) = _
  rw [authorReduced_pullback_comp hpw hF,facetAuthorReduction_projection_square A,
    ← authorReduced_pullback_comp hL hpz,facetActualReducedNativeForm_pullback A hP hInt,
    authorReduced_pullback_comp hL hjz,← facetAuthorReduction_inclusion_square A,
    ← authorReduced_pullback_comp hjw hD,facetAuthorDilation_native_pullback A]

/-- The native symplectic form of the author quotient has that same
literal defining identity, not just the abstract pullback description. -/
theorem facetAuthorReducedNativeSymplecticForm_pullback :
    letI := WA
    letI := AQ
    letI := facetAuthorQuotientNative_isManifold A hP hInt
    Form.pullback (E := EL) (F := EM) πw (facetAuthorReducedNativeSymplecticForm A hP hInt).form =
      Form.pullback (E := EL) (F := EA) jw ωW :=
  facetAuthorReducedNativeForm_pullback A hP hInt

theorem facetAuthorOrbitProjection_surjective : Surjective πw := by
  intro q
  refine Quotient.inductionOn q ?_
  intro w
  exact ⟨w,rfl⟩

theorem facetAuthorReducedNativeForm_unique (η : letI := AQ; Form EM QW 2) :
    letI := WA
    letI := AQ
    Form.pullback (E := EL) (F := EM) πw η =
      Form.pullback (E := EL) (F := EA) jw ωW → η = ΩW := by
  letI := WA
  letI := AQ
  intro h
  apply authorReduced_pullback_injective (E₁ := EL) (E₂ := EM) (f := πw) (k := 2)
    (facetAuthorOrbitProjection_surjective A)
    (facetAuthorOrbitProjection_mfderiv_surjective A hP hInt)
  exact h.trans (facetAuthorReducedNativeForm_pullback A hP hInt).symm

theorem facetAuthorReducedNativeForm_existsUnique :
    letI := WA
    letI := AQ
    ∃! η : Form EM QW 2, Form.pullback (E := EL) (F := EM) πw η =
      Form.pullback (E := EL) (F := EA) jw ωW := by
  letI := WA
  letI := AQ
  exact ⟨ΩW,facetAuthorReducedNativeForm_pullback A hP hInt,
    fun η h ↦ facetAuthorReducedNativeForm_unique A hP hInt η h⟩

#print axioms facetAuthorReduction_projection_square
#print axioms facetAuthorReduction_inclusion_square
#print axioms facetAuthorReducedNativeForm_pullback
#print axioms facetAuthorReducedNativeSymplecticForm_pullback
#print axioms facetAuthorOrbitProjection_surjective
#print axioms facetAuthorReducedNativeForm_unique
#print axioms facetAuthorReducedNativeForm_existsUnique
end CannasHarness.Chapter29ActualFacetAuthorReducedPullback
