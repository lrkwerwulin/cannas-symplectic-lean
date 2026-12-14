import CannasHarness.Chapter29ActualFacetReducedNativeNondegenerate

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29NativeHorizontalBilinearFactor
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetReducedNativeNondegenerate

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Ia" => 𝓘(ℝ,Eamb)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Inc" => facetZeroAmbientInclusion A
local notation "π" => facetActualOrbitProject A

/-- The original constant ambient book form with literal coefficient
(2π)⁻¹ and the positive dx∧dy order, now in the canonical native type. -/
def facetBookAmbientNativeForm : Form Eamb Eamb 2 :=
  fun _ ↦ realContinuousBilinear_toTwoForm (facetBookAmbientTensorCLM A)
    (facetBookAmbientTensorCLM_self A)

local notation "ω₀" => facetBookAmbientNativeForm A

theorem facetBookAmbientNativeForm_eval (z u v : Eamb) :
    Form.eval₂ ω₀ z u v = (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u v :=
  facetBookAmbientTensorCLM_eval A u v

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "QM" => facetQuotientOriginal_isManifold A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "ωZ" => facetActualZeroBookTwoFormAt A hP hInt
local notation "Ω" => facetActualReducedNativeForm A hP hInt

theorem facetActualZeroBookTwoFormAt_eq_original_restriction :
    letI := ZA
    Form.pullback (E := Ez) (F := Eamb) Inc ω₀ = ωZ := by
  letI := ZA
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  change facetBookAmbientTensorCLM A (mfderiv Iz Ia Inc x (v 0)) (mfderiv Iz Ia Inc x (v 1)) =
    β x (v 0) (v 1)
  exact (facetZeroNativeBookRestrictedBilinear_pullback A hP hInt x (v 0) (v 1)).symm

/-- The same already constructed literal orbit quotient is now a genuine
symplectic manifold in its own real atlas. Regularity, closedness, and
nondegeneracy come from the verified actual charts, not new assumptions. -/
def facetActualReducedNativeSymplecticForm :
    letI := QA
    letI := QM
    SymplecticForm Ered Q := by
  letI := QA
  letI := QM
  exact ⟨Ω,facetActualReducedNativeForm_isSmooth A hP hInt,
    facetActualReducedNativeForm_isClosed A hP hInt,
    facetActualReducedNativeForm_isNondegenerate A hP hInt⟩

theorem facetActualReducedNativeSymplecticForm_form :
    letI := QA
    letI := QM
    (facetActualReducedNativeSymplecticForm A hP hInt).form = Ω := rfl

theorem facetActualReducedNativeForm_pullback :
    letI := ZA
    letI := QA
    Form.pullback (E := Ez) (F := Ered) π Ω =
      Form.pullback (E := Ez) (F := Eamb) Inc ω₀ := by
  letI := ZA
  letI := QA
  have hp : Form.pullback (E := Ez) (F := Ered) π Ω = ωZ :=
    funext (facetActualReducedTwoFormAt_pullback A hP hInt)
  exact hp.trans (facetActualZeroBookTwoFormAt_eq_original_restriction A hP hInt).symm

/-- Literal π*Ω=j*ω₀, not just the form restricted to a section and not
a form on some diffeomorphic replacement of the original quotient. -/
theorem facetActualReducedNativeSymplecticForm_pullback :
    letI := ZA
    letI := QA
    letI := QM
    Form.pullback (E := Ez) (F := Ered) π (facetActualReducedNativeSymplecticForm A hP hInt).form =
      Form.pullback (E := Ez) (F := Eamb) Inc ω₀ :=
  facetActualReducedNativeForm_pullback A hP hInt

theorem facetActualReducedNativeForm_unique (Γ : letI := QA; Form Ered Q 2) :
    letI := ZA
    letI := QA
    Form.pullback (E := Ez) (F := Ered) π Γ =
      Form.pullback (E := Ez) (F := Eamb) Inc ω₀ → Γ = Ω := by
  letI := ZA
  letI := QA
  intro h
  exact facetActualReducedTwoFormAt_unique A hP hInt Γ
    (fun x ↦ congrFun (h.trans (facetActualZeroBookTwoFormAt_eq_original_restriction A hP hInt)) x)

theorem facetActualReducedNativeForm_existsUnique :
    letI := ZA
    letI := QA
    ∃! Γ : Form Ered Q 2,
      Form.pullback (E := Ez) (F := Ered) π Γ =
        Form.pullback (E := Ez) (F := Eamb) Inc ω₀ :=
  ⟨Ω,facetActualReducedNativeForm_pullback A hP hInt,
    fun Γ hΓ ↦ facetActualReducedNativeForm_unique A hP hInt Γ hΓ⟩

#print axioms facetBookAmbientNativeForm_eval
#print axioms facetActualZeroBookTwoFormAt_eq_original_restriction
#print axioms facetActualReducedNativeSymplecticForm
#print axioms facetActualReducedNativeSymplecticForm_form
#print axioms facetActualReducedNativeForm_pullback
#print axioms facetActualReducedNativeSymplecticForm_pullback
#print axioms facetActualReducedNativeForm_unique
#print axioms facetActualReducedNativeForm_existsUnique
end CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
