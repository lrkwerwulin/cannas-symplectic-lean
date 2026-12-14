import CannasHarness.Chapter29ActualFacetOriginalReducedBilinear

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29NativeHorizontalBilinearFactor
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalProjectionPhaseJets
open CannasHarness.Chapter29ActualFacetOriginalReducedBilinear

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "π" => facetActualOrbitProject A
local notation "ZA" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "B" => facetActualReducedBilinear A hP hInt

def facetActualZeroBookTwoFormAt (x : Z) : Ez [⋀^Fin 2]→L[ℝ] ℝ :=
  realContinuousBilinear_toTwoForm (β x) (facetZeroNativeBookRestrictedBilinear_alternating A hP hInt x)

/-- Genuine continuous alternating two-tensor in every actual quotient
tangent space, in the unchanged native real atlas. No regularity in the
base point is asserted here. -/
def facetActualReducedTwoFormAt (q : Q) :
    letI := QA
    TangentSpace Iq q [⋀^Fin 2]→L[ℝ] ℝ :=
  realContinuousBilinear_toTwoForm (B q) (facetActualReducedBilinear_alternating A hP hInt q)

local notation "Ω" => facetActualReducedTwoFormAt A hP hInt
local notation "ωZ" => facetActualZeroBookTwoFormAt A hP hInt

theorem facetActualReducedTwoFormAt_apply (q : Q) (v : Fin 2 → Ered) :
    Ω q v = B q (v 0) (v 1) := rfl

/-- Literal two-form pullback by the original quotient projection at
every original level point, in both native atlas tangent models. -/
theorem facetActualReducedTwoFormAt_pullback (x : Z) :
    letI := ZA
    letI := QA
    (Ω (π x)).compContinuousLinearMap (mfderiv Iz Iq π x) = ωZ x := by
  letI := ZA
  letI := QA
  apply ContinuousAlternatingMap.ext
  intro v
  change B (π x) (mfderiv Iz Iq π x (v 0)) (mfderiv Iz Iq π x (v 1)) = β x (v 0) (v 1)
  exact DFunLike.congr_fun
    (DFunLike.congr_fun (facetActualReducedBilinear_pullback A hP hInt x) (v 0)) (v 1)

/-- Every family with the true original pullback property already
coincides pointwise with the constructed family. No smooth-family
condition or selected gauge enters the uniqueness assertion. -/
theorem facetActualReducedTwoFormAt_unique (Γ : Q → Ered [⋀^Fin 2]→L[ℝ] ℝ) :
    letI := ZA
    letI := QA
    (∀ x : Z, (Γ (π x)).compContinuousLinearMap (mfderiv Iz Iq π x) = ωZ x) → Γ = Ω := by
  letI := ZA
  letI := QA
  intro hΓ
  funext q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  change Γ (π x) = Ω (π x)
  let p : Ez →L[ℝ] Ered := mfderiv Iz Iq π x
  have hp : Surjective p := facetActualOrbitProject_mfderiv_surjective A hP hInt x
  apply ContinuousAlternatingMap.ext
  intro v
  choose w hw using fun i ↦ hp (v i)
  have he : (fun i ↦ p (w i)) = v := funext hw
  have hh := DFunLike.congr_fun ((hΓ x).trans
    (facetActualReducedTwoFormAt_pullback A hP hInt x).symm) w
  change Γ (π x) (fun i ↦ p (w i)) = Ω (π x) (fun i ↦ p (w i)) at hh
  rwa [he] at hh

theorem facetActualReducedTwoFormAt_existsUnique :
    letI := ZA
    letI := QA
    ∃! Γ : (q : Q) → TangentSpace Iq q [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ x : Z, (Γ (π x)).compContinuousLinearMap (mfderiv Iz Iq π x) = ωZ x := by
  letI := ZA
  letI := QA
  exact ⟨Ω,facetActualReducedTwoFormAt_pullback A hP hInt,
    fun Γ hΓ ↦ facetActualReducedTwoFormAt_unique A hP hInt Γ hΓ⟩

#print axioms facetActualZeroBookTwoFormAt
#print axioms facetActualReducedTwoFormAt
#print axioms facetActualReducedTwoFormAt_apply
#print axioms facetActualReducedTwoFormAt_pullback
#print axioms facetActualReducedTwoFormAt_unique
#print axioms facetActualReducedTwoFormAt_existsUnique
end CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise
