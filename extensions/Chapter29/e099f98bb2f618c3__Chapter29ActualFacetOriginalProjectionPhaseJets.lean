import CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalProjectionPhaseJets
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseDiffeomorph
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Ez" => facetZeroModel A
local notation "Eq" => (K → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Eq)
local notation "π" => facetActualOrbitProject A
local notation "Rot(" g ")" => facetLevelRotation A (g : H).val

theorem facetActualOrbitProject_phase (g : H) : π ∘ Rot(g) = π := by
  funext x
  exact (facetActualOrbitProject_fiber_iff A _ _).mpr
    ((facetOrbitRel_iff A _ _).mpr ⟨g.val,g.property,rfl⟩)

/-- No parameter-dependent gauge or Lie logarithm is needed: any two
representatives of the literal quotient differ by one actual g in H. -/
theorem facetActualOrbitProject_same_fibre_phase {x y : Z} (h : π x = π y) :
    ∃ g : H, Rot(g) x = y := by
  obtain ⟨g,hg,hr⟩ := (facetOrbitRel_iff A y x).mp
    ((facetActualOrbitProject_fiber_iff A y x).mp h.symm)
  exact ⟨⟨g,hg⟩,hr⟩

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt

/-- The literal dπ for the phase-rotated point composes with the
actual fixed-phase derivative to give the literal dπ at x. -/
theorem facetActualOrbitProject_mfderiv_phase (g : H) (x : Z) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π (Rot(g) x)).comp (mfderiv Iz Iz (Rot(g)) x) =
      mfderiv Iz Iq π x := by
  letI := ZA
  letI := QA
  have hp := ((facetActualOrbitProject_contMDiff A hP hInt) (Rot(g) x)).mdifferentiableAt (by simp)
  have hg := ((facetKernelPhase_contMDiff A hP VI g) x).mdifferentiableAt (by simp)
  have hc := mfderiv_comp x hp hg
  rw [facetActualOrbitProject_phase A g] at hc
  exact hc.symm

theorem facetZeroNativeBookRestrictedBilinear_alternating (x : Z) (u : Ez) :
    β x u u = 0 := by
  letI := ZA
  rw [facetZeroNativeBookRestrictedBilinear_pullback]
  exact facetBookAmbientTensorCLM_self A _

/-- Exact fixed-phase invariance of both slots of the same normalized
pulled-back bilinear form; this is transported from the already checked
actual tangent-preservation, not an assumption about quotient forms. -/
theorem facetZeroNativeBookRestrictedBilinear_phase (g : H) (x : Z) :
    letI := ZA
    (β (Rot(g) x)).bilinearComp (mfderiv Iz Iz (Rot(g)) x) (mfderiv Iz Iz (Rot(g)) x) = β x := by
  letI := ZA
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.bilinearComp_apply,facetZeroNativeBookRestrictedBilinear_eq_bookTensor,
    facetZeroNativeBookRestrictedBilinear_eq_bookTensor]
  exact facetKernelPhase_mfderiv_preserves_bookTensor A hP VI g x u v

#print axioms facetActualOrbitProject_phase
#print axioms facetActualOrbitProject_same_fibre_phase
#print axioms facetActualOrbitProject_mfderiv_phase
#print axioms facetZeroNativeBookRestrictedBilinear_alternating
#print axioms facetZeroNativeBookRestrictedBilinear_phase
end CannasHarness.Chapter29ActualFacetOriginalProjectionPhaseJets
