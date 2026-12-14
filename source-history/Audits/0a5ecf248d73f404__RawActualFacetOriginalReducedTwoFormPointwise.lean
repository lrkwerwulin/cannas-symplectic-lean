import CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace RawActualFacetOriginalReducedTwoFormPointwise
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroKernelPhaseNativeJet
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalProjectionPhaseJets
open CannasHarness.Chapter29ActualFacetOriginalReducedBilinear
open CannasHarness.Chapter29ActualFacetOriginalReducedTwoFormPointwise

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "E" => (↥A.indices → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Ia" => 𝓘(ℝ,E)
local notation "π" => (Quotient.mk (facetOrbitRel A) : Z → Q)
local notation "VI" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP VI
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "B" => facetActualReducedBilinear A hP hInt
local notation "Ω" => facetActualReducedTwoFormAt A hP hInt
local notation "ωZ" => facetActualZeroBookTwoFormAt A hP hInt
local notation "Rot(" g ")" => facetLevelRotation A (g : H).val

theorem raw_literal_original_projection_derivative_through_fixed_phase (g : H) (x : Z) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π (Rot(g) x)).comp (mfderiv Iz Iz (Rot(g)) x) =
      mfderiv Iz Iq π x :=
  facetActualOrbitProject_mfderiv_phase A hP hInt g x

theorem raw_same_fibre_actual_tangent_candidate {x y : Z} (h : π x = π y) :
    facetActualReducedBilinearCandidate A hP hInt x =
      facetActualReducedBilinearCandidate A hP hInt y :=
  facetActualReducedBilinearCandidate_same_fibre A hP hInt h

theorem raw_any_actual_right_inverse (x : Z) (s : Ered →L[ℝ] Ez) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π x).comp s = ContinuousLinearMap.id ℝ Ered →
    ∀ u v, B (π x) u v = β x (s u) (s v) := by
  letI := ZA
  letI := QA
  intro hs u v
  exact DFunLike.congr_fun (DFunLike.congr_fun
    (facetActualReducedBilinear_by_any_split A hP hInt x s hs) u) v

theorem raw_zero_two_tensor_is_literal_normalized_ambient_restriction (x : Z) (w : Fin 2 → Ez) :
    letI := ZA
    ωZ x w = (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A
      (mfderiv Iz Ia (facetZeroAmbientInclusion A) x (w 0))
      (mfderiv Iz Ia (facetZeroAmbientInclusion A) x (w 1)) := by
  letI := ZA
  change β x (w 0) (w 1) = _
  rw [facetZeroNativeBookRestrictedBilinear_pullback,facetBookAmbientTensorCLM_eval]

theorem raw_literal_projected_pullback_every_tuple (x : Z) (w : Fin 2 → Ez) :
    letI := ZA
    letI := QA
    Ω (π x) (fun i ↦ mfderiv Iz Iq π x (w i)) = (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A
      (mfderiv Iz Ia (facetZeroAmbientInclusion A) x (w 0))
      (mfderiv Iz Ia (facetZeroAmbientInclusion A) x (w 1)) := by
  letI := ZA
  letI := QA
  have h := DFunLike.congr_fun (facetActualReducedTwoFormAt_pullback A hP hInt x) w
  exact h.trans (raw_zero_two_tensor_is_literal_normalized_ambient_restriction A hP hInt x w)

theorem raw_actual_form_repeated_slots_vanish (q : Q) (u : Ered) :
    Ω q (fun _ : Fin 2 ↦ u) = 0 :=
  facetActualReducedBilinear_alternating A hP hInt q u

theorem raw_literal_atlas_exists_unique_two_tensor :
    letI := ZA
    letI := QA
    ∃! Γ : (q : Q) → TangentSpace Iq q [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ x : Z, (Γ (π x)).compContinuousLinearMap (mfderiv Iz Iq π x) = ωZ x :=
  facetActualReducedTwoFormAt_existsUnique A hP hInt

#print axioms raw_literal_original_projection_derivative_through_fixed_phase
#print axioms raw_same_fibre_actual_tangent_candidate
#print axioms raw_any_actual_right_inverse
#print axioms raw_zero_two_tensor_is_literal_normalized_ambient_restriction
#print axioms raw_literal_projected_pullback_every_tuple
#print axioms raw_actual_form_repeated_slots_vanish
#print axioms raw_literal_atlas_exists_unique_two_tensor
end RawActualFacetOriginalReducedTwoFormPointwise
